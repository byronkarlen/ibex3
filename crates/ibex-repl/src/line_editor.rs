//! Interactive POSIX raw-mode line editor with persistent history, `Ctrl-R` search,
//! bracketed paste, multiline continuation, and Tab completion (with automatic non-TTY fallback).

use std::fs::{self, OpenOptions};
use std::io::{self, BufRead, Read, Write};
use std::path::{Path, PathBuf};

use crate::complete::CompletionResult;

const MAX_HISTORY_ENTRIES: usize = 2000;
const MAX_HISTORY_FILE_BYTES: u64 = 16 * 1024 * 1024;

/// Persistent deduplicated command history (encodes newlines as `\n` on disk so multiline entries
/// round-trip cleanly across sessions).
#[derive(Clone, Debug, Default)]
pub struct History {
    entries: Vec<String>,
    path: Option<PathBuf>,
}

impl History {
    pub fn load(path: Option<PathBuf>) -> Self {
        let mut entries = Vec::new();
        if let Some(ref p) = path
            && fs::metadata(p)
                .ok()
                .is_some_and(|m| m.len() <= MAX_HISTORY_FILE_BYTES)
            && let Ok(text) = fs::read_to_string(p)
        {
            for line in text.lines() {
                if !line.is_empty() {
                    entries.push(unescape_history_line(line));
                }
            }
            if entries.len() > MAX_HISTORY_ENTRIES {
                let drop_n = entries.len() - MAX_HISTORY_ENTRIES;
                entries.drain(..drop_n);
            }
        }
        Self { entries, path }
    }

    pub fn entries(&self) -> &[String] {
        &self.entries
    }

    pub fn push(&mut self, entry: &str) {
        let trimmed = entry.trim();
        if trimmed.is_empty() {
            return;
        }
        if self.entries.last().map(String::as_str) == Some(trimmed) {
            return;
        }
        self.entries.push(trimmed.to_string());
        if self.entries.len() > MAX_HISTORY_ENTRIES {
            self.entries.remove(0);
        }
        if let Some(ref p) = self.path {
            if let Some(parent) = p.parent() {
                let _ = fs::create_dir_all(parent);
            }
            let mut opts = OpenOptions::new();
            opts.create(true).append(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                opts.mode(0o600);
            }
            if let Ok(mut f) = opts.open(p) {
                let _ = writeln!(f, "{}", escape_history_line(trimmed));
            }
        }
    }

    pub fn search_backward(&self, query: &str, start_idx: Option<usize>) -> Option<(usize, &str)> {
        if self.entries.is_empty() || query.is_empty() {
            return None;
        }
        let end = start_idx
            .map(|i| i.min(self.entries.len().saturating_sub(1)))
            .unwrap_or(self.entries.len() - 1);
        for i in (0..=end).rev() {
            if self.entries[i].contains(query) {
                return Some((i, &self.entries[i]));
            }
        }
        None
    }
}

fn escape_history_line(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c => out.push(c),
        }
    }
    out
}

fn unescape_history_line(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('\\') => out.push('\\'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(ch);
        }
    }
    out
}

/// Outcome of reading one line from [`LineEditor`].
#[derive(Debug, Eq, PartialEq)]
pub enum ReadLineResult {
    Line(String),
    /// User pressed `Alt-Enter` / `Shift-Enter` to insert a literal newline and continue editing.
    ContinueLine(String),
    /// User pressed `Ctrl-C` to cancel the current buffer.
    Interrupted,
    /// `Ctrl-D` on empty line or EOF on stdin.
    Eof,
}

/// Interactive terminal line editor (raw mode on Unix TTYs, piped stdin fallback otherwise).
pub struct LineEditor {
    pub history: History,
    is_tty: bool,
    color: bool,
}

impl LineEditor {
    pub fn new(history_path: Option<PathBuf>, color: bool) -> Self {
        let is_tty = stdin_is_tty();
        Self {
            history: History::load(history_path),
            is_tty,
            color,
        }
    }

    pub fn is_tty(&self) -> bool {
        self.is_tty
    }

    pub fn save_session(&self, path: &Path, session_inputs: &[String]) -> io::Result<()> {
        let mut out = String::new();
        for item in session_inputs {
            out.push_str(item);
            if !item.ends_with('\n') {
                out.push('\n');
            }
        }
        fs::write(path, out)
    }

    /// Read a single line with prompt, editing, history navigation, and Tab completion.
    pub fn read_line<F>(
        &mut self,
        prompt: &str,
        initial_indent: &str,
        mut completer: F,
    ) -> io::Result<ReadLineResult>
    where
        F: FnMut(&str, usize) -> CompletionResult,
    {
        if !self.is_tty {
            return read_piped_line();
        }
        #[cfg(unix)]
        {
            self.read_line_raw(prompt, initial_indent, &mut completer)
        }
        #[cfg(not(unix))]
        {
            let _ = (&prompt, &initial_indent, &mut completer);
            read_piped_line()
        }
    }

    #[cfg(unix)]
    fn read_line_raw<F>(
        &mut self,
        prompt: &str,
        initial_indent: &str,
        completer: &mut F,
    ) -> io::Result<ReadLineResult>
    where
        F: FnMut(&str, usize) -> CompletionResult,
    {
        let _raw = RawModeGuard::enter()?;
        let mut stdout = io::stdout();
        let mut stdin = io::stdin();

        let mut buf = initial_indent.to_string();
        let mut cursor = buf.len();
        let mut hist_pos: Option<usize> = None;
        let mut saved_draft = String::new();
        let mut in_paste = false;

        redraw_line(&mut stdout, prompt, &buf, cursor)?;

        let mut byte = [0u8; 1];
        loop {
            let n = stdin.read(&mut byte)?;
            if n == 0 {
                return Ok(ReadLineResult::Eof);
            }
            let b = byte[0];

            match b {
                // Enter / CR
                b'\r' | b'\n' => {
                    if in_paste {
                        buf.insert(cursor, '\n');
                        cursor += 1;
                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                        continue;
                    }
                    write!(stdout, "\r\n")?;
                    stdout.flush()?;
                    return Ok(ReadLineResult::Line(buf));
                }
                // Ctrl-C
                0x03 => {
                    write!(stdout, "^C\r\n")?;
                    stdout.flush()?;
                    return Ok(ReadLineResult::Interrupted);
                }
                // Ctrl-D
                0x04 => {
                    if buf.is_empty() {
                        write!(stdout, "\r\n")?;
                        stdout.flush()?;
                        return Ok(ReadLineResult::Eof);
                    }
                    if cursor < buf.len() {
                        let next = next_char_boundary(&buf, cursor);
                        buf.drain(cursor..next);
                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                    }
                }
                // Backspace / Ctrl-H
                0x7f | 0x08 => {
                    if cursor > 0 {
                        let prev = prev_char_boundary(&buf, cursor);
                        buf.drain(prev..cursor);
                        cursor = prev;
                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                    }
                }
                // Tab -> completion (or literal spaces during paste)
                b'\t' => {
                    if in_paste {
                        buf.insert_str(cursor, "  ");
                        cursor += 2;
                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                        continue;
                    }
                    let res = completer(&buf, cursor);
                    if res.candidates.len() == 1 {
                        let replacement = &res.candidates[0];
                        buf.replace_range(res.replace_start..cursor, replacement);
                        cursor = res.replace_start + replacement.len();
                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                    } else if res.candidates.len() > 1 {
                        let common = res.common_prefix();
                        let current_slice = &buf[res.replace_start..cursor];
                        if common.len() > current_slice.len() {
                            buf.replace_range(res.replace_start..cursor, &common);
                            cursor = res.replace_start + common.len();
                            redraw_line(&mut stdout, prompt, &buf, cursor)?;
                        } else {
                            // Print aligned completion table below current line
                            write!(stdout, "\r\n")?;
                            print_completion_columns(&mut stdout, &res.candidates, self.color)?;
                            redraw_line(&mut stdout, prompt, &buf, cursor)?;
                        }
                    }
                }
                // Ctrl-A (start of line)
                0x01 => {
                    cursor = 0;
                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                }
                // Ctrl-E (end of line)
                0x05 => {
                    cursor = buf.len();
                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                }
                // Ctrl-B (back one char)
                0x02 => {
                    if cursor > 0 {
                        cursor = prev_char_boundary(&buf, cursor);
                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                    }
                }
                // Ctrl-F (forward one char)
                0x06 => {
                    if cursor < buf.len() {
                        cursor = next_char_boundary(&buf, cursor);
                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                    }
                }
                // Ctrl-K (kill to end of line)
                0x0b => {
                    buf.truncate(cursor);
                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                }
                // Ctrl-U (kill to start of line)
                0x15 => {
                    buf.drain(..cursor);
                    cursor = 0;
                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                }
                // Ctrl-W (delete previous word)
                0x17 => {
                    let prev = prev_word_boundary(&buf, cursor);
                    buf.drain(prev..cursor);
                    cursor = prev;
                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                }
                // Ctrl-L (clear screen)
                0x0c => {
                    write!(stdout, "\x1b[2J\x1b[H")?;
                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                }
                // Ctrl-R (reverse incremental history search)
                0x12 => {
                    if let Some(selected) = self.reverse_search(&mut stdin, &mut stdout)? {
                        buf = selected;
                        cursor = buf.len();
                    }
                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                }
                // Ctrl-P (previous history)
                0x10 => {
                    history_prev(&self.history, &mut hist_pos, &mut saved_draft, &mut buf, &mut cursor);
                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                }
                // Ctrl-N (next history)
                0x0e => {
                    history_next(&self.history, &mut hist_pos, &saved_draft, &mut buf, &mut cursor);
                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                }
                // Escape sequences (arrows, Home/End, Alt-B/F/Enter, Delete, bracketed paste)
                0x1b => {
                    let mut seq = [0u8; 1];
                    if stdin.read(&mut seq)? == 0 {
                        continue;
                    }
                    match seq[0] {
                        b'\r' | b'\n' => {
                            // Alt-Enter -> force multiline continuation
                            write!(stdout, "\r\n")?;
                            stdout.flush()?;
                            return Ok(ReadLineResult::ContinueLine(buf));
                        }
                        b'b' | b'B' => {
                            cursor = prev_word_boundary(&buf, cursor);
                            redraw_line(&mut stdout, prompt, &buf, cursor)?;
                        }
                        b'f' | b'F' => {
                            cursor = next_word_boundary(&buf, cursor);
                            redraw_line(&mut stdout, prompt, &buf, cursor)?;
                        }
                        0x7f | 0x08 => {
                            let prev = prev_word_boundary(&buf, cursor);
                            buf.drain(prev..cursor);
                            cursor = prev;
                            redraw_line(&mut stdout, prompt, &buf, cursor)?;
                        }
                        b'[' => {
                            let csi = read_csi_sequence(&mut stdin)?;
                            match csi.as_str() {
                                "A" => {
                                    history_prev(
                                        &self.history,
                                        &mut hist_pos,
                                        &mut saved_draft,
                                        &mut buf,
                                        &mut cursor,
                                    );
                                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                }
                                "B" => {
                                    history_next(
                                        &self.history,
                                        &mut hist_pos,
                                        &saved_draft,
                                        &mut buf,
                                        &mut cursor,
                                    );
                                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                }
                                "C" => {
                                    if cursor < buf.len() {
                                        cursor = next_char_boundary(&buf, cursor);
                                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                    }
                                }
                                "D" => {
                                    if cursor > 0 {
                                        cursor = prev_char_boundary(&buf, cursor);
                                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                    }
                                }
                                "H" | "1~" => {
                                    cursor = 0;
                                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                }
                                "F" | "4~" => {
                                    cursor = buf.len();
                                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                }
                                "3~" => {
                                    if cursor < buf.len() {
                                        let next = next_char_boundary(&buf, cursor);
                                        buf.drain(cursor..next);
                                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                    }
                                }
                                "1;5C" | "1;3C" => {
                                    cursor = next_word_boundary(&buf, cursor);
                                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                }
                                "1;5D" | "1;3D" => {
                                    cursor = prev_word_boundary(&buf, cursor);
                                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                }
                                "13;2u" | "27;2;13~" => {
                                    // Shift-Enter in Kitty/xterm-modifyOtherKeys terminals
                                    write!(stdout, "\r\n")?;
                                    stdout.flush()?;
                                    return Ok(ReadLineResult::ContinueLine(buf));
                                }
                                "200~" => {
                                    in_paste = true;
                                }
                                "201~" => {
                                    in_paste = false;
                                }
                                _ => {}
                            }
                        }
                        b'O' => {
                            let mut k = [0u8; 1];
                            if stdin.read(&mut k)? > 0 {
                                match k[0] {
                                    b'H' => {
                                        cursor = 0;
                                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                    }
                                    b'F' => {
                                        cursor = buf.len();
                                        redraw_line(&mut stdout, prompt, &buf, cursor)?;
                                    }
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }
                // Printable ASCII or UTF-8 multi-byte sequence
                b if b >= 0x20 => {
                    let ch = read_utf8_char(b, &mut stdin)?;
                    buf.insert(cursor, ch);
                    cursor += ch.len_utf8();
                    hist_pos = None;
                    redraw_line(&mut stdout, prompt, &buf, cursor)?;
                }
                _ => {}
            }
        }
    }

    #[cfg(unix)]
    fn reverse_search(
        &self,
        stdin: &mut io::Stdin,
        stdout: &mut io::Stdout,
    ) -> io::Result<Option<String>> {
        let mut query = String::new();
        let mut match_idx: Option<usize> = None;

        loop {
            let found = self.history.search_backward(&query, match_idx);
            let matched_text = found.map(|(_, s)| s).unwrap_or("");
            let preview = matched_text.replace('\n', " \\n ");
            write!(
                stdout,
                "\r\x1b[2K(reverse-i-search)`{query}': {preview}"
            )?;
            stdout.flush()?;

            let mut byte = [0u8; 1];
            if stdin.read(&mut byte)? == 0 {
                return Ok(None);
            }
            match byte[0] {
                b'\r' | b'\n' => {
                    return Ok(found.map(|(_, s)| s.to_string()));
                }
                0x03 | 0x07 | 0x1b => {
                    return Ok(None);
                }
                0x12 => {
                    // Ctrl-R again -> search older entry
                    if let Some((idx, _)) = found
                        && idx > 0
                    {
                        match_idx = Some(idx - 1);
                    }
                }
                0x7f | 0x08 => {
                    query.pop();
                    match_idx = None;
                }
                b if b >= 0x20 => {
                    let ch = read_utf8_char(b, stdin)?;
                    query.push(ch);
                    match_idx = None;
                }
                _ => {}
            }
        }
    }
}

fn read_piped_line() -> io::Result<ReadLineResult> {
    let stdin = io::stdin();
    let mut line = String::new();
    let n = stdin.lock().read_line(&mut line)?;
    if n == 0 {
        return Ok(ReadLineResult::Eof);
    }
    while line.ends_with('\n') || line.ends_with('\r') {
        line.pop();
    }
    Ok(ReadLineResult::Line(line))
}

fn history_prev(
    history: &History,
    hist_pos: &mut Option<usize>,
    saved_draft: &mut String,
    buf: &mut String,
    cursor: &mut usize,
) {
    let entries = history.entries();
    if entries.is_empty() {
        return;
    }
    let next_idx = match *hist_pos {
        None => {
            *saved_draft = buf.clone();
            entries.len() - 1
        }
        Some(0) => 0,
        Some(i) => i - 1,
    };
    *hist_pos = Some(next_idx);
    *buf = entries[next_idx].clone();
    *cursor = buf.len();
}

fn history_next(
    history: &History,
    hist_pos: &mut Option<usize>,
    saved_draft: &str,
    buf: &mut String,
    cursor: &mut usize,
) {
    let Some(cur) = *hist_pos else {
        return;
    };
    let entries = history.entries();
    if cur + 1 < entries.len() {
        let next_idx = cur + 1;
        *hist_pos = Some(next_idx);
        *buf = entries[next_idx].clone();
    } else {
        *hist_pos = None;
        *buf = saved_draft.to_string();
    }
    *cursor = buf.len();
}

#[cfg(unix)]
fn redraw_line(stdout: &mut io::Stdout, prompt: &str, buf: &str, cursor: usize) -> io::Result<()> {
    // Display single-line view cleanly (if pasted/history entry has newlines, show `↵` inline or
    // keep cursor accurate on the last line).
    let display = buf.replace('\n', " ↵ ");
    let before_cursor_display = buf[..cursor].replace('\n', " ↵ ");
    let prompt_cols = visible_char_len(prompt);
    let cursor_cols = prompt_cols + before_cursor_display.chars().count();

    write!(stdout, "\r\x1b[2K{prompt}{display}\r")?;
    if cursor_cols > 0 {
        write!(stdout, "\x1b[{cursor_cols}C")?;
    }
    stdout.flush()
}

#[cfg(unix)]
fn visible_char_len(s: &str) -> usize {
    let mut count = 0;
    let mut in_esc = false;
    for ch in s.chars() {
        if in_esc {
            if ch.is_ascii_alphabetic() {
                in_esc = false;
            }
        } else if ch == '\x1b' {
            in_esc = true;
        } else {
            count += 1;
        }
    }
    count
}

#[cfg(unix)]
fn print_completion_columns(
    stdout: &mut io::Stdout,
    candidates: &[String],
    color: bool,
) -> io::Result<()> {
    let term_width = terminal_width().max(40);
    let max_len = candidates.iter().map(|c| c.len()).max().unwrap_or(1);
    let col_width = (max_len + 2).min(term_width);
    let cols = (term_width / col_width).max(1);
    let show = candidates.len().min(80);
    for (idx, item) in candidates.iter().take(show).enumerate() {
        if color {
            write!(stdout, "\x1b[36m{item:<col_width$}\x1b[0m")?;
        } else {
            write!(stdout, "{item:<col_width$}")?;
        }
        if (idx + 1) % cols == 0 || idx + 1 == show {
            write!(stdout, "\r\n")?;
        }
    }
    if candidates.len() > show {
        write!(
            stdout,
            "... and {} more\r\n",
            candidates.len() - show
        )?;
    }
    stdout.flush()
}

#[cfg(unix)]
fn read_csi_sequence(stdin: &mut io::Stdin) -> io::Result<String> {
    let mut out = String::new();
    let mut b = [0u8; 1];
    for _ in 0..16 {
        if stdin.read(&mut b)? == 0 {
            break;
        }
        let ch = b[0] as char;
        out.push(ch);
        if (0x40..=0x7e).contains(&b[0]) {
            break;
        }
    }
    Ok(out)
}

#[cfg(unix)]
fn read_utf8_char(first: u8, stdin: &mut io::Stdin) -> io::Result<char> {
    let width = if first < 0x80 {
        return Ok(first as char);
    } else if (first & 0xE0) == 0xC0 {
        2
    } else if (first & 0xF0) == 0xE0 {
        3
    } else if (first & 0xF8) == 0xF0 {
        4
    } else {
        return Ok('\u{FFFD}');
    };
    let mut bytes = [0u8; 4];
    bytes[0] = first;
    stdin.read_exact(&mut bytes[1..width])?;
    Ok(std::str::from_utf8(&bytes[..width])
        .ok()
        .and_then(|s| s.chars().next())
        .unwrap_or('\u{FFFD}'))
}

fn prev_char_boundary(s: &str, idx: usize) -> usize {
    let mut i = idx.saturating_sub(1);
    while i > 0 && !s.is_char_boundary(i) {
        i -= 1;
    }
    i
}

fn next_char_boundary(s: &str, idx: usize) -> usize {
    let mut i = (idx + 1).min(s.len());
    while i < s.len() && !s.is_char_boundary(i) {
        i += 1;
    }
    i
}

fn prev_word_boundary(s: &str, cursor: usize) -> usize {
    let bytes = s.as_bytes();
    let mut i = cursor;
    while i > 0 && !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_') {
        i -= 1;
    }
    while i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_') {
        i -= 1;
    }
    while i > 0 && !s.is_char_boundary(i) {
        i -= 1;
    }
    i
}

fn next_word_boundary(s: &str, cursor: usize) -> usize {
    let bytes = s.as_bytes();
    let mut i = cursor;
    while i < bytes.len() && !(bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    while i < s.len() && !s.is_char_boundary(i) {
        i += 1;
    }
    i
}

pub fn stdin_is_tty() -> bool {
    #[cfg(unix)]
    {
        unsafe { libc::isatty(libc::STDIN_FILENO) != 0 && libc::isatty(libc::STDOUT_FILENO) != 0 }
    }
    #[cfg(not(unix))]
    {
        false
    }
}

#[cfg(unix)]
fn terminal_width() -> usize {
    unsafe {
        let mut ws: libc::winsize = std::mem::zeroed();
        if libc::ioctl(libc::STDOUT_FILENO, libc::TIOCGWINSZ, &mut ws) == 0 && ws.ws_col > 0 {
            ws.ws_col as usize
        } else {
            80
        }
    }
}

#[cfg(unix)]
struct RawModeGuard {
    orig: libc::termios,
}

#[cfg(unix)]
impl RawModeGuard {
    fn enter() -> io::Result<Self> {
        unsafe {
            let mut orig: libc::termios = std::mem::zeroed();
            if libc::tcgetattr(libc::STDIN_FILENO, &mut orig) != 0 {
                return Err(io::Error::last_os_error());
            }
            let mut raw = orig;
            raw.c_iflag &= !(libc::BRKINT | libc::ICRNL | libc::INPCK | libc::ISTRIP | libc::IXON);
            raw.c_cflag |= libc::CS8;
            raw.c_lflag &= !(libc::ECHO | libc::ICANON | libc::IEXTEN | libc::ISIG);
            raw.c_cc[libc::VMIN] = 1;
            raw.c_cc[libc::VTIME] = 0;
            if libc::tcsetattr(libc::STDIN_FILENO, libc::TCSAFLUSH, &raw) != 0 {
                return Err(io::Error::last_os_error());
            }
            // Enable bracketed paste so multi-line pastes insert cleanly.
            let _ = io::stdout().write_all(b"\x1b[?2004h");
            let _ = io::stdout().flush();
            Ok(Self { orig })
        }
    }
}

#[cfg(unix)]
impl Drop for RawModeGuard {
    fn drop(&mut self) {
        unsafe {
            let _ = io::stdout().write_all(b"\x1b[?2004l");
            let _ = io::stdout().flush();
            let _ = libc::tcsetattr(libc::STDIN_FILENO, libc::TCSAFLUSH, &self.orig);
        }
    }
}
