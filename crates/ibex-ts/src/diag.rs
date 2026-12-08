//! All-at-once structured diagnostics (`IBXxxxx`), byte-offset line mapping, and JSON formatting.
//!
//! @ref LLP 0020#2-codegen-enforced-efficiency-certification---certify — structured diagnostics

use std::fmt::Write as _;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
        }
    }
}

/// A machine-applicable byte-range text replacement for `--fix` and agent tooling.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextEdit {
    pub start: u32,
    pub end: u32,
    pub replacement: String,
}

/// One source-located Ibex TS diagnostic with a concrete rewrite hint for agents & humans.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Diagnostic {
    pub code: &'static str,
    pub severity: Severity,
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub message: String,
    pub why: String,
    pub fix_hint: String,
    pub edits: Vec<TextEdit>,
    /// Optional source-spec provenance from preceding `// @origin <spec-ref>` comments
    /// (`LLP 0020.019 §3.5`).
    pub origin: Option<String>,
}

impl Diagnostic {
    pub fn format_human(&self) -> String {
        let mut out = format!(
            "{}:{}:{}: {}[{}]: {}",
            self.file,
            self.line,
            self.col,
            self.severity.as_str(),
            self.code,
            self.message
        );
        if let Some(ref origin) = self.origin {
            let _ = write!(out, "\n  origin: {origin}");
        }
        if !self.why.is_empty() {
            let _ = write!(out, "\n  why: {}", self.why);
        }
        if !self.fix_hint.is_empty() {
            let _ = write!(out, "\n  fix: {}", self.fix_hint);
        }
        out
    }
}

/// Fast O(N)-build, O(log N)-query byte-offset to 1-based `(line, col)` index, plus sparse
/// `// @origin <spec-ref>` provenance tracking (zero overhead when absent, `LLP 0020.019 §3.5`).
pub struct LineIndex {
    starts: Vec<u32>,
    origins: Vec<(u32, Option<String>)>,
}

impl LineIndex {
    pub fn new(src: &str) -> Self {
        let mut starts = Vec::with_capacity(src.len() / 32 + 16);
        starts.push(0);
        for (i, b) in src.bytes().enumerate() {
            if b == b'\n' {
                starts.push((i + 1) as u32);
            }
        }
        let mut origins = Vec::new();
        if src.contains("@origin") {
            for (idx, &start) in starts.iter().enumerate() {
                let end = starts
                    .get(idx + 1)
                    .copied()
                    .map(|n| n as usize)
                    .unwrap_or(src.len());
                let line_str = src.get(start as usize..end).unwrap_or("").trim();
                if let Some(rest) = line_str.strip_prefix("// @origin") {
                    let r = rest.trim();
                    let line_num = (idx + 1) as u32;
                    if r.is_empty() {
                        origins.push((line_num, None));
                    } else {
                        origins.push((line_num, Some(r.to_owned())));
                    }
                }
            }
        }
        Self { starts, origins }
    }

    pub fn origin_at_line(&self, line: u32) -> Option<String> {
        if self.origins.is_empty() {
            return None;
        }
        let pos = self.origins.partition_point(|(l, _)| *l <= line);
        if pos == 0 {
            None
        } else {
            self.origins[pos - 1].1.clone()
        }
    }

    pub fn line_col(&self, offset: u32) -> (u32, u32) {
        let idx = match self.starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line = (idx + 1) as u32;
        let col = offset.saturating_sub(self.starts[idx]) + 1;
        (line, col)
    }

    pub fn line_start_offset(&self, line: u32) -> u32 {
        let idx = line.saturating_sub(1) as usize;
        self.starts.get(idx).copied().unwrap_or(0)
    }
}

/// Sink that accumulates every diagnostic without fail-fast short-circuiting.
pub struct DiagBag {
    file: String,
    lines: LineIndex,
    items: Vec<Diagnostic>,
}

impl DiagBag {
    pub fn new(file: impl Into<String>, src: &str) -> Self {
        Self {
            file: file.into(),
            lines: LineIndex::new(src),
            items: Vec::new(),
        }
    }

    #[inline]
    pub fn file(&self) -> &str {
        &self.file
    }

    #[inline]
    pub fn line_col(&self, offset: u32) -> (u32, u32) {
        self.lines.line_col(offset)
    }

    #[inline]
    pub fn line_start_offset(&self, line: u32) -> u32 {
        self.lines.line_start_offset(line)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn error(
        &mut self,
        code: &'static str,
        offset: u32,
        message: impl Into<String>,
        why: impl Into<String>,
        fix_hint: impl Into<String>,
    ) {
        let (line, col) = self.lines.line_col(offset);
        let origin = self.lines.origin_at_line(line);
        self.items.push(Diagnostic {
            code,
            severity: Severity::Error,
            file: self.file.clone(),
            line,
            col,
            message: message.into(),
            why: why.into(),
            fix_hint: fix_hint.into(),
            edits: Vec::new(),
            origin,
        });
    }

    pub fn error_with_edit(
        &mut self,
        code: &'static str,
        offset: u32,
        message: impl Into<String>,
        why: impl Into<String>,
        fix_hint: impl Into<String>,
        edit: TextEdit,
    ) {
        let (line, col) = self.lines.line_col(offset);
        let origin = self.lines.origin_at_line(line);
        self.items.push(Diagnostic {
            code,
            severity: Severity::Error,
            file: self.file.clone(),
            line,
            col,
            message: message.into(),
            why: why.into(),
            fix_hint: fix_hint.into(),
            edits: vec![edit],
            origin,
        });
    }

    pub fn error_at_line(
        &mut self,
        code: &'static str,
        line: u32,
        col: u32,
        message: impl Into<String>,
        why: impl Into<String>,
        fix_hint: impl Into<String>,
    ) {
        let origin = self.lines.origin_at_line(line);
        self.items.push(Diagnostic {
            code,
            severity: Severity::Error,
            file: self.file.clone(),
            line,
            col,
            message: message.into(),
            why: why.into(),
            fix_hint: fix_hint.into(),
            edits: Vec::new(),
            origin,
        });
    }

    pub fn warning(
        &mut self,
        code: &'static str,
        offset: u32,
        message: impl Into<String>,
        why: impl Into<String>,
        fix_hint: impl Into<String>,
    ) {
        let (line, col) = self.lines.line_col(offset);
        let origin = self.lines.origin_at_line(line);
        self.items.push(Diagnostic {
            code,
            severity: Severity::Warning,
            file: self.file.clone(),
            line,
            col,
            message: message.into(),
            why: why.into(),
            fix_hint: fix_hint.into(),
            edits: Vec::new(),
            origin,
        });
    }

    #[inline]
    pub fn has_errors(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Error)
    }

    #[inline]
    pub fn items(&self) -> &[Diagnostic] {
        &self.items
    }

    pub fn into_vec(self) -> Vec<Diagnostic> {
        self.items
    }
}

pub fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

pub fn format_diagnostics_json(diags: &[Diagnostic]) -> String {
    let mut out = String::with_capacity(diags.len() * 192 + 32);
    out.push_str("{\"ok\":");
    let ok = !diags.iter().any(|d| d.severity == Severity::Error);
    out.push_str(if ok { "true" } else { "false" });
    out.push_str(",\"diagnostics\":[");
    for (i, d) in diags.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"code\":");
        push_json_str(&mut out, d.code);
        out.push_str(",\"severity\":");
        push_json_str(&mut out, d.severity.as_str());
        out.push_str(",\"file\":");
        push_json_str(&mut out, &d.file);
        let _ = write!(out, ",\"line\":{},\"col\":{},\"message\":", d.line, d.col);
        push_json_str(&mut out, &d.message);
        out.push_str(",\"why\":");
        push_json_str(&mut out, &d.why);
        out.push_str(",\"fix\":");
        push_json_str(&mut out, &d.fix_hint);
        if let Some(ref origin) = d.origin {
            out.push_str(",\"origin\":");
            push_json_str(&mut out, origin);
        }
        if !d.edits.is_empty() {
            out.push_str(",\"edits\":[");
            for (ei, ed) in d.edits.iter().enumerate() {
                if ei > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{{\"start\":{},\"end\":{},\"replacement\":", ed.start, ed.end);
                push_json_str(&mut out, &ed.replacement);
                out.push('}');
            }
            out.push(']');
        }
        out.push('}');
    }
    out.push_str("]}");
    out
}

/// Apply all non-overlapping machine-applicable `TextEdit`s from `diags` to `src`.
/// Returns `(updated_source, num_edits_applied)`.
pub fn apply_diagnostic_fixes(src: &str, diags: &[Diagnostic]) -> (String, usize) {
    let mut edits: Vec<&TextEdit> = diags
        .iter()
        .flat_map(|d| d.edits.iter())
        .filter(|e| (e.start as usize) <= (e.end as usize) && (e.end as usize) <= src.len())
        .collect();
    if edits.is_empty() {
        return (src.to_owned(), 0);
    }
    edits.sort_by(|a, b| a.start.cmp(&b.start).then_with(|| b.end.cmp(&a.end)));
    let mut non_overlapping: Vec<&TextEdit> = Vec::with_capacity(edits.len());
    let mut last_end = 0u32;
    for e in edits {
        if e.start >= last_end {
            non_overlapping.push(e);
            last_end = e.end;
        }
    }
    let count = non_overlapping.len();
    let mut out = String::with_capacity(src.len() + count * 8);
    let mut cursor = 0usize;
    for e in non_overlapping {
        let s = e.start as usize;
        let en = e.end as usize;
        out.push_str(&src[cursor..s]);
        out.push_str(&e.replacement);
        cursor = en;
    }
    out.push_str(&src[cursor..]);
    (out, count)
}

pub fn format_diagnostics_human(diags: &[Diagnostic]) -> String {
    let mut out = String::new();
    for (i, d) in diags.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        out.push_str(&d.format_human());
    }
    out
}
