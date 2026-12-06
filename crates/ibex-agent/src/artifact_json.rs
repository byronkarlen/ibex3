//! Zero-DOM streaming RFC 8259 JSON scanner, structural outliner, and RFC 6901 pointer
//! selector for opaque host [`crate::artifacts::ArtifactRef`] payloads (`LLP 0017.003 §2.3`).
//!
//! Never materializes an unselected DOM tree in Rust RAM: unmatched sibling subtrees and
//! skipped array elements are scanned in O(1) memory while charging VM fuel incrementally.
//!
//! @ref LLP 0017.003#23-bounded-structural-json-inspection-on-artifactref-artifactsrs-artifact_jsonrs — zero-DOM streaming JSON outline & select

use crate::json::JsonValue;
use std::collections::BTreeMap;

pub const MAX_JSON_SCAN_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_JSON_SCAN_DEPTH: usize = 64;
pub const DEFAULT_OUTLINE_MAX_DEPTH: usize = 4;
pub const MAX_OUTLINE_DEPTH: usize = 8;
pub const DEFAULT_OUTLINE_MAX_KEYS: usize = 32;
pub const MAX_OUTLINE_KEYS: usize = 128;
pub const DEFAULT_OUTLINE_MAX_SAMPLE_CHARS: usize = 64;
pub const MAX_OUTLINE_SAMPLE_CHARS: usize = 256;
pub const MAX_OUTLINE_OUTPUT_BYTES: usize = 4096;
pub const DEFAULT_SELECT_LIMIT: usize = 20;
pub const MAX_SELECT_LIMIT: usize = 500;
pub const DEFAULT_SELECT_MAX_BYTES: usize = 64 * 1024;
pub const MAX_SELECT_BYTES: usize = 256 * 1024;
const MAX_SELECT_NODES: usize = 16_384;
const FUEL_CHARGE_STRIDE: usize = 4096;

#[derive(Clone, Debug)]
pub struct JsonOutlineOptions {
    pub max_depth: usize,
    pub max_keys: usize,
    pub max_sample_chars: usize,
    pub max_scan_bytes: usize,
}

impl Default for JsonOutlineOptions {
    fn default() -> Self {
        Self {
            max_depth: DEFAULT_OUTLINE_MAX_DEPTH,
            max_keys: DEFAULT_OUTLINE_MAX_KEYS,
            max_sample_chars: DEFAULT_OUTLINE_MAX_SAMPLE_CHARS,
            max_scan_bytes: MAX_JSON_SCAN_BYTES,
        }
    }
}

#[derive(Clone, Debug)]
pub struct JsonSelectOptions {
    pub offset: usize,
    pub limit: usize,
    pub fields: Option<Vec<String>>,
    pub max_bytes: usize,
    pub max_scan_bytes: usize,
}

impl Default for JsonSelectOptions {
    fn default() -> Self {
        Self {
            offset: 0,
            limit: DEFAULT_SELECT_LIMIT,
            fields: None,
            max_bytes: DEFAULT_SELECT_MAX_BYTES,
            max_scan_bytes: MAX_JSON_SCAN_BYTES,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum JsonScanError {
    OutOfFuel,
    InvalidJson(String),
    InvalidPointer(String),
    NotFound(String),
    TooLarge(String),
}

struct Scanner<'a, F: FnMut(usize) -> Result<(), JsonScanError>> {
    bytes: &'a [u8],
    pos: usize,
    charged_pos: usize,
    scan_cap: usize,
    truncated_by_scan_cap: bool,
    charge_fn: F,
}

impl<'a, F: FnMut(usize) -> Result<(), JsonScanError>> Scanner<'a, F> {
    fn new(bytes: &'a [u8], scan_cap: usize, charge_fn: F) -> Self {
        Self {
            bytes,
            pos: 0,
            charged_pos: 0,
            scan_cap: scan_cap.min(MAX_JSON_SCAN_BYTES),
            truncated_by_scan_cap: false,
            charge_fn,
        }
    }

    fn maybe_charge(&mut self, force: bool) -> Result<(), JsonScanError> {
        let delta = self.pos.saturating_sub(self.charged_pos);
        if (force && delta > 0) || delta >= FUEL_CHARGE_STRIDE {
            self.charged_pos = self.pos;
            (self.charge_fn)(delta)?;
        }
        Ok(())
    }

    fn check_scan_cap(&mut self) -> bool {
        if self.pos >= self.scan_cap {
            self.truncated_by_scan_cap = true;
            false
        } else {
            true
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.pos < self.scan_cap {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        if self.pos < self.bytes.len() && self.pos < self.scan_cap {
            Some(self.bytes[self.pos])
        } else {
            None
        }
    }

    fn bump(&mut self) -> Result<u8, JsonScanError> {
        if self.pos >= self.scan_cap {
            self.truncated_by_scan_cap = true;
            return Err(JsonScanError::TooLarge(format!(
                "JSON scan cap ({} bytes) exceeded",
                self.scan_cap
            )));
        }
        if self.pos >= self.bytes.len() {
            return Err(JsonScanError::InvalidJson(format!(
                "unexpected EOF at byte {}",
                self.pos
            )));
        }
        let b = self.bytes[self.pos];
        self.pos += 1;
        Ok(b)
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), JsonScanError> {
        let b = self.bump()?;
        if b != expected {
            return Err(JsonScanError::InvalidJson(format!(
                "expected '{}' at byte {}",
                expected as char,
                self.pos.saturating_sub(1)
            )));
        }
        Ok(())
    }

    /// Skip a JSON string in O(1) memory with strict RFC 8259 escape/hex validation and
    /// incremental fuel charging every `FUEL_CHARGE_STRIDE` bytes.
    fn skip_string(&mut self) -> Result<usize, JsonScanError> {
        self.expect_byte(b'"')?;
        let start = self.pos;
        while self.pos < self.bytes.len() && self.pos < self.scan_cap {
            if self.pos.saturating_sub(self.charged_pos) >= FUEL_CHARGE_STRIDE {
                self.maybe_charge(false)?;
            }
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                let len = self.pos.saturating_sub(start + 1);
                self.maybe_charge(false)?;
                return Ok(len);
            }
            if b == b'\\' {
                if self.pos >= self.scan_cap {
                    self.truncated_by_scan_cap = true;
                    return Err(JsonScanError::TooLarge(format!(
                        "JSON scan cap ({} bytes) exceeded inside escape",
                        self.scan_cap
                    )));
                }
                if self.pos >= self.bytes.len() {
                    return Err(JsonScanError::InvalidJson("unterminated escape".into()));
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {}
                    b'u' => {
                        if self.pos + 4 > self.scan_cap && self.pos + 4 <= self.bytes.len() {
                            self.truncated_by_scan_cap = true;
                            return Err(JsonScanError::TooLarge(format!(
                                "JSON scan cap ({} bytes) exceeded inside \\u escape",
                                self.scan_cap
                            )));
                        }
                        if self.pos + 4 > self.bytes.len() {
                            return Err(JsonScanError::InvalidJson("truncated \\u escape".into()));
                        }
                        if !self.bytes[self.pos..self.pos + 4]
                            .iter()
                            .all(|c| c.is_ascii_hexdigit())
                        {
                            return Err(JsonScanError::InvalidJson(
                                "invalid hex in \\uXXXX escape".into(),
                            ));
                        }
                        self.pos += 4;
                    }
                    _ => {
                        return Err(JsonScanError::InvalidJson(format!(
                            "invalid JSON escape \\{}",
                            esc as char
                        )));
                    }
                }
            } else if b < 0x20 {
                return Err(JsonScanError::InvalidJson(
                    "unescaped control character in JSON string".into(),
                ));
            }
        }
        self.maybe_charge(true)?;
        if self.pos >= self.scan_cap {
            self.truncated_by_scan_cap = true;
            Err(JsonScanError::TooLarge(format!(
                "JSON scan cap ({} bytes) exceeded inside string",
                self.scan_cap
            )))
        } else {
            Err(JsonScanError::InvalidJson("unterminated JSON string".into()))
        }
    }

    /// Decode a JSON string, storing up to `max_store_bytes` (and optionally `max_chars` Unicode
    /// scalar values) in `out` while scanning to the closing quote.
    /// Returns `(decoded_prefix, total_decoded_bytes, was_truncated)`.
    fn read_string_bounded(
        &mut self,
        max_store_bytes: usize,
    ) -> Result<(String, usize, bool), JsonScanError> {
        self.read_string_bounded_inner(max_store_bytes, None)
    }

    fn read_string_bounded_chars(
        &mut self,
        max_chars: usize,
    ) -> Result<(String, usize, bool), JsonScanError> {
        self.read_string_bounded_inner(max_chars.saturating_mul(4), Some(max_chars))
    }

    fn read_string_bounded_inner(
        &mut self,
        max_store_bytes: usize,
        max_chars: Option<usize>,
    ) -> Result<(String, usize, bool), JsonScanError> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        let mut out_chars = 0usize;
        let mut total_bytes = 0usize;
        let mut truncated = false;
        while self.pos < self.bytes.len() && self.pos < self.scan_cap {
            if self.pos.saturating_sub(self.charged_pos) >= FUEL_CHARGE_STRIDE {
                self.maybe_charge(false)?;
            }
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                self.maybe_charge(false)?;
                return Ok((out, total_bytes, truncated));
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self.bump()?;
                let ch = match esc {
                    b'"' => '"',
                    b'\\' => '\\',
                    b'/' => '/',
                    b'b' => '\x08',
                    b'f' => '\x0c',
                    b'n' => '\n',
                    b'r' => '\r',
                    b't' => '\t',
                    b'u' => {
                        let code = self.read_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            let saved_pos = self.pos;
                            if self.pos + 6 <= self.bytes.len()
                                && self.pos + 6 <= self.scan_cap
                                && self.bytes[self.pos] == b'\\'
                                && self.bytes[self.pos + 1] == b'u'
                            {
                                self.pos += 2;
                                if let Ok(low) = self.read_hex4()
                                    && (0xDC00..=0xDFFF).contains(&low)
                                {
                                    let cp = 0x10000
                                        + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                                    char::from_u32(cp).unwrap_or('\u{FFFD}')
                                } else {
                                    // Not a low surrogate — rewind so the following escape is preserved!
                                    self.pos = saved_pos;
                                    '\u{FFFD}'
                                }
                            } else {
                                '\u{FFFD}'
                            }
                        } else {
                            char::from_u32(code as u32).unwrap_or('\u{FFFD}')
                        }
                    }
                    _ => {
                        return Err(JsonScanError::InvalidJson(format!(
                            "invalid JSON escape \\{}",
                            esc as char
                        )));
                    }
                };
                let ch_len = ch.len_utf8();
                total_bytes += ch_len;
                let within_chars = max_chars.is_none_or(|mc| out_chars < mc);
                if !truncated && within_chars && out.len() + ch_len <= max_store_bytes {
                    out.push(ch);
                    out_chars += 1;
                } else {
                    truncated = true;
                }
            } else if b < 0x20 {
                return Err(JsonScanError::InvalidJson(
                    "unescaped control character in JSON string".into(),
                ));
            } else {
                // Bounded stride of plain UTF-8 bytes so multi-MiB strings charge fuel incrementally!
                let start = self.pos;
                let stride_end = (start + FUEL_CHARGE_STRIDE).min(self.bytes.len()).min(self.scan_cap);
                while self.pos < stride_end {
                    let c = self.bytes[self.pos];
                    if c == b'"' || c == b'\\' || c < 0x20 {
                        break;
                    }
                    self.pos += 1;
                }
                // Back up off a trailing split multibyte UTF-8 sequence ONLY when paused at stride_end
                // (not at EOF or a delimiter!) so a valid UTF-8 char spanning 4096B isn't rejected.
                let at_cap_or_stride =
                    self.pos == stride_end && self.pos < self.bytes.len() && self.pos < self.scan_cap;
                if at_cap_or_stride {
                    let mut back = 0usize;
                    while back < 3
                        && self.pos > start
                        && (self.bytes[self.pos - 1] & 0xC0) == 0x80
                    {
                        self.pos -= 1;
                        back += 1;
                    }
                    if self.pos > start && self.bytes[self.pos - 1] >= 0xC0 {
                        self.pos -= 1;
                    }
                    // If the boundary split a char at `start`, advance full char up to scan_cap.
                    if self.pos == start {
                        self.pos = stride_end;
                    }
                }
                if self.pos == self.scan_cap && self.pos < self.bytes.len() {
                    // Check if scan_cap itself landed inside a valid multibyte UTF-8 char.
                    if std::str::from_utf8(&self.bytes[start..self.pos]).is_err() {
                        self.truncated_by_scan_cap = true;
                        self.maybe_charge(true)?;
                        return Err(JsonScanError::TooLarge(format!(
                            "JSON scan cap ({} bytes) exceeded inside string",
                            self.scan_cap
                        )));
                    }
                }
                let seg = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| JsonScanError::InvalidJson("invalid UTF-8 in JSON string".into()))?;
                total_bytes += seg.len();
                if !truncated {
                    if let Some(mc) = max_chars {
                        for ch in seg.chars() {
                            if out_chars < mc && out.len() + ch.len_utf8() <= max_store_bytes {
                                out.push(ch);
                                out_chars += 1;
                            } else {
                                truncated = true;
                                break;
                            }
                        }
                    } else if out.len() + seg.len() <= max_store_bytes {
                        out.push_str(seg);
                    } else {
                        let avail = max_store_bytes.saturating_sub(out.len());
                        let mut cut = avail.min(seg.len());
                        while cut > 0 && !seg.is_char_boundary(cut) {
                            cut -= 1;
                        }
                        out.push_str(&seg[..cut]);
                        truncated = true;
                    }
                }
            }
        }
        self.maybe_charge(true)?;
        if self.pos >= self.scan_cap {
            self.truncated_by_scan_cap = true;
            Err(JsonScanError::TooLarge(format!(
                "JSON scan cap ({} bytes) exceeded inside string",
                self.scan_cap
            )))
        } else {
            Err(JsonScanError::InvalidJson("unterminated JSON string".into()))
        }
    }

    fn read_hex4(&mut self) -> Result<u16, JsonScanError> {
        if self.pos + 4 > self.bytes.len() || self.pos + 4 > self.scan_cap {
            return Err(JsonScanError::InvalidJson("truncated \\uXXXX escape".into()));
        }
        let slice = &self.bytes[self.pos..self.pos + 4];
        if !slice.iter().all(|b| b.is_ascii_hexdigit()) {
            return Err(JsonScanError::InvalidJson("invalid hex in \\uXXXX escape".into()));
        }
        let s = std::str::from_utf8(slice)
            .map_err(|_| JsonScanError::InvalidJson("invalid \\uXXXX escape".into()))?;
        let val = u16::from_str_radix(s, 16)
            .map_err(|_| JsonScanError::InvalidJson("invalid hex in \\uXXXX escape".into()))?;
        self.pos += 4;
        Ok(val)
    }

    fn read_number(&mut self) -> Result<f64, JsonScanError> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(JsonScanError::InvalidJson(format!(
                    "invalid number at byte {start}"
                )));
            }
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(JsonScanError::InvalidJson("invalid fraction in number".into()));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(JsonScanError::InvalidJson("invalid exponent in number".into()));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| JsonScanError::InvalidJson("invalid number UTF-8".into()))?;
        s.parse::<f64>()
            .map_err(|_| JsonScanError::InvalidJson(format!("invalid number '{s}'")))
    }

    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), JsonScanError> {
        if self.pos + lit.len() > self.scan_cap {
            self.truncated_by_scan_cap = true;
            return Err(JsonScanError::TooLarge("JSON scan cap exceeded".into()));
        }
        if self.pos + lit.len() > self.bytes.len() || &self.bytes[self.pos..self.pos + lit.len()] != lit
        {
            return Err(JsonScanError::InvalidJson(format!(
                "invalid literal at byte {}",
                self.pos
            )));
        }
        self.pos += lit.len();
        Ok(())
    }

    /// Skip ANY JSON value in O(1) memory, charging fuel incrementally.
    fn skip_value(&mut self, depth: usize) -> Result<(), JsonScanError> {
        if depth > MAX_JSON_SCAN_DEPTH {
            return Err(JsonScanError::InvalidJson(format!(
                "JSON nesting depth exceeded ({MAX_JSON_SCAN_DEPTH})"
            )));
        }
        self.skip_ws();
        self.maybe_charge(false)?;
        match self.peek() {
            Some(b'"') => {
                let _ = self.skip_string()?;
                Ok(())
            }
            Some(b'{') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    self.skip_ws();
                    let _ = self.skip_string()?;
                    self.skip_ws();
                    self.expect_byte(b':')?;
                    self.skip_value(depth + 1)?;
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => {
                            return Err(JsonScanError::InvalidJson(format!(
                                "expected ',' or '}}' at byte {}",
                                self.pos
                            )));
                        }
                    }
                }
            }
            Some(b'[') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    self.skip_value(depth + 1)?;
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => {
                            return Err(JsonScanError::InvalidJson(format!(
                                "expected ',' or ']' at byte {}",
                                self.pos
                            )));
                        }
                    }
                }
            }
            Some(b't') => self.expect_lit(b"true"),
            Some(b'f') => self.expect_lit(b"false"),
            Some(b'n') => self.expect_lit(b"null"),
            Some(b'-' | b'0'..=b'9') => {
                let _ = self.read_number()?;
                Ok(())
            }
            Some(b) => Err(JsonScanError::InvalidJson(format!(
                "unexpected byte '{}' at offset {}",
                b as char, self.pos
            ))),
            None => {
                if self.pos >= self.scan_cap {
                    self.truncated_by_scan_cap = true;
                    Err(JsonScanError::TooLarge("JSON scan cap exceeded".into()))
                } else {
                    Err(JsonScanError::InvalidJson("unexpected EOF".into()))
                }
            }
        }
    }

    fn outline_value(
        &mut self,
        depth: usize,
        opts: &JsonOutlineOptions,
        out_budget: &mut usize,
    ) -> Result<JsonValue, JsonScanError> {
        if depth > MAX_JSON_SCAN_DEPTH {
            return Err(JsonScanError::InvalidJson("JSON depth exceeded".into()));
        }
        self.skip_ws();
        self.maybe_charge(false)?;
        match self.peek() {
            Some(b'{') => {
                if depth >= opts.max_depth {
                    match self.skip_value(depth) {
                        Ok(()) => {}
                        Err(JsonScanError::TooLarge(_)) => self.truncated_by_scan_cap = true,
                        Err(e) => return Err(e),
                    }
                    return Ok(JsonValue::object([
                        ("type", JsonValue::String("object".into())),
                        ("truncated", JsonValue::Bool(true)),
                    ]));
                }
                self.pos += 1;
                self.skip_ws();
                let mut keys_map: BTreeMap<String, JsonValue> = BTreeMap::new();
                let mut key_count = 0usize;
                let mut truncated = false;
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                } else {
                    loop {
                        self.skip_ws();
                        if !self.check_scan_cap() {
                            truncated = true;
                            break;
                        }
                        let (k, _, _) = self.read_string_bounded(128)?;
                        self.skip_ws();
                        self.expect_byte(b':')?;
                        key_count += 1;
                        if keys_map.len() < opts.max_keys && *out_budget > 128 {
                            let child = self.outline_value(depth + 1, opts, out_budget)?;
                            let est = k.len() + estimate_json_bytes(&child) + 8;
                            if est < *out_budget {
                                *out_budget = out_budget.saturating_sub(est);
                                keys_map.insert(k, child);
                            } else {
                                truncated = true;
                            }
                        } else {
                            truncated = true;
                            match self.skip_value(depth + 1) {
                                Ok(()) => {}
                                Err(JsonScanError::TooLarge(_)) => {
                                    self.truncated_by_scan_cap = true;
                                    break;
                                }
                                Err(e) => return Err(e),
                            }
                        }
                        self.skip_ws();
                        match self.peek() {
                            Some(b',') => self.pos += 1,
                            Some(b'}') => {
                                self.pos += 1;
                                break;
                            }
                            None if self.pos >= self.scan_cap => {
                                self.truncated_by_scan_cap = true;
                                truncated = true;
                                break;
                            }
                            _ => {
                                return Err(JsonScanError::InvalidJson(format!(
                                    "expected ',' or '}}' at byte {}",
                                    self.pos
                                )));
                            }
                        }
                    }
                }
                Ok(JsonValue::object([
                    ("type", JsonValue::String("object".into())),
                    ("keyCount", JsonValue::Number(key_count as f64)),
                    ("keys", JsonValue::Object(keys_map)),
                    ("truncated", JsonValue::Bool(truncated || self.truncated_by_scan_cap)),
                ]))
            }
            Some(b'[') => {
                if depth >= opts.max_depth {
                    match self.skip_value(depth) {
                        Ok(()) => {}
                        Err(JsonScanError::TooLarge(_)) => self.truncated_by_scan_cap = true,
                        Err(e) => return Err(e),
                    }
                    return Ok(JsonValue::object([
                        ("type", JsonValue::String("array".into())),
                        ("truncated", JsonValue::Bool(true)),
                    ]));
                }
                self.pos += 1;
                self.skip_ws();
                let mut length = 0usize;
                let mut sample: Option<JsonValue> = None;
                let mut truncated = false;
                if self.peek() == Some(b']') {
                    self.pos += 1;
                } else {
                    loop {
                        self.skip_ws();
                        if !self.check_scan_cap() {
                            truncated = true;
                            break;
                        }
                        if length == 0 && *out_budget > 128 {
                            let s = self.outline_value(depth + 1, opts, out_budget)?;
                            let est = estimate_json_bytes(&s) + 16;
                            *out_budget = out_budget.saturating_sub(est);
                            sample = Some(s);
                        } else {
                            match self.skip_value(depth + 1) {
                                Ok(()) => {}
                                Err(JsonScanError::TooLarge(_)) => {
                                    self.truncated_by_scan_cap = true;
                                    truncated = true;
                                    break;
                                }
                                Err(e) => return Err(e),
                            }
                        }
                        length += 1;
                        self.skip_ws();
                        match self.peek() {
                            Some(b',') => self.pos += 1,
                            Some(b']') => {
                                self.pos += 1;
                                break;
                            }
                            None if self.pos >= self.scan_cap => {
                                self.truncated_by_scan_cap = true;
                                truncated = true;
                                break;
                            }
                            _ => {
                                return Err(JsonScanError::InvalidJson(format!(
                                    "expected ',' or ']' at byte {}",
                                    self.pos
                                )));
                            }
                        }
                    }
                }
                let mut map = BTreeMap::new();
                map.insert("type".into(), JsonValue::String("array".into()));
                map.insert("length".into(), JsonValue::Number(length as f64));
                if let Some(s) = sample {
                    map.insert("sample".into(), s);
                }
                map.insert(
                    "truncated".into(),
                    JsonValue::Bool(truncated || self.truncated_by_scan_cap),
                );
                Ok(JsonValue::Object(map))
            }
            Some(b'"') => {
                let (preview, byte_len, trunc) =
                    self.read_string_bounded_chars(opts.max_sample_chars)?;
                let mut map = BTreeMap::new();
                map.insert("type".into(), JsonValue::String("string".into()));
                map.insert("byteLength".into(), JsonValue::Number(byte_len as f64));
                map.insert("preview".into(), JsonValue::String(preview));
                if trunc {
                    map.insert("truncated".into(), JsonValue::Bool(true));
                }
                Ok(JsonValue::Object(map))
            }
            Some(b't') => {
                self.expect_lit(b"true")?;
                Ok(JsonValue::object([
                    ("type", JsonValue::String("boolean".into())),
                    ("preview", JsonValue::Bool(true)),
                ]))
            }
            Some(b'f') => {
                self.expect_lit(b"false")?;
                Ok(JsonValue::object([
                    ("type", JsonValue::String("boolean".into())),
                    ("preview", JsonValue::Bool(false)),
                ]))
            }
            Some(b'n') => {
                self.expect_lit(b"null")?;
                Ok(JsonValue::object([
                    ("type", JsonValue::String("null".into())),
                ]))
            }
            Some(b'-' | b'0'..=b'9') => {
                let n = self.read_number()?;
                Ok(JsonValue::object([
                    ("type", JsonValue::String("number".into())),
                    ("preview", JsonValue::Number(n)),
                ]))
            }
            _ => Err(JsonScanError::InvalidJson(format!(
                "unexpected token at byte {}",
                self.pos
            ))),
        }
    }

    /// Materialize a bounded JSON value (enforcing `rem_bytes` and `rem_nodes`).
    fn parse_value_bounded(
        &mut self,
        depth: usize,
        rem_bytes: &mut usize,
        rem_nodes: &mut usize,
    ) -> Result<JsonValue, JsonScanError> {
        if depth > MAX_JSON_SCAN_DEPTH {
            return Err(JsonScanError::InvalidJson("JSON depth exceeded".into()));
        }
        if *rem_nodes == 0 {
            return Err(JsonScanError::TooLarge("selection node budget exceeded".into()));
        }
        *rem_nodes -= 1;
        self.skip_ws();
        self.maybe_charge(false)?;
        match self.peek() {
            Some(b'"') => {
                let cap = (*rem_bytes).min(MAX_SELECT_BYTES);
                let (s, total, trunc) = self.read_string_bounded(cap)?;
                if trunc || total > *rem_bytes {
                    return Err(JsonScanError::TooLarge("selection maxBytes exceeded".into()));
                }
                *rem_bytes = rem_bytes.saturating_sub(s.len() + 2);
                Ok(JsonValue::String(s))
            }
            Some(b'{') => {
                self.pos += 1;
                self.skip_ws();
                let mut map = BTreeMap::new();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                loop {
                    self.skip_ws();
                    let (k, total, trunc) = self.read_string_bounded((*rem_bytes).min(1024))?;
                    if trunc || total + 4 > *rem_bytes {
                        return Err(JsonScanError::TooLarge("selection maxBytes exceeded".into()));
                    }
                    *rem_bytes = rem_bytes.saturating_sub(k.len() + 4);
                    self.skip_ws();
                    self.expect_byte(b':')?;
                    let v = self.parse_value_bounded(depth + 1, rem_bytes, rem_nodes)?;
                    map.insert(k, v);
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(JsonValue::Object(map));
                        }
                        _ => {
                            return Err(JsonScanError::InvalidJson(format!(
                                "expected ',' or '}}' at byte {}",
                                self.pos
                            )));
                        }
                    }
                }
            }
            Some(b'[') => {
                self.pos += 1;
                self.skip_ws();
                let mut arr = Vec::new();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(JsonValue::Array(arr));
                }
                loop {
                    if *rem_bytes < 2 {
                        return Err(JsonScanError::TooLarge("selection maxBytes exceeded".into()));
                    }
                    *rem_bytes -= 2;
                    let v = self.parse_value_bounded(depth + 1, rem_bytes, rem_nodes)?;
                    arr.push(v);
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(JsonValue::Array(arr));
                        }
                        _ => {
                            return Err(JsonScanError::InvalidJson(format!(
                                "expected ',' or ']' at byte {}",
                                self.pos
                            )));
                        }
                    }
                }
            }
            Some(b't') => {
                self.expect_lit(b"true")?;
                if *rem_bytes < 5 {
                    return Err(JsonScanError::TooLarge("jsonSelect maxBytes exceeded".into()));
                }
                *rem_bytes -= 5;
                Ok(JsonValue::Bool(true))
            }
            Some(b'f') => {
                self.expect_lit(b"false")?;
                if *rem_bytes < 6 {
                    return Err(JsonScanError::TooLarge("jsonSelect maxBytes exceeded".into()));
                }
                *rem_bytes -= 6;
                Ok(JsonValue::Bool(false))
            }
            Some(b'n') => {
                self.expect_lit(b"null")?;
                if *rem_bytes < 5 {
                    return Err(JsonScanError::TooLarge("jsonSelect maxBytes exceeded".into()));
                }
                *rem_bytes -= 5;
                Ok(JsonValue::Null)
            }
            Some(b'-' | b'0'..=b'9') => {
                let n = self.read_number()?;
                if *rem_bytes < 8 {
                    return Err(JsonScanError::TooLarge("jsonSelect maxBytes exceeded".into()));
                }
                *rem_bytes -= 8;
                Ok(JsonValue::Number(n))
            }
            _ => Err(JsonScanError::InvalidJson(format!(
                "unexpected token at byte {}",
                self.pos
            ))),
        }
    }

    /// Materialize ONLY keys in `fields` from an object, skipping all other fields in O(1) memory!
    fn parse_projected_object(
        &mut self,
        depth: usize,
        fields: &[String],
        rem_bytes: &mut usize,
        rem_nodes: &mut usize,
    ) -> Result<JsonValue, JsonScanError> {
        self.expect_byte(b'{')?;
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let (k, _, trunc) = self.read_string_bounded(256)?;
            self.skip_ws();
            self.expect_byte(b':')?;
            if !trunc && fields.iter().any(|f| f == &k) {
                if k.len() + 4 > *rem_bytes {
                    return Err(JsonScanError::TooLarge("selection maxBytes exceeded".into()));
                }
                *rem_bytes = rem_bytes.saturating_sub(k.len() + 4);
                let v = self.parse_value_bounded(depth + 1, rem_bytes, rem_nodes)?;
                map.insert(k, v);
            } else {
                self.skip_value(depth + 1)?;
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => {
                    return Err(JsonScanError::InvalidJson(format!(
                        "expected ',' or '}}' at byte {}",
                        self.pos
                    )));
                }
            }
        }
    }

    /// Navigate directly to an RFC 6901 pointer segment sequence, skipping sibling subtrees in O(1) memory.
    fn navigate_pointer(&mut self, segments: &[String]) -> Result<(), JsonScanError> {
        for (seg_idx, seg) in segments.iter().enumerate() {
            self.skip_ws();
            match self.peek() {
                Some(b'{') => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.peek() == Some(b'}') {
                        return Err(JsonScanError::NotFound(format!(
                            "pointer key '{seg}' not found"
                        )));
                    }
                    let mut found = false;
                    loop {
                        self.skip_ws();
                        let (k, _, trunc) = self.read_string_bounded(512)?;
                        self.skip_ws();
                        self.expect_byte(b':')?;
                        if !trunc && &k == seg {
                            found = true;
                            break;
                        }
                        self.skip_value(seg_idx + 1)?;
                        self.skip_ws();
                        match self.peek() {
                            Some(b',') => self.pos += 1,
                            Some(b'}') => break,
                            _ => {
                                return Err(JsonScanError::InvalidJson(format!(
                                    "expected ',' or '}}' at byte {}",
                                    self.pos
                                )));
                            }
                        }
                    }
                    if !found {
                        return Err(JsonScanError::NotFound(format!(
                            "pointer key '{seg}' not found"
                        )));
                    }
                }
                Some(b'[') => {
                    if !is_canonical_rfc6901_array_index(seg) {
                        return Err(JsonScanError::NotFound(format!(
                            "array pointer segment '{seg}' is not a canonical RFC 6901 index"
                        )));
                    }
                    let target_idx: usize = seg.parse().map_err(|_| {
                        JsonScanError::NotFound(format!(
                            "array pointer segment '{seg}' is not a valid index"
                        ))
                    })?;
                    self.pos += 1;
                    self.skip_ws();
                    if self.peek() == Some(b']') {
                        return Err(JsonScanError::NotFound(format!(
                            "array index {target_idx} out of bounds (empty array)"
                        )));
                    }
                    let mut cur = 0usize;
                    let mut found = false;
                    loop {
                        if cur == target_idx {
                            found = true;
                            break;
                        }
                        self.skip_value(seg_idx + 1)?;
                        cur += 1;
                        self.skip_ws();
                        match self.peek() {
                            Some(b',') => self.pos += 1,
                            Some(b']') => break,
                            _ => {
                                return Err(JsonScanError::InvalidJson(format!(
                                    "expected ',' or ']' at byte {}",
                                    self.pos
                                )));
                            }
                        }
                    }
                    if !found {
                        return Err(JsonScanError::NotFound(format!(
                            "array index {target_idx} out of bounds (length {cur})"
                        )));
                    }
                }
                _ => {
                    return Err(JsonScanError::NotFound(format!(
                        "cannot traverse segment '{seg}' into scalar value"
                    )));
                }
            }
        }
        Ok(())
    }
}

/// Parse an RFC 6901 JSON Pointer (`""`, `"/items"`, `"/a~1b/0"`), enforcing byte and depth bounds
/// before allocation.
pub fn parse_json_pointer(pointer: &str) -> Result<Vec<String>, JsonScanError> {
    if pointer.len() > 4096 {
        return Err(JsonScanError::InvalidPointer(format!(
            "RFC 6901 JSON pointer length ({}) exceeds 4096-byte limit",
            pointer.len()
        )));
    }
    if pointer.is_empty() {
        return Ok(Vec::new());
    }
    if !pointer.starts_with('/') {
        return Err(JsonScanError::InvalidPointer(format!(
            "RFC 6901 JSON pointer must be empty or start with '/' (got '{pointer}')"
        )));
    }
    let mut out = Vec::new();
    for raw in pointer[1..].split('/') {
        if out.len() >= MAX_JSON_SCAN_DEPTH {
            return Err(JsonScanError::InvalidPointer(format!(
                "RFC 6901 JSON pointer depth exceeds limit ({MAX_JSON_SCAN_DEPTH})"
            )));
        }
        let mut decoded = String::with_capacity(raw.len());
        let mut chars = raw.chars();
        while let Some(c) = chars.next() {
            if c == '~' {
                match chars.next() {
                    Some('0') => decoded.push('~'),
                    Some('1') => decoded.push('/'),
                    _ => {
                        return Err(JsonScanError::InvalidPointer(format!(
                            "invalid '~' escape in JSON pointer '{pointer}'"
                        )));
                    }
                }
            } else {
                decoded.push(c);
            }
        }
        out.push(decoded);
    }
    Ok(out)
}

fn is_canonical_rfc6901_array_index(seg: &str) -> bool {
    let b = seg.as_bytes();
    match b {
        [] => false,
        [b'0'] => true,
        [first, rest @ ..] => {
            (b'1'..=b'9').contains(first) && rest.iter().all(|c| c.is_ascii_digit())
        }
    }
}

/// Produce a compact `< 4 KiB` structural outline of JSON `bytes` without building a DOM tree.
pub fn json_outline_bytes<F>(
    bytes: &[u8],
    opts: &JsonOutlineOptions,
    charge_fn: F,
) -> Result<JsonValue, JsonScanError>
where
    F: FnMut(usize) -> Result<(), JsonScanError>,
{
    let mut clamped = opts.clone();
    clamped.max_depth = clamped.max_depth.clamp(1, MAX_OUTLINE_DEPTH);
    clamped.max_keys = clamped.max_keys.clamp(1, MAX_OUTLINE_KEYS);
    clamped.max_sample_chars = clamped.max_sample_chars.clamp(1, MAX_OUTLINE_SAMPLE_CHARS);
    clamped.max_scan_bytes = clamped.max_scan_bytes.clamp(1024, MAX_JSON_SCAN_BYTES);

    let mut scanner = Scanner::new(bytes, clamped.max_scan_bytes, charge_fn);
    let mut out_budget = MAX_OUTLINE_OUTPUT_BYTES - 128;
    let mut outline = scanner.outline_value(0, &clamped, &mut out_budget)?;
    if !scanner.truncated_by_scan_cap {
        scanner.skip_ws();
        if scanner.peek().is_some() {
            return Err(JsonScanError::InvalidJson(format!(
                "trailing non-whitespace token at byte {}",
                scanner.pos
            )));
        }
    }
    scanner.maybe_charge(true)?;
    if let JsonValue::Object(ref mut map) = outline {
        map.insert("scannedBytes".into(), JsonValue::Number(scanner.pos as f64));
    }
    Ok(outline)
}

/// Select a bounded slice / projected subset at RFC 6901 `pointer` from JSON `bytes` in O(1) skip memory.
pub fn json_select_bytes<F>(
    bytes: &[u8],
    pointer: &str,
    opts: &JsonSelectOptions,
    charge_fn: F,
) -> Result<JsonValue, JsonScanError>
where
    F: FnMut(usize) -> Result<(), JsonScanError>,
{
    let segments = parse_json_pointer(pointer)?;
    let limit = opts.limit.clamp(1, MAX_SELECT_LIMIT);
    let max_bytes = opts.max_bytes.clamp(256, MAX_SELECT_BYTES);
    let max_scan_bytes = opts.max_scan_bytes.clamp(1024, MAX_JSON_SCAN_BYTES);

    let mut scanner = Scanner::new(bytes, max_scan_bytes, charge_fn);
    scanner.navigate_pointer(&segments)?;
    scanner.skip_ws();

    let mut rem_bytes = max_bytes;
    let mut rem_nodes = MAX_SELECT_NODES;
    let mut truncated = false;
    let mut total_length: Option<usize> = None;

    let value = match scanner.peek() {
        Some(b'[') => {
            scanner.pos += 1;
            scanner.skip_ws();
            let mut items = Vec::new();
            let mut idx = 0usize;
            if scanner.peek() == Some(b']') {
                scanner.pos += 1;
                total_length = Some(0);
            } else {
                loop {
                    scanner.skip_ws();
                    if !scanner.check_scan_cap() {
                        truncated = true;
                        break;
                    }
                    if idx < opts.offset {
                        match scanner.skip_value(segments.len() + 1) {
                            Ok(()) => {}
                            Err(JsonScanError::TooLarge(_)) => {
                                truncated = true;
                                break;
                            }
                            Err(e) => return Err(e),
                        }
                    } else if items.len() < limit && !truncated {
                        let res = if let Some(ref fields) = opts.fields
                            && scanner.peek() == Some(b'{')
                        {
                            scanner.parse_projected_object(
                                segments.len() + 1,
                                fields,
                                &mut rem_bytes,
                                &mut rem_nodes,
                            )
                        } else {
                            scanner.parse_value_bounded(
                                segments.len() + 1,
                                &mut rem_bytes,
                                &mut rem_nodes,
                            )
                        };
                        match res {
                            Ok(v) => items.push(v),
                            Err(JsonScanError::TooLarge(_)) => {
                                truncated = true;
                                // Best-effort finish count if under scan cap is not safe after partial parse; break cleanly.
                                break;
                            }
                            Err(e) => return Err(e),
                        }
                    } else {
                        // Past `offset + limit`: skip remaining elements in O(1) memory to report exact `totalLength`.
                        match scanner.skip_value(segments.len() + 1) {
                            Ok(()) => {}
                            Err(JsonScanError::TooLarge(_)) => {
                                truncated = true;
                                break;
                            }
                            Err(e) => return Err(e),
                        }
                    }
                    idx += 1;
                    scanner.skip_ws();
                    match scanner.peek() {
                        Some(b',') => scanner.pos += 1,
                        Some(b']') => {
                            scanner.pos += 1;
                            if !truncated {
                                total_length = Some(idx);
                            }
                            break;
                        }
                        None if scanner.pos >= scanner.scan_cap => {
                            truncated = true;
                            break;
                        }
                        _ => {
                            return Err(JsonScanError::InvalidJson(format!(
                                "expected ',' or ']' at byte {}",
                                scanner.pos
                            )));
                        }
                    }
                }
            }
            if let Some(tot) = total_length
                && opts.offset.saturating_add(items.len()) < tot
            {
                truncated = true;
            }
            JsonValue::Array(items)
        }
        Some(b'{') => {
            if let Some(ref fields) = opts.fields {
                scanner.parse_projected_object(
                    segments.len(),
                    fields,
                    &mut rem_bytes,
                    &mut rem_nodes,
                )?
            } else {
                scanner.parse_value_bounded(segments.len(), &mut rem_bytes, &mut rem_nodes)?
            }
        }
        _ => scanner.parse_value_bounded(segments.len(), &mut rem_bytes, &mut rem_nodes)?,
    };

    scanner.maybe_charge(true)?;
    let mut map = BTreeMap::new();
    map.insert("value".into(), value);
    if let Some(tot) = total_length {
        map.insert("totalLength".into(), JsonValue::Number(tot as f64));
    }
    map.insert(
        "truncated".into(),
        JsonValue::Bool(truncated || scanner.truncated_by_scan_cap),
    );
    map.insert("scannedBytes".into(), JsonValue::Number(scanner.pos as f64));
    Ok(JsonValue::Object(map))
}

fn estimate_json_bytes(v: &JsonValue) -> usize {
    match v {
        JsonValue::Null => 4,
        JsonValue::Bool(_) => 5,
        JsonValue::Number(_) => 8,
        JsonValue::String(s) => s.len() + 2,
        JsonValue::Array(a) => 2 + a.iter().map(estimate_json_bytes).sum::<usize>(),
        JsonValue::Object(m) => {
            2 + m
                .iter()
                .map(|(k, v)| k.len() + 4 + estimate_json_bytes(v))
                .sum::<usize>()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn outline_and_select_multi_megabyte_minified_json() {
        // Build a ~4 MiB single-line minified JSON payload with 20,000 rows.
        let mut buf = String::with_capacity(4_500_000);
        buf.push_str("{\"meta\":{\"source\":\"mcp\",\"version\":2},\"items\":[");
        for i in 0..20_000usize {
            if i > 0 {
                buf.push(',');
            }
            buf.push_str(&format!(
                "{{\"id\":{i},\"name\":\"item-{i}\",\"padding\":\"{}\",\"tags\":[\"a\",\"b\"]}}",
                "x".repeat(150)
            ));
        }
        buf.push_str("]}");
        assert!(buf.len() > 3_500_000);

        let mut charged = 0usize;
        let outline = json_outline_bytes(buf.as_bytes(), &JsonOutlineOptions::default(), |d| {
            charged += d;
            Ok(())
        })
        .unwrap();
        assert!(charged >= buf.len());
        let outline_json = outline.to_json_string();
        assert!(
            outline_json.len() < 2048,
            "outline must be < 2 KiB, got {}",
            outline_json.len()
        );
        let items = outline.get("keys").unwrap().get("items").unwrap();
        assert_eq!(items.get("type").and_then(JsonValue::as_str), Some("array"));
        assert_eq!(items.get("length").and_then(JsonValue::as_u64), Some(20_000));
        assert!(
            items
                .get("sample")
                .unwrap()
                .get("keys")
                .unwrap()
                .get("id")
                .is_some()
        );

        let sel = json_select_bytes(
            buf.as_bytes(),
            "/items",
            &JsonSelectOptions {
                offset: 15_000,
                limit: 3,
                fields: Some(vec!["id".into(), "name".into()]),
                ..Default::default()
            },
            |_| Ok(()),
        )
        .unwrap();
        assert_eq!(sel.get("totalLength").and_then(JsonValue::as_u64), Some(20_000));
        assert_eq!(sel.get("truncated").and_then(JsonValue::as_bool), Some(true));
        let arr = sel.get("value").and_then(JsonValue::as_array).unwrap();
        assert_eq!(arr.len(), 3);
        assert_eq!(arr[0].get("id").and_then(JsonValue::as_u64), Some(15_000));
        assert_eq!(
            arr[2].get("name").and_then(JsonValue::as_str),
            Some("item-15002")
        );
        // Projected out `padding` and `tags`!
        assert!(arr[0].get("padding").is_none());
    }

    #[test]
    fn pointer_escaping_and_fuel_abort() {
        let data = br#"{"a/b":{"c~d":[{"ok":true}]}}"#;
        let sel = json_select_bytes(
            data,
            "/a~1b/c~0d/0/ok",
            &JsonSelectOptions::default(),
            |_| Ok(()),
        )
        .unwrap();
        assert_eq!(sel.get("value").and_then(JsonValue::as_bool), Some(true));

        let big = format!("[{}]", vec!["1"; 5000].join(","));
        let mut budget = 100usize;
        let err = json_outline_bytes(big.as_bytes(), &JsonOutlineOptions::default(), |d| {
            if d > budget {
                return Err(JsonScanError::OutOfFuel);
            }
            budget -= d;
            Ok(())
        });
        assert_eq!(err, Err(JsonScanError::OutOfFuel));
    }
}
