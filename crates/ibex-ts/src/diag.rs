//! All-at-once structured diagnostics (`IBXxxxx`), byte-offset line mapping, and JSON formatting.
//!
//! @ref LLP 0017#2-codegen-enforced-efficiency-certification---certify — structured diagnostics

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
        if !self.why.is_empty() {
            let _ = write!(out, "\n  why: {}", self.why);
        }
        if !self.fix_hint.is_empty() {
            let _ = write!(out, "\n  fix: {}", self.fix_hint);
        }
        out
    }
}

/// Fast O(N)-build, O(log N)-query byte-offset to 1-based `(line, col)` index.
pub struct LineIndex {
    starts: Vec<u32>,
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
        Self { starts }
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

    pub fn error(
        &mut self,
        code: &'static str,
        offset: u32,
        message: impl Into<String>,
        why: impl Into<String>,
        fix_hint: impl Into<String>,
    ) {
        let (line, col) = self.lines.line_col(offset);
        self.items.push(Diagnostic {
            code,
            severity: Severity::Error,
            file: self.file.clone(),
            line,
            col,
            message: message.into(),
            why: why.into(),
            fix_hint: fix_hint.into(),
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
        self.items.push(Diagnostic {
            code,
            severity: Severity::Error,
            file: self.file.clone(),
            line,
            col,
            message: message.into(),
            why: why.into(),
            fix_hint: fix_hint.into(),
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
        self.items.push(Diagnostic {
            code,
            severity: Severity::Warning,
            file: self.file.clone(),
            line,
            col,
            message: message.into(),
            why: why.into(),
            fix_hint: fix_hint.into(),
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
        out.push('}');
    }
    out.push_str("]}");
    out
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
