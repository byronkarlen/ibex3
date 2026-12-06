//! Hostile-source compilation bounds (`CompileLimits`) and structured `CompileDiagnostic`
//! extraction helpers (`LLP 0014.000 §2.6`).
//!
//! Uses an O(n) pre-parse delimiter depth scan plus an iterative (zero-recursion) AST depth
//! pass over Oxc's flat `AstNodes` arena so deeply nested adversarial input fails cleanly with
//! a structured `CompileError` instead of overflowing the compiler thread stack.
//!
//! @ref LLP 0014.000#26-structured-compilediagnostic--hostile-input-compilelimits — CompileLimits & CompileDiagnostic

use oxc_diagnostics::OxcDiagnostic;
use oxc_semantic::Semantic;

use crate::{CompileDiagnostic, CompileError, Result, debug_info::LineIndex};

/// Configurable bounds guarding `ibex-compile` against adversarial or runaway agent-generated source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompileLimits {
    /// Maximum source length in bytes (`0` = unlimited). Default: 4 MiB.
    pub max_source_bytes: usize,
    /// Maximum lexical / AST nesting depth (`0` = unlimited). Default: 256.
    pub max_ast_depth: usize,
    /// Maximum compiled function units per module (`0` = unlimited). Default: 8,192.
    pub max_functions: usize,
}

impl Default for CompileLimits {
    fn default() -> Self {
        Self {
            max_source_bytes: 4 * 1024 * 1024,
            max_ast_depth: 256,
            max_functions: 8_192,
        }
    }
}

impl CompileLimits {
    pub const fn unlimited() -> Self {
        Self {
            max_source_bytes: 0,
            max_ast_depth: 0,
            max_functions: 0,
        }
    }
}

/// Extract a bounded single source line (`1`-based) for agent diagnostic display.
pub(crate) fn extract_source_line(source: &str, line_1based: u32) -> Option<String> {
    if line_1based == 0 {
        return None;
    }
    let line = source.lines().nth((line_1based - 1) as usize)?;
    if line.len() > 240 {
        let mut cut = 240;
        while cut > 0 && !line.is_char_boundary(cut) {
            cut -= 1;
        }
        Some(format!("{}...", &line[..cut]))
    } else {
        Some(line.to_owned())
    }
}

/// Pre-parse source length and O(n) delimiter-depth check so adversarial nesting never
/// reaches Oxc's recursive descent parser.
pub fn check_source_limits(source: &str, filename: &str, limits: &CompileLimits) -> Result<()> {
    check_source_limits_with_offset(source, filename, limits, 0, None)
}

pub(crate) fn check_source_limits_with_offset(
    source: &str,
    filename: &str,
    limits: &CompileLimits,
    line_offset: i32,
    raw_source: Option<&str>,
) -> Result<()> {
    if limits.max_source_bytes > 0 && source.len() > limits.max_source_bytes {
        let msg = format!(
            "source size {} bytes exceeds max_source_bytes limit ({})",
            source.len(),
            limits.max_source_bytes
        );
        return Err(CompileError::with_diagnostics(
            msg.clone(),
            vec![CompileDiagnostic {
                file: filename.to_owned(),
                line: 1,
                col: 1,
                end_line: None,
                end_col: None,
                code: "E_SOURCE_TOO_LARGE".to_owned(),
                message: msg,
                source_line: None,
            }],
        ));
    }
    if limits.max_ast_depth > 0
        && let Some((raw_line, col, depth)) =
            find_excessive_delimiter_depth(source, limits.max_ast_depth)
    {
        let line = if line_offset != 0 {
            (raw_line as i64 - line_offset as i64).max(1) as u32
        } else {
            raw_line
        };
        let msg = format!(
            "nesting depth {depth} exceeds max_ast_depth limit ({})",
            limits.max_ast_depth
        );
        return Err(CompileError::with_diagnostics(
            format!("{filename}:{line}:{col}: {msg}"),
            vec![CompileDiagnostic {
                file: filename.to_owned(),
                line,
                col,
                end_line: None,
                end_col: None,
                code: "E_AST_DEPTH_EXCEEDED".to_owned(),
                message: msg,
                source_line: match raw_source {
                    Some(raw) => extract_source_line(raw, line),
                    None => extract_source_line(source, raw_line),
                },
            }],
        ));
    }
    Ok(())
}

/// Iterative O(N) depth check over Oxc's flat `AstNodes` arena catching non-bracket nesting
/// (e.g. deeply chained `if (...) if (...) ...` or binary operator towers) before lowering.
#[allow(dead_code)]
pub(crate) fn check_semantic_ast_depth(
    source: &str,
    filename: &str,
    semantic: &Semantic<'_>,
    limits: &CompileLimits,
) -> Result<()> {
    check_semantic_ast_depth_with_offset(source, filename, semantic, limits, 0, None)
}

pub(crate) fn check_semantic_ast_depth_with_offset(
    source: &str,
    filename: &str,
    semantic: &Semantic<'_>,
    limits: &CompileLimits,
    line_offset: i32,
    raw_source: Option<&str>,
) -> Result<()> {
    if limits.max_ast_depth == 0 {
        return Ok(());
    }
    let nodes = semantic.nodes();
    let count = nodes.len();
    if count == 0 {
        return Ok(());
    }
    // Note: Oxc's `AstNodes` is populated in pre-order (parent index < child index),
    // but we handle arbitrary parent order safely with memoization + a tiny explicit stack.
    let mut depths = vec![0u32; count];
    let mut chain: Vec<usize> = Vec::new();
    let limit = limits.max_ast_depth as u32;
    for raw_id in 0..count {
        if depths[raw_id] != 0 {
            continue;
        }
        chain.clear();
        let mut cur = raw_id;
        let mut base_depth = 0u32;
        loop {
            if depths[cur] != 0 {
                base_depth = depths[cur];
                break;
            }
            chain.push(cur);
            let nid = oxc_semantic::NodeId::from_usize(cur);
            let parent = nodes.parent_id(nid).index();
            if parent == cur || parent >= count {
                break;
            }
            cur = parent;
        }
        let mut d = base_depth;
        for &idx in chain.iter().rev() {
            d = d.saturating_add(1);
            depths[idx] = d;
            if d > limit {
                let nid = oxc_semantic::NodeId::from_usize(idx);
                let span = oxc_span::GetSpan::span(&nodes.kind(nid));
                let li = LineIndex::with_line_offset(source, line_offset);
                let (line, col) = li.line_col(span.start);
                let (raw_line, _) = li.raw_line_col(span.start);
                let msg = format!(
                    "AST nesting depth {d} exceeds max_ast_depth limit ({})",
                    limits.max_ast_depth
                );
                return Err(CompileError::with_diagnostics(
                    format!("{filename}:{line}:{col}: {msg}"),
                    vec![CompileDiagnostic {
                        file: filename.to_owned(),
                        line,
                        col,
                        end_line: None,
                        end_col: None,
                        code: "E_AST_DEPTH_EXCEEDED".to_owned(),
                        message: msg,
                        source_line: match raw_source {
                    Some(raw) => extract_source_line(raw, line),
                    None => extract_source_line(source, raw_line),
                },
                    }],
                ));
            }
        }
    }
    Ok(())
}

/// Reject modules exceeding `limits.max_functions`.
pub(crate) fn check_function_count(
    filename: &str,
    fn_count: usize,
    limits: &CompileLimits,
) -> Result<()> {
    if limits.max_functions > 0 && fn_count > limits.max_functions {
        let msg = format!(
            "module defines {fn_count} functions, exceeding max_functions limit ({})",
            limits.max_functions
        );
        return Err(CompileError::with_diagnostics(
            format!("{filename}: {msg}"),
            vec![CompileDiagnostic {
                file: filename.to_owned(),
                line: 1,
                col: 1,
                end_line: None,
                end_col: None,
                code: "E_TOO_MANY_FUNCTIONS".to_owned(),
                message: msg,
                source_line: None,
            }],
        ));
    }
    Ok(())
}

/// Convert Oxc parser/semantic diagnostics into structured [`CompileDiagnostic`] entries
/// with exact 1-based `(line, col)` and source-line context.
pub(crate) fn oxc_diagnostics_to_structured(
    source: &str,
    filename: &str,
    code: &str,
    diags: &[OxcDiagnostic],
) -> Vec<CompileDiagnostic> {
    oxc_diagnostics_to_structured_with_offset(source, filename, code, diags, 0, None)
}

pub(crate) fn oxc_diagnostics_to_structured_with_offset(
    source: &str,
    filename: &str,
    code: &str,
    diags: &[OxcDiagnostic],
    line_offset: i32,
    raw_source: Option<&str>,
) -> Vec<CompileDiagnostic> {
    let li = LineIndex::with_line_offset(source, line_offset);
    let mut out = Vec::with_capacity(diags.len());
    for d in diags {
        let (line, col, end_line, end_col) = if let Some(label) = d.labels.first() {
            let start = label.offset();
            let (sl, sc) = li.line_col(start);
            let end_off = label.offset().saturating_add(label.len());
            let (el, ec) = li.line_col(end_off);
            (sl, sc, Some(el), Some(ec))
        } else {
            (1, 1, None, None)
        };
        let source_line = extract_source_line(raw_source.unwrap_or(source), line);
        out.push(CompileDiagnostic {
            file: filename.to_owned(),
            line,
            col,
            end_line,
            end_col,
            code: code.to_owned(),
            message: d.message.to_string(),
            source_line,
        });
    }
    out
}

/// Single-pass lexical pre-parse nesting scanner guarding Oxc's recursive descent parser
/// against bracket towers, regex-desynced quotes, chained unaries/ternaries/assignments/powers,
/// and braceless control-statement chains.
/// @ref LLP 0007.013#23-faster-ibex-compile-precomputed-irliveness-ascii-lineindex--fast-limitsrs-irrs-debug_infors-limitsrs — short-source fast-exit & bulk comment/string/ws skips
fn find_excessive_delimiter_depth(source: &str, max_depth: usize) -> Option<(u32, u32, usize)> {
    let bytes = source.as_bytes();
    if bytes.len() <= max_depth {
        return None;
    }
    let mut i = 0usize;
    let mut line = 1u32;
    let mut col = 1u32;
    let mut depth = 0usize;
    let mut in_single = false;
    let mut in_double = false;
    let mut in_line_comment = false;
    let mut in_block_comment = false;
    let mut in_regex = false;
    let mut in_regex_class = false;
    // Track template string nesting: each entry is the brace depth at which `${` opened.
    let mut template_expr_depths: Vec<usize> = Vec::new();
    let mut in_template = false;
    // Track whether `/` starts a regex literal (true after operators/keywords/open-delims).
    let mut prev_allows_regex = true;
    // Track non-bracket recursive-descent nesting chains inside a statement.
    let mut unary_run = 0usize;
    let mut ternary_chain = 0usize;
    let mut right_assoc_chain = 0usize;
    let mut control_chain = 0usize;
    let mut after_control_header = false;
    let mut control_paren_target: Option<usize> = None;

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            col = 1;
            in_line_comment = false;
            // JS single/double-quoted strings & regex literals cannot span unescaped newlines.
            in_single = false;
            in_double = false;
            in_regex = false;
            in_regex_class = false;
            if !prev_allows_regex {
                right_assoc_chain = 0;
                ternary_chain = 0;
            }
            i += 1;
            continue;
        }
        if in_line_comment {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
                col += 1;
            }
            continue;
        }
        if in_block_comment {
            if b == b'*' && bytes.get(i + 1) == Some(&b'/') {
                in_block_comment = false;
                i += 2;
                col += 2;
            } else {
                i += 1;
                col += 1;
            }
            continue;
        }
        if in_regex {
            if b == b'\\' {
                if bytes.get(i + 1) == Some(&b'\n') {
                    in_regex = false;
                    in_regex_class = false;
                    i += 1;
                    col += 1;
                } else {
                    i += 2;
                    col += 2;
                }
                continue;
            }
            if b == b'[' {
                in_regex_class = true;
            } else if b == b']' {
                in_regex_class = false;
            } else if b == b'/' && !in_regex_class {
                in_regex = false;
                prev_allows_regex = false;
                unary_run = 0;
            }
            i += 1;
            col += 1;
            continue;
        }
        if in_single || in_double {
            let quote = if in_single { b'\'' } else { b'"' };
            while i < bytes.len() {
                let c = bytes[i];
                if c == quote || c == b'\\' || c == b'\n' {
                    break;
                }
                i += 1;
                col += 1;
            }
            if i >= bytes.len() {
                break;
            }
            let b = bytes[i];
            if b == b'\n' {
                continue;
            }
            if b == b'\\' {
                if bytes.get(i + 1) == Some(&b'\n') {
                    line += 1;
                    col = 1;
                    i += 2;
                } else if bytes.get(i + 1) == Some(&b'\r') && bytes.get(i + 2) == Some(&b'\n') {
                    line += 1;
                    col = 1;
                    i += 3;
                } else {
                    i += 2;
                    col += 2;
                }
                continue;
            }
            in_single = false;
            in_double = false;
            prev_allows_regex = false;
            unary_run = 0;
            after_control_header = false;
            control_chain = 0;
            i += 1;
            col += 1;
            continue;
        }
        if in_template {
            if b == b'\\' {
                if bytes.get(i + 1) == Some(&b'\n') {
                    line += 1;
                    col = 1;
                    i += 2;
                } else {
                    i += 2;
                    col += 2;
                }
                continue;
            }
            if b == b'`' {
                in_template = false;
                prev_allows_regex = false;
                unary_run = 0;
                i += 1;
                col += 1;
                continue;
            }
            if b == b'$' && bytes.get(i + 1) == Some(&b'{') {
                depth += 1;
                if depth > max_depth {
                    return Some((line, col, depth));
                }
                template_expr_depths.push(depth);
                in_template = false;
                prev_allows_regex = true;
                unary_run = 0;
                i += 2;
                col += 2;
                continue;
            }
            i += 1;
            col += 1;
            continue;
        }

        // Skip runs of ASCII horizontal whitespace / CR without clobbering token state.
        if matches!(b, b' ' | b'\t' | b'\r' | 0x0b | 0x0c) {
            i += 1;
            col += 1;
            while i < bytes.len() && matches!(bytes[i], b' ' | b'\t' | b'\r' | 0x0b | 0x0c) {
                i += 1;
                col += 1;
            }
            continue;
        }

        // Normal code state
        if b == b'/' {
            if bytes.get(i + 1) == Some(&b'/') {
                in_line_comment = true;
                i += 2;
                col += 2;
                continue;
            }
            if bytes.get(i + 1) == Some(&b'*') {
                in_block_comment = true;
                i += 2;
                col += 2;
                continue;
            }
            if prev_allows_regex {
                in_regex = true;
                in_regex_class = false;
                i += 1;
                col += 1;
                continue;
            }
            prev_allows_regex = true;
            i += 1;
            col += 1;
            continue;
        }

        // Identifier / keyword token scan
        if b.is_ascii_alphabetic() || b == b'_' || b == b'$' {
            let start = i;
            let start_col = col;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$')
            {
                i += 1;
                col += 1;
            }
            let word = &source[start..i];
            match word {
                "if" | "while" | "for" | "with" => {
                    if after_control_header {
                        control_chain += 1;
                    } else {
                        control_chain = 1;
                    }
                    if depth + control_chain > max_depth {
                        return Some((line, start_col, depth + control_chain));
                    }
                    after_control_header = false;
                    control_paren_target = Some(depth + 1);
                    prev_allows_regex = true;
                    unary_run = 0;
                }
                "else" | "do" => {
                    control_chain = if after_control_header || control_chain > 0 {
                        control_chain + 1
                    } else {
                        1
                    };
                    if depth + control_chain > max_depth {
                        return Some((line, start_col, depth + control_chain));
                    }
                    after_control_header = true;
                    prev_allows_regex = true;
                    unary_run = 0;
                }
                "typeof" | "void" | "delete" | "await" | "yield" | "new" => {
                    unary_run += 1;
                    if depth + unary_run > max_depth {
                        return Some((line, start_col, depth + unary_run));
                    }
                    prev_allows_regex = true;
                    after_control_header = false;
                }
                "return" | "throw" | "case" | "in" | "of" | "instanceof" => {
                    prev_allows_regex = true;
                    unary_run = 0;
                    after_control_header = false;
                    control_chain = 0;
                }
                "const" | "let" | "var" | "function" | "class" | "export" | "import" => {
                    prev_allows_regex = false;
                    unary_run = 0;
                    right_assoc_chain = 0;
                    ternary_chain = 0;
                    after_control_header = false;
                    control_chain = 0;
                }
                _ => {
                    prev_allows_regex = false;
                    unary_run = 0;
                    after_control_header = false;
                    control_chain = 0;
                }
            }
            continue;
        }

        // Numeric literal
        if b.is_ascii_digit() {
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
            {
                i += 1;
                col += 1;
            }
            prev_allows_regex = false;
            unary_run = 0;
            after_control_header = false;
            control_chain = 0;
            continue;
        }

        match b {
            b'\'' => {
                in_single = true;
                after_control_header = false;
            }
            b'"' => {
                in_double = true;
                after_control_header = false;
            }
            b'`' => {
                in_template = true;
                after_control_header = false;
            }
            b'(' | b'[' | b'{' => {
                depth += 1;
                if depth > max_depth {
                    return Some((line, col, depth));
                }
                if b == b'{' {
                    ternary_chain = 0;
                    right_assoc_chain = 0;
                    control_chain = 0;
                    after_control_header = false;
                    control_paren_target = None;
                }
                prev_allows_regex = true;
                unary_run = 0;
            }
            b')' | b']' => {
                if b == b')' && control_paren_target == Some(depth) {
                    control_paren_target = None;
                    after_control_header = true;
                    prev_allows_regex = true;
                } else {
                    prev_allows_regex = false;
                }
                depth = depth.saturating_sub(1);
                unary_run = 0;
            }
            b'}' => {
                if template_expr_depths.last().copied() == Some(depth) {
                    template_expr_depths.pop();
                    in_template = true;
                }
                depth = depth.saturating_sub(1);
                ternary_chain = 0;
                right_assoc_chain = 0;
                control_chain = 0;
                after_control_header = false;
                prev_allows_regex = false;
                unary_run = 0;
            }
            b';' => {
                ternary_chain = 0;
                right_assoc_chain = 0;
                if control_paren_target.is_none() {
                    control_chain = 0;
                    after_control_header = false;
                }
                prev_allows_regex = true;
                unary_run = 0;
            }
            b',' => {
                right_assoc_chain = 0;
                ternary_chain = 0;
                prev_allows_regex = true;
                unary_run = 0;
            }
            b'!' | b'~' | b'+' | b'-' => {
                let next = bytes.get(i + 1).copied();
                // Distinguish `!=`, `!==`, `+=`, `-=`, `++`, `--` from unary chains.
                if next == Some(b'=') {
                    prev_allows_regex = true;
                    unary_run = 0;
                    i += 2;
                    col += 2;
                    continue;
                }
                if (b == b'+' && next == Some(b'+')) || (b == b'-' && next == Some(b'-')) {
                    prev_allows_regex = false;
                    unary_run = 0;
                    i += 2;
                    col += 2;
                    continue;
                }
                unary_run += 1;
                if depth + unary_run > max_depth {
                    return Some((line, col, depth + unary_run));
                }
                prev_allows_regex = true;
            }
            b'?' => {
                let next = bytes.get(i + 1).copied();
                if next == Some(b'.') || next == Some(b'?') {
                    prev_allows_regex = true;
                    i += 2;
                    col += 2;
                    continue;
                }
                ternary_chain += 1;
                if depth + ternary_chain > max_depth {
                    return Some((line, col, depth + ternary_chain));
                }
                prev_allows_regex = true;
                unary_run = 0;
            }
            b'*' => {
                if bytes.get(i + 1) == Some(&b'*') {
                    right_assoc_chain += 1;
                    if depth + right_assoc_chain > max_depth {
                        return Some((line, col, depth + right_assoc_chain));
                    }
                    prev_allows_regex = true;
                    unary_run = 0;
                    i += 2;
                    col += 2;
                    continue;
                }
                prev_allows_regex = true;
                unary_run = 0;
            }
            b'=' => {
                let next = bytes.get(i + 1).copied();
                if next == Some(b'=') || next == Some(b'>') {
                    prev_allows_regex = true;
                    unary_run = 0;
                    i += 2;
                    col += 2;
                    continue;
                }
                right_assoc_chain += 1;
                if depth + right_assoc_chain > max_depth {
                    return Some((line, col, depth + right_assoc_chain));
                }
                prev_allows_regex = true;
                unary_run = 0;
            }
            b'<' | b'>' => {
                prev_allows_regex = true;
                unary_run = 0;
                if bytes.get(i + 1) == Some(&b'=') {
                    i += 2;
                    col += 2;
                    continue;
                }
            }
            b':' | b'&' | b'|' | b'^' | b'%' => {
                prev_allows_regex = true;
                unary_run = 0;
            }
            _ => {
                unary_run = 0;
            }
        }
        i += 1;
        col += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AdmitPolicy, CompileOptions, compile_source};

    #[test]
    fn structured_syntax_diagnostic_has_line_col_and_source_line() {
        let src = "const a = 1;\nconst b = ;\nconst c = 3;\n";
        let err = compile_source(
            src,
            &CompileOptions {
                filename: "broken.js".into(),
                ..CompileOptions::default()
            },
        )
        .unwrap_err();
        assert!(!err.diagnostics.is_empty(), "expected structured diagnostics");
        let d = &err.diagnostics[0];
        assert_eq!(d.file, "broken.js");
        assert_eq!(d.line, 2);
        assert!(d.col >= 10, "expected col near ';', got {}", d.col);
        assert_eq!(d.code, "E_SYNTAX");
        assert_eq!(d.source_line.as_deref(), Some("const b = ;"));
    }

    #[test]
    fn hostile_deep_parens_rejected_without_stack_overflow() {
        let deep = format!("{}1{}", "(".repeat(20_000), ")".repeat(20_000));
        let err = compile_source(
            &deep,
            &CompileOptions {
                filename: "hostile.js".into(),
                ..CompileOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(err.diagnostics.len(), 1);
        assert_eq!(err.diagnostics[0].code, "E_AST_DEPTH_EXCEEDED");
    }

    #[test]
    fn limits_enforce_source_size_and_function_count_and_non_bracket_depth() {
        // 1. Source size
        let opts = CompileOptions {
            filename: "big.js".into(),
            limits: CompileLimits {
                max_source_bytes: 16,
                ..CompileLimits::default()
            },
            ..CompileOptions::default()
        };
        let err = compile_source("const x = 12345678901234567890;", &opts).unwrap_err();
        assert_eq!(err.diagnostics[0].code, "E_SOURCE_TOO_LARGE");

        // 2. Function count
        let opts_fn = CompileOptions {
            filename: "many.js".into(),
            limits: CompileLimits {
                max_functions: 3,
                ..CompileLimits::default()
            },
            ..CompileOptions::default()
        };
        let err = compile_source(
            "function a(){} function b(){} function c(){} function d(){}",
            &opts_fn,
        )
        .unwrap_err();
        assert_eq!(err.diagnostics[0].code, "E_TOO_MANY_FUNCTIONS");

        // 3. Non-bracket AST depth (chained binary additions with no parens)
        let chain = vec!["1"; 40].join(" + ");
        let opts_depth = CompileOptions {
            filename: "chain.js".into(),
            limits: CompileLimits {
                max_ast_depth: 12,
                ..CompileLimits::default()
            },
            ..CompileOptions::default()
        };
        let err = compile_source(&chain, &opts_depth).unwrap_err();
        assert_eq!(err.diagnostics[0].code, "E_AST_DEPTH_EXCEEDED");

        // 4. AdmitPolicy preserves structured diagnostics too
        let opts_admit = CompileOptions {
            filename: "admit.js".into(),
            admit_policy: Some(AdmitPolicy::strict_app()),
            ..CompileOptions::default()
        };
        let err = compile_source("const x = Math.random();", &opts_admit).unwrap_err();
        assert!(!err.diagnostics.is_empty());
        assert_eq!(err.diagnostics[0].line, 1);

        // 5. Regex containing quotes cannot desync pre-parse depth scan; unary/ternary/assign towers fail before Oxc!
        let regex_bypass = format!("const r = /'/; {}1{}", "(".repeat(20_000), ")".repeat(20_000));
        let err = compile_source(&regex_bypass, &CompileOptions::default()).unwrap_err();
        assert_eq!(err.diagnostics[0].code, "E_AST_DEPTH_EXCEEDED");

        let unary_tower = format!("{}1;", "!".repeat(20_000));
        let err = compile_source(&unary_tower, &CompileOptions::default()).unwrap_err();
        assert_eq!(err.diagnostics[0].code, "E_AST_DEPTH_EXCEEDED");
    }
}
