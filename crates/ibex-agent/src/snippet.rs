//! Source-faithful Oxc snippet compiler, live write-through null-prototype session scope
//! transform, structural wrapper-escape guard, and complete [`CompileCache`] (`LLP 0016.000`).
//!
//! @ref LLP 0016.000#23-source-faithful-oxc-snippet-compiler--live-write-through-session-scope-cratesibex-agentsrcsnippetrs — Oxc snippet compiler & write-through scope
//! @ref LLP 0016.000#26-complete-compilecache-key--preparedturn — complete CompileCache key

use crate::preflight::{
    PreflightDiagnostic, PreflightEnv, PreflightReport, StaticCapabilityManifest,
    analyze_parsed_program, analyze_workspace_imports,
};
use crate::replay::sha256_hex;
use crate::tools::ToolMeta;
use crate::web_core::{LivePreludeModuleMeta, WebCoreProfile};
use crate::workspace::{AgentWorkspace, WorkspaceResolver};
use ibex_compile::{
    AdmitPolicy, CompileDiagnostic, CompileError, CompileLimits, CompileOptions,
    compile_module_with_exports, compile_with_resolver,
};
use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

/// Internal ABI version folded into `CompileCache` keys.
pub const AGENT_COMPILER_ABI_TAG: &str = "ibex-agent-snippet-v2";

/// Reserved hygienic prefix forbidden in user snippet identifiers.
pub const RESERVED_INTERNAL_PREFIX: &str = "__ibex$";

/// Outcome of compiling an agent snippet (either from cache or freshly compiled).
#[derive(Clone, Debug)]
pub struct CompiledSnippet {
    pub ibc_bytes: Vec<u8>,
    pub ibc_sha256: String,
    pub manifest: StaticCapabilityManifest,
    pub preflight_diagnostics: Vec<PreflightDiagnostic>,
    /// Newly declared top-level binding names (`const`/`let`/`var`/`function`/`class`) in stateful mode.
    pub declared_bindings: Vec<String>,
    /// Workspace modules transitively resolved during compilation.
    pub resolved_workspace_modules: Vec<String>,
}

/// Complete, sound cache key capturing every input that influences compiled bytecode or preflight.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CompileCacheKey {
    pub source: String,
    pub filename: String,
    pub is_typescript: bool,
    pub stateful: bool,
    pub persisted_bindings_digest: String,
    pub registry_digest: String,
    pub workspace_digest: String,
    pub prelude_digest: String,
    pub web_core_fingerprint: String,
    pub limits_digest: String,
    pub admit_policy_digest: String,
    pub strict_preflight: bool,
    pub freeze_global_this: bool,
    pub global_env_digest: String,
    pub abi_tag: &'static str,
}

const MAX_COMPILE_CACHE_BYTES: usize = 16 * 1024 * 1024;

/// Bounded FIFO compile cache shared across turns and `AgentPool` workers,
/// capped by both entry count and total `.ibc` byte size.
pub struct CompileCache {
    capacity: usize,
    max_bytes: usize,
    total_bytes: usize,
    entries: HashMap<CompileCacheKey, CompiledSnippet>,
    order: VecDeque<CompileCacheKey>,
    pub hits: u64,
    pub misses: u64,
}

impl CompileCache {
    pub fn new(capacity: usize) -> Self {
        Self {
            capacity,
            max_bytes: MAX_COMPILE_CACHE_BYTES,
            total_bytes: 0,
            entries: HashMap::new(),
            order: VecDeque::new(),
            hits: 0,
            misses: 0,
        }
    }

    pub fn get(&mut self, key: &CompileCacheKey) -> Option<CompiledSnippet> {
        if let Some(hit) = self.entries.get(key) {
            self.hits += 1;
            Some(hit.clone())
        } else {
            None
        }
    }

    pub fn insert(&mut self, key: CompileCacheKey, val: CompiledSnippet) {
        self.misses += 1;
        let val_bytes = val.ibc_bytes.len();
        if self.capacity == 0 || val_bytes > self.max_bytes {
            return;
        }
        if let Some(old) = self.entries.remove(&key) {
            self.total_bytes = self.total_bytes.saturating_sub(old.ibc_bytes.len());
            if let Some(pos) = self.order.iter().position(|k| k == &key) {
                self.order.remove(pos);
            }
        }
        while (self.entries.len() >= self.capacity
            || self.total_bytes.saturating_add(val_bytes) > self.max_bytes)
            && let Some(evict) = self.order.pop_front()
        {
            if let Some(removed) = self.entries.remove(&evict) {
                self.total_bytes = self.total_bytes.saturating_sub(removed.ibc_bytes.len());
            }
        }
        self.total_bytes = self.total_bytes.saturating_add(val_bytes);
        self.order.push_back(key.clone());
        self.entries.insert(key, val);
    }
}

pub fn digest_compile_limits(limits: &CompileLimits) -> String {
    format!(
        "{}:{}:{}",
        limits.max_source_bytes, limits.max_ast_depth, limits.max_functions
    )
}

pub fn digest_admit_policy(policy: &Option<AdmitPolicy>) -> String {
    match policy {
        None => "none".to_owned(),
        Some(p) => {
            let mut builtins: Vec<&str> = p
                .granted
                .allowed_node_builtins
                .iter()
                .map(String::as_str)
                .collect();
            builtins.sort_unstable();
            format!(
                "{:?}:{}:{}:{}:{}:{}:{}:{}:[{}]",
                p.origin,
                p.granted.random as u8,
                p.granted.clock as u8,
                p.granted.timers as u8,
                p.granted.network as u8,
                p.check_nondeterminism as u8,
                p.lazy_trap_node_modules_foreign_globals as u8,
                p.allow_static_dynamic_import as u8,
                builtins.join(",")
            )
        }
    }
}

pub fn digest_binding_names(names: &BTreeSet<String>) -> String {
    if names.is_empty() {
        return "empty".to_owned();
    }
    let joined: String = names.iter().map(|s| format!("{s}\0")).collect();
    sha256_hex(joined.as_bytes())
}

pub fn digest_tool_metas(metas: &[ToolMeta], visible_filter: Option<&BTreeSet<String>>) -> String {
    let mut buf = String::new();
    for m in metas {
        if let Some(allowed) = visible_filter
            && !allowed.contains(&m.name)
        {
            continue;
        }
        buf.push_str(&m.name);
        buf.push('|');
        buf.push_str(m.effect.as_str());
        buf.push('|');
        buf.push(if m.is_async { 'A' } else { 'S' });
        buf.push('|');
        buf.push_str(&m.input_schema.to_json_string());
        if let Some(ref os) = m.output_schema {
            buf.push('|');
            buf.push_str(&os.to_json_string());
        }
        buf.push('\n');
    }
    sha256_hex(buf.as_bytes())
}

/// Inputs required to compile a snippet.
pub struct SnippetCompileRequest<'a> {
    pub source: &'a str,
    pub filename: &'a str,
    pub is_typescript: bool,
    pub stateful_session: bool,
    pub persisted_bindings: &'a BTreeSet<String>,
    pub metas: &'a [ToolMeta],
    pub visible_filter: Option<&'a BTreeSet<String>>,
    pub workspace: &'a AgentWorkspace,
    pub web_core: &'a WebCoreProfile,
    pub global_env_names: &'a BTreeSet<String>,
    pub freeze_global_this: bool,
    pub live_preludes: &'a [LivePreludeModuleMeta],
    pub limits: &'a CompileLimits,
    pub admit_policy: Option<&'a AdmitPolicy>,
    pub strict_preflight: bool,
}

#[derive(Clone, Debug)]
struct TextEdit {
    start: usize,
    end: usize,
    replacement: String,
    /// Ordering tie-breaker when two insertions share the same byte offset (`start == end`).
    priority: i32,
}

fn apply_edits(src: &str, mut edits: Vec<TextEdit>) -> String {
    if edits.is_empty() {
        return src.to_owned();
    }
    edits.sort_by(|a, b| {
        a.start
            .cmp(&b.start)
            .then_with(|| a.end.cmp(&b.end))
            .then_with(|| a.priority.cmp(&b.priority))
    });
    let mut out = String::with_capacity(src.len() + 128);
    let mut cursor = 0usize;
    for e in edits {
        if e.start < cursor {
            continue;
        }
        out.push_str(&src[cursor..e.start]);
        out.push_str(&e.replacement);
        cursor = e.end.max(cursor);
    }
    out.push_str(&src[cursor..]);
    out
}

/// Compile an agent JS/TS snippet with:
/// - Input-size limit checked before first Oxc parse,
/// - Top-level `import` hoisting onto synthetic line 0 (`line_offset = 1`),
/// - Trailing expression, string-directive (`"done"`), and `{ a, b }` object-literal auto-return,
/// - Structural anti-wrapper-escape validation,
/// - Live write-through null-prototype cell persistence in stateful `AgentSession` mode,
/// - Single-parse static capability manifest + three-valued pre-flight validation.
pub fn compile_agent_snippet(req: &SnippetCompileRequest<'_>) -> Result<CompiledSnippet, CompileError> {
    // 1. Enforce source size & pre-parse delimiter depth limits BEFORE any Oxc parse (including probes).
    ibex_compile::limits::check_source_limits(req.source, req.filename, req.limits)?;

    let source_type = if req.is_typescript {
        SourceType::ts().with_module(true)
    } else {
        SourceType::mjs()
    };

    // 2. Extract top-level `ImportDeclaration`s so they hoist cleanly onto synthetic line 0
    //    while preserving 1:1 user line numbers via equivalent newlines in place.
    let (hoisted_imports_one_line, body_without_imports) =
        extract_top_level_imports(req.source, source_type);

    // 3. Disambiguate a trailing `{ a, b }` object literal if needed.
    let body_src = disambiguate_trailing_object_literal(&body_without_imports, source_type);

    // 4. Wrap onto line 0 (`line_offset = 1`) with hygienic parameters so user `const input = ...`
    //    never collides with the outer parameter and `__ibex$scope` is never a free global!
    let header_line0 = format!(
        "{hoisted_imports_one_line}export default (__ibex$scope, __ibex$in) => {{ const input = __ibex$in; const __ibex$chk = (c, n) => {{ if (c && c.c) throw new TypeError(\"Assignment to constant variable: \" + n); return c; }}; return (async () => {{"
    );
    let wrapped_initial = format!("{header_line0}\n{body_src}\n}})(); }};");

    // 5. Parse wrapped source once with Oxc + Semantic for structural anti-escape, preflight,
    //    manifest, trailing-expression auto-return, and write-through scope lowering.
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, &wrapped_initial, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        // Delegate to `ibex-compile` with `line_offset = 1` + `raw_source_for_diagnostics`
        // so syntax diagnostics get exact 1-based UTF-16 (line, col) and raw user source_line!
        let opts = make_compile_options(req, 1, wrapped_initial.len());
        return match compile_module_with_exports(&wrapped_initial, &opts) {
            Err(e) => Err(e),
            Ok(_) => Err(CompileError::new("unexpected snippet parse mismatch")),
        };
    }

    let program = &parsed.program;
    let built = SemanticBuilder::new()
        .with_build_nodes(true)
        .with_check_syntax_error(true)
        .build(program);
    if !built.diagnostics.is_empty() {
        let opts = make_compile_options(req, 1, wrapped_initial.len());
        return match compile_module_with_exports(&wrapped_initial, &opts) {
            Err(e) => Err(e),
            Ok(_) => Err(CompileError::new("unexpected snippet semantic mismatch")),
        };
    }

    // 6. Structural wrapper-escape check: verify `program.body` has ONLY hoisted imports + our
    //    single outer `export default (__ibex$scope, __ibex$in) => ... (async () => { ... })()`.
    let Some(async_body) = extract_verified_inner_async_body(program) else {
        return Err(make_single_diag_error(
            req.filename,
            1,
            1,
            "E_WRAPPER_ESCAPE",
            "snippet contains unbalanced or escaped top-level delimiter tokens",
            first_line(req.source),
        ));
    };

    // 7. Reject any user identifier using the reserved internal `__ibex$` prefix.
    if let Some((line, col, bad_name)) =
        find_reserved_user_identifier(&wrapped_initial, async_body.span, &built.semantic)
    {
        return Err(make_single_diag_error(
            req.filename,
            line,
            col,
            "E_RESERVED_IDENTIFIER",
            &format!("identifier '{bad_name}' uses reserved internal prefix '{RESERVED_INTERNAL_PREFIX}'"),
            extract_line(req.source, line),
        ));
    }

    // 8. Run single-parse capability manifest & three-valued pre-flight validation on the AST!
    let trailing_expr_stmt_span = async_body.statements.last().and_then(|s| match s {
        Statement::ExpressionStatement(es) => Some(es.span),
        _ => None,
    });
    let preflight_env = PreflightEnv {
        metas: req.metas,
        visible_filter: req.visible_filter,
        persisted_bindings: req.persisted_bindings,
        web_core: req.web_core,
        global_env_names: req.global_env_names,
        freeze_global_this: req.freeze_global_this,
        live_preludes: req.live_preludes,
        workspace: req.workspace,
        importer_id: None,
        trailing_expr_stmt_span,
    };
    let mut preflight: PreflightReport = analyze_parsed_program(
        &wrapped_initial,
        req.filename,
        1,
        program,
        &built.semantic,
        &preflight_env,
    );

    // 9. Compute non-overlapping AST byte-splice edits:
    //    (a) keep pure-sync snippets synchronous (`() => { ... }`) so `nested_rust_depth == 0`
    //        (exact fuel budget, clean stack traces, instant stepped `Pause`/`Resume`), and for
    //        top-level `await` snippets prepend `await 0;` on line 0 so even pre-await loops run
    //        at `nested_rust_depth == 0` inside a stepped microtask closure!
    //    (b) trailing expression / string directive auto-return,
    //    (c) live write-through null-prototype cell lowering in stateful `AgentSession` mode.
    let mut edits: Vec<TextEdit> = Vec::new();
    let mut declared_bindings: Vec<String> = Vec::new();

    if let Some(async_kw_pos) = wrapped_initial[..header_line0.len()].rfind("return (async () => {")
    {
        let kw_start = async_kw_pos + "return (".len();
        if has_top_level_await(&built.semantic, async_body.span) {
            let open_brace_end = async_kw_pos + "return (async () => {".len();
            edits.push(TextEdit {
                start: open_brace_end,
                end: open_brace_end,
                replacement: " await 0;".to_owned(),
                priority: -50,
            });
        } else {
            edits.push(TextEdit {
                start: kw_start,
                end: kw_start + "async ".len(),
                replacement: String::new(),
                priority: -50,
            });
        }
    }

    add_trailing_return_edits(&wrapped_initial, async_body, source_type, &mut edits);

    if req.stateful_session {
        add_write_through_scope_edits(
            &wrapped_initial,
            async_body,
            &built.semantic,
            req.persisted_bindings,
            &mut edits,
            &mut declared_bindings,
        );
    }

    let final_source = apply_edits(&wrapped_initial, edits);

    // 10. Emit `.ibc` bytecode via `compile_with_resolver` (when imports exist) or
    //     `compile_module_with_exports` (fast single-module path), preserving `line_offset = 1`.
    let opts = make_compile_options(req, 1, final_source.len());
    let mut resolved_workspace_modules = Vec::new();
    let ibc_bytes = if !hoisted_imports_one_line.is_empty() {
        let mut resolver = WorkspaceResolver::new(
            req.filename,
            final_source.clone(),
            req.is_typescript,
            req.workspace,
        );
        let bytes = compile_with_resolver(req.filename, &mut resolver, &opts)?;
        resolved_workspace_modules = resolver.resolved_modules;
        // Merge transitive workspace module manifests & diagnostics into `preflight`!
        analyze_workspace_imports(&mut preflight, &resolved_workspace_modules, &preflight_env);
        bytes
    } else {
        compile_module_with_exports(&final_source, &opts)?
    };

    // 11. Enforce blocking pre-flight errors (must-execute invalid tool calls, or all warnings in strict mode).
    let blocking = preflight.blocking_errors(req.strict_preflight);
    if !blocking.is_empty() {
        let diags: Vec<CompileDiagnostic> = blocking
            .iter()
            .map(|d| CompileDiagnostic {
                file: d.file.clone(),
                line: d.line,
                col: d.col,
                end_line: None,
                end_col: None,
                code: d.code.clone(),
                message: d.message.clone(),
                source_line: extract_line(req.source, d.line),
            })
            .collect();
        let summary = blocking
            .iter()
            .map(|d| format!("{}:{}:{}: {}", d.file, d.line, d.col, d.message))
            .collect::<Vec<_>>()
            .join("\n");
        return Err(CompileError::with_diagnostics(summary, diags));
    }

    let ibc_sha256 = sha256_hex(&ibc_bytes);
    Ok(CompiledSnippet {
        ibc_bytes,
        ibc_sha256,
        manifest: preflight.manifest,
        preflight_diagnostics: preflight.diagnostics,
        declared_bindings,
        resolved_workspace_modules,
    })
}

fn make_compile_options(
    req: &SnippetCompileRequest<'_>,
    line_offset: i32,
    wrapped_byte_len: usize,
) -> CompileOptions {
    let mut limits = req.limits.clone();
    // User source size was already enforced in Step 1; allow synthetic wrapper + write-through
    // lowering overhead so a valid snippet near `max_source_bytes` never spuriously fails!
    if limits.max_source_bytes > 0 {
        let overhead = wrapped_byte_len.saturating_sub(req.source.len());
        limits.max_source_bytes = limits.max_source_bytes.saturating_add(overhead);
    }
    CompileOptions {
        is_typescript: req.is_typescript,
        is_script: false,
        filename: req.filename.to_owned(),
        return_module_namespace: true,
        admit_policy: req.admit_policy.cloned(),
        limits,
        line_offset,
        raw_source_for_diagnostics: Some(req.source.to_owned()),
        ..CompileOptions::default()
    }
}

/// Extract top-level `ImportDeclaration`s using a quick Oxc module parse, collapsing them onto
/// one line for line 0 and replacing each removed span with the same count of `\n` characters.
fn extract_top_level_imports(source: &str, source_type: SourceType) -> (String, String) {
    // Fast skip if source doesn't even mention "import".
    if !source.contains("import") {
        return (String::new(), source.to_owned());
    }
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, source_type).parse();
    let mut import_spans: Vec<(usize, usize)> = Vec::new();
    for stmt in &parsed.program.body {
        if let Statement::ImportDeclaration(imp) = stmt {
            import_spans.push((imp.span.start as usize, imp.span.end as usize));
        }
    }
    if import_spans.is_empty() {
        return (String::new(), source.to_owned());
    }
    let mut hoisted = String::new();
    let mut edits = Vec::with_capacity(import_spans.len());
    for (s, e) in import_spans {
        let raw = &source[s..e];
        // Collapse internal line comments & all JS line terminators (`\n`, `\r`, U+2028, U+2029)
        // safely so synthetic line 0 remains strictly one line and never comments out the header!
        collapse_import_onto_single_line(raw, &mut hoisted);
        if !hoisted.trim_end().ends_with(';') {
            hoisted.push(';');
        }
        hoisted.push(' ');
        let nl_count = raw.bytes().filter(|&b| b == b'\n').count();
        edits.push(TextEdit {
            start: s,
            end: e,
            replacement: "\n".repeat(nl_count),
            priority: 0,
        });
    }
    (hoisted, apply_edits(source, edits))
}

fn collapse_import_onto_single_line(raw: &str, out: &mut String) {
    let mut chars = raw.chars().peekable();
    let mut quote: Option<char> = None;
    let mut escaped = false;
    while let Some(ch) = chars.next() {
        if let Some(q) = quote {
            if escaped {
                escaped = false;
                out.push(ch);
            } else if ch == '\\' {
                escaped = true;
                out.push(ch);
            } else if ch == q {
                quote = None;
                out.push(ch);
            } else {
                out.push(ch);
            }
            continue;
        }
        if ch == '\'' || ch == '"' {
            quote = Some(ch);
            out.push(ch);
            continue;
        }
        if ch == '/' {
            match chars.peek().copied() {
                Some('/') => {
                    chars.next();
                    // Strip single-line comment up to next line terminator.
                    for c in chars.by_ref() {
                        if matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}') {
                            out.push(' ');
                            break;
                        }
                    }
                    continue;
                }
                Some('*') => {
                    chars.next();
                    let mut prev = '\0';
                    for c in chars.by_ref() {
                        if prev == '*' && c == '/' {
                            out.push(' ');
                            break;
                        }
                        prev = c;
                    }
                    continue;
                }
                _ => {}
            }
        }
        if matches!(ch, '\n' | '\r' | '\u{2028}' | '\u{2029}') {
            out.push(' ');
        } else {
            out.push(ch);
        }
    }
}

/// Disambiguate a trailing `{ a, b }` object literal (including `{ a: 1, b: 2 }` or
/// `const a = 1;\n{ a, b: 2 }`) when raw wrapping would misparse it as a labeled block or syntax error.
fn disambiguate_trailing_object_literal(source: &str, source_type: SourceType) -> String {
    let trimmed_end = source.trim_end();
    if !trimmed_end.ends_with('}') {
        return source.to_owned();
    }
    // Find matching opening `{` for the final `}` (respecting strings/comments).
    let Some(open_idx) = find_matching_open_brace(trimmed_end) else {
        return source.to_owned();
    };
    let candidate = &trimmed_end[open_idx..];
    // Quick check: if the prefix before `{` ends with `)`, `=>`, `else`, `try`, `finally`,
    // `do`, `catch`, `class ...`, `function ...`, etc., this brace closes a real block, NOT a trailing object!
    let before = trimmed_end[..open_idx].trim_end();
    if !before.is_empty() {
        let last_ch = before.chars().last().unwrap();
        if !matches!(last_ch, ';' | '\n' | '}') && !ends_with_stmt_boundary(trimmed_end, open_idx) {
            return source.to_owned();
        }
    }
    // Test-parse `(<candidate>)` as an `ObjectExpression` via Oxc!
    let probe = format!("({candidate});");
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, &probe, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return source.to_owned();
    }
    let is_obj = matches!(
        parsed.program.body.first(),
        Some(Statement::ExpressionStatement(es))
            if matches!(es.expression.without_parentheses(), Expression::ObjectExpression(_))
    );
    if !is_obj {
        return source.to_owned();
    }
    // Only rewrite if wrapping without parens either fails to parse OR parses that brace slice
    // as a `BlockStatement` (never touch valid non-object code!).
    let test_wrap = format!("(async () => {{\n{source}\n}})();");
    let alloc2 = Allocator::default();
    let p2 = Parser::new(&alloc2, &test_wrap, source_type).parse();
    let needs_wrap = if !p2.diagnostics.is_empty() {
        true
    } else {
        // Check if last statement of inner async body is a BlockStatement starting at our brace.
        extract_async_iife_last_is_block(&p2.program)
    };
    if !needs_wrap {
        return source.to_owned();
    }
    let mut out = String::with_capacity(source.len() + 3);
    out.push_str(&source[..open_idx]);
    // Insert a statement-separating `;` before `(` when the preceding non-whitespace token did
    // not terminate a statement (e.g. `let n = 1\n{ a: 2 }` -> `let n = 1\n;({ a: 2 })`, NOT `1({a:2})`).
    if !before.is_empty() && !matches!(before.chars().last(), Some(';' | '{' | '}')) {
        out.push(';');
    }
    out.push('(');
    out.push_str(candidate);
    out.push(')');
    out.push_str(&source[trimmed_end.len()..]);
    out
}

fn ends_with_stmt_boundary(src: &str, open_idx: usize) -> bool {
    // True if there is a newline between the last non-whitespace char and `open_idx`,
    // and the preceding line does not end with a keyword expecting a block.
    let prefix = &src[..open_idx];
    if !prefix.contains('\n') {
        return false;
    }
    let last_nl = prefix.rfind('\n').unwrap();
    if !prefix[last_nl + 1..].trim().is_empty() {
        return false;
    }
    let prev = prefix[..last_nl].trim_end();
    !prev.ends_with("=>")
        && !prev.ends_with(')')
        && !prev.ends_with("else")
        && !prev.ends_with("try")
        && !prev.ends_with("finally")
        && !prev.ends_with("do")
}

fn find_matching_open_brace(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.last() != Some(&b'}') {
        return None;
    }
    let target_close = bytes.len() - 1;
    let mut brace_stack: Vec<usize> = Vec::new();
    let mut template_expr_depths: Vec<usize> = Vec::new();
    let mut i = 0usize;
    enum Mode {
        Code,
        SingleQuote,
        DoubleQuote,
        Template,
        LineComment,
        BlockComment,
    }
    let mut mode = Mode::Code;
    while i < bytes.len() {
        let b = bytes[i];
        match mode {
            Mode::Code => match b {
                b'\'' => mode = Mode::SingleQuote,
                b'"' => mode = Mode::DoubleQuote,
                b'`' => mode = Mode::Template,
                b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'/' => {
                    mode = Mode::LineComment;
                    i += 1;
                }
                b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'*' => {
                    mode = Mode::BlockComment;
                    i += 1;
                }
                b'{' => brace_stack.push(i),
                b'}' => {
                    if let Some(&tpl_depth) = template_expr_depths.last()
                        && brace_stack.len() == tpl_depth
                    {
                        template_expr_depths.pop();
                        mode = Mode::Template;
                    } else {
                        let open_idx = brace_stack.pop()?;
                        if i == target_close {
                            return Some(open_idx);
                        }
                    }
                }
                _ => {}
            },
            Mode::SingleQuote => {
                if b == b'\\' {
                    i += 1;
                } else if b == b'\'' {
                    mode = Mode::Code;
                }
            }
            Mode::DoubleQuote => {
                if b == b'\\' {
                    i += 1;
                } else if b == b'"' {
                    mode = Mode::Code;
                }
            }
            Mode::Template => {
                if b == b'\\' {
                    i += 1;
                } else if b == b'`' {
                    mode = Mode::Code;
                } else if b == b'$' && i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                    template_expr_depths.push(brace_stack.len());
                    mode = Mode::Code;
                    i += 1;
                }
            }
            Mode::LineComment => {
                if b == b'\n' {
                    mode = Mode::Code;
                }
            }
            Mode::BlockComment => {
                if b == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                    mode = Mode::Code;
                    i += 1;
                }
            }
        }
        i += 1;
    }
    None
}

fn extract_async_iife_last_is_block(prog: &Program<'_>) -> bool {
    let Some(Statement::ExpressionStatement(es)) = prog.body.first() else {
        return false;
    };
    let Expression::CallExpression(call) = es.expression.without_parentheses() else {
        return false;
    };
    let Expression::ArrowFunctionExpression(arrow) = call.callee.without_parentheses() else {
        return false;
    };
    let oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) = &arrow.body else {
        return false;
    };
    matches!(body.statements.last(), Some(Statement::BlockStatement(_)))
}

/// Structurally verify that `program` contains ONLY hoisted `ImportDeclaration`s plus our
/// exact single `export default (__ibex$scope, __ibex$in) => { ... return (async () => { ... })(); };`.
fn extract_verified_inner_async_body<'a>(program: &'a Program<'a>) -> Option<&'a FunctionBody<'a>> {
    let mut export_default = None;
    for stmt in &program.body {
        match stmt {
            Statement::ImportDeclaration(_) => {}
            Statement::ExportDefaultDeclaration(ed) if export_default.is_none() => {
                export_default = Some(ed);
            }
            _ => return None,
        }
    }
    let ed = export_default?;
    let ExportDefaultDeclarationKind::ArrowFunctionExpression(outer) = &ed.declaration else {
        return None;
    };
    let oxc_ast::ast::ArrowFunctionBody::FunctionBody(outer_body) = &outer.body else {
        return None;
    };
    // Outer arrow must have exactly our 3 synthetic statements (`const input`, `const __ibex$chk`,
    // `return (async () => { ... })()`).
    if outer_body.statements.len() != 3 {
        return None;
    }
    let Statement::ReturnStatement(ret) = outer_body.statements.last()? else {
        return None;
    };
    let Expression::CallExpression(iife) = ret.argument.as_ref()?.without_parentheses() else {
        return None;
    };
    if !iife.arguments.is_empty() {
        return None;
    }
    let Expression::ArrowFunctionExpression(inner) = iife.callee.without_parentheses() else {
        return None;
    };
    if !inner.r#async || !inner.params.items.is_empty() {
        return None;
    }
    match &inner.body {
        oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) => Some(body),
        _ => None,
    }
}

/// Returns `true` iff `async_body` directly contains an `await` / `for await` outside any nested
/// function or arrow body.
fn has_top_level_await(semantic: &Semantic<'_>, inner_body_span: oxc_span::Span) -> bool {
    let nodes = semantic.nodes();
    for node in nodes.iter() {
        let is_await = matches!(node.kind(), AstKind::AwaitExpression(_))
            || matches!(node.kind(), AstKind::ForOfStatement(f) if f.r#await);
        if !is_await {
            continue;
        }
        let span = node.kind().span();
        if !inner_body_span.contains_inclusive(span) {
            continue;
        }
        let mut cur = node.id();
        let mut inside_nested_fn = false;
        loop {
            let pid = nodes.parent_id(cur);
            if pid == cur {
                break;
            }
            cur = pid;
            let k = nodes.kind(cur);
            if k.span() == inner_body_span {
                break;
            }
            if matches!(
                k,
                AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)
            ) && inner_body_span.contains_inclusive(k.span())
            {
                inside_nested_fn = true;
                break;
            }
        }
        if !inside_nested_fn {
            return true;
        }
    }
    false
}

fn find_reserved_user_identifier(
    wrapped: &str,
    inner_span: oxc_span::Span,
    semantic: &Semantic<'_>,
) -> Option<(u32, u32, String)> {
    for node in semantic.nodes().iter() {
        let (span, name) = match node.kind() {
            AstKind::BindingIdentifier(b) => (b.span, b.name.as_str()),
            AstKind::IdentifierReference(r) => (r.span, r.name.as_str()),
            _ => continue,
        };
        if inner_span.contains_inclusive(span) && name.starts_with(RESERVED_INTERNAL_PREFIX) {
            let (line, col) = offset_to_user_line_col(wrapped, span.start, 1);
            return Some((line, col, name.to_owned()));
        }
    }
    None
}

fn add_trailing_return_edits(
    wrapped: &str,
    async_body: &FunctionBody<'_>,
    _source_type: SourceType,
    edits: &mut Vec<TextEdit>,
) {
    if let Some(last_stmt) = async_body.statements.last() {
        if let Statement::ExpressionStatement(es) = last_stmt {
            let expr_span = es.expression.span();
            edits.push(TextEdit {
                start: expr_span.start as usize,
                end: expr_span.start as usize,
                replacement: "return (".to_owned(),
                priority: -10,
            });
            edits.push(TextEdit {
                start: expr_span.end as usize,
                end: expr_span.end as usize,
                replacement: ")".to_owned(),
                priority: 10,
            });
        }
    } else if let Some(last_dir) = async_body.directives.last() {
        // Handle single string-literal snippet like `"done"` parsed as a JS directive!
        let lit_span = last_dir.expression.span;
        let _ = wrapped;
        edits.push(TextEdit {
            start: lit_span.start as usize,
            end: lit_span.start as usize,
            replacement: "return (".to_owned(),
            priority: -10,
        });
        edits.push(TextEdit {
            start: lit_span.end as usize,
            end: lit_span.end as usize,
            replacement: ")".to_owned(),
            priority: 10,
        });
    }
}

pub(crate) const NON_PERSISTED_SANDBOX_GLOBALS: &[&str] =
    &["tools", "artifacts", "prelude", "input", "globalThis"];

/// Live write-through null-prototype cell transform (`LLP 0016.000 §2.3`):
/// - Top-level declarations allocate fresh heap cells `{ v, c }` on `__ibex$scope` eagerly
///   at declaration time (preserving partial progress on throws/OOF without `try/finally`!).
/// - References to local top-level bindings (including inside closures defined in this turn)
///   read/write `__ibex$c_<name>.v` directly so closures and later turns always share the exact cell!
/// - Unbound references to previously persisted session bindings read `__ibex$scope.<name>.v`
///   and write through `(__ibex$chk(__ibex$scope.<name>, "<name>")).v` (enforcing `const`!).
fn add_write_through_scope_edits<'a>(
    wrapped: &str,
    async_body: &'a FunctionBody<'a>,
    semantic: &Semantic<'a>,
    persisted_bindings: &BTreeSet<String>,
    edits: &mut Vec<TextEdit>,
    declared_bindings: &mut Vec<String>,
) {
    struct LocalCellInfo {
        name: String,
        cell_var: String,
        is_const: bool,
        /// For multi-declarator / destructuring declarations where `__ibex$c_<name>` is allocated
        /// after the statement, same-statement references (`const a = 1, b = a + 1`) resolve to
        /// `tmp_var` (`__ibex$t_<name>`).
        decl_span: Option<oxc_span::Span>,
        tmp_var: Option<String>,
    }
    let mut local_cells: HashMap<SymbolId, LocalCellInfo> = HashMap::new();
    let mut local_names: HashSet<String> = HashSet::new();
    let mut hoisted_funcs: Vec<String> = Vec::new();
    let body_open_pos = async_body.span.start as usize + 1; // right after `{` on line 0

    for stmt in &async_body.statements {
        match stmt {
            Statement::VariableDeclaration(vd) if !vd.declare => {
                let is_const = vd.kind.is_const();
                let mut decl_bindings: Vec<(SymbolId, String, oxc_span::Span)> = Vec::new();
                for decl in &vd.declarations {
                    collect_binding_idents(&decl.id, &mut decl_bindings);
                }
                if decl_bindings.is_empty() {
                    continue;
                }
                // Simple single-identifier declaration `const x = init;` / `let x;`
                if vd.declarations.len() == 1
                    && let BindingPattern::BindingIdentifier(bi) = &vd.declarations[0].id
                    && let Some(sym_id) = bi.symbol_id.get()
                {
                    let name = bi.name.to_string();
                    if NON_PERSISTED_SANDBOX_GLOBALS.contains(&name.as_str()) {
                        // Keep local shadowing of sandbox globals strictly turn-local so Turn N+1
                        // still resolves the frozen `globalThis.tools` / `artifacts` / `prelude`.
                        local_names.insert(name);
                        continue;
                    }
                    let cell_var = format!("__ibex$c_{name}");
                    let already_declared_here = local_names.contains(&name);
                    let init_str = vd.declarations[0].init.is_some();
                    if init_str {
                        let init_start = vd.declarations[0].init.as_ref().unwrap().span().start as usize;
                        let init_end = vd.declarations[0].init.as_ref().unwrap().span().end as usize;
                        // Preserve any newlines inside `vd.span.start..init_start` so line numbers never drift!
                        let lead_nls = "\n".repeat(
                            wrapped[vd.span.start as usize..init_start]
                                .bytes()
                                .filter(|&b| b == b'\n')
                                .count(),
                        );
                        let tail_nls = "\n".repeat(
                            wrapped[init_end..vd.span.end as usize]
                                .bytes()
                                .filter(|&b| b == b'\n')
                                .count(),
                        );
                        if already_declared_here {
                            // Duplicate `var x = ...; var x = ...;` reuses the existing cell!
                            edits.push(TextEdit {
                                start: vd.span.start as usize,
                                end: init_start,
                                replacement: format!("{cell_var}.v = ({lead_nls}"),
                                priority: -5,
                            });
                            edits.push(TextEdit {
                                start: init_end,
                                end: vd.span.end as usize,
                                replacement: format!(");{tail_nls}"),
                                priority: 5,
                            });
                        } else {
                            edits.push(TextEdit {
                                start: vd.span.start as usize,
                                end: init_start,
                                replacement: format!(
                                    "const {cell_var} = (__ibex$chk(__ibex$scope.{name}, \"{name}\"), __ibex$scope.{name} = {{ v: ({lead_nls}"
                                ),
                                priority: -5,
                            });
                            edits.push(TextEdit {
                                start: init_end,
                                end: vd.span.end as usize,
                                replacement: format!("), c: {is_const} }});{tail_nls}"),
                                priority: 5,
                            });
                        }
                    } else {
                        let all_nls = "\n".repeat(
                            wrapped[vd.span.start as usize..vd.span.end as usize]
                                .bytes()
                                .filter(|&b| b == b'\n')
                                .count(),
                        );
                        if already_declared_here {
                            // Duplicate `var x;` with no initializer is a no-op!
                            edits.push(TextEdit {
                                start: vd.span.start as usize,
                                end: vd.span.end as usize,
                                replacement: format!(";{all_nls}"),
                                priority: 0,
                            });
                        } else {
                            edits.push(TextEdit {
                                start: vd.span.start as usize,
                                end: vd.span.end as usize,
                                replacement: format!(
                                    "const {cell_var} = (__ibex$chk(__ibex$scope.{name}, \"{name}\"), __ibex$scope.{name} = {{ v: undefined, c: {is_const} }});{all_nls}"
                                ),
                                priority: 0,
                            });
                        }
                    }
                    if !already_declared_here {
                        declared_bindings.push(name.clone());
                        local_names.insert(name.clone());
                        local_cells.insert(
                            sym_id,
                            LocalCellInfo {
                                name,
                                cell_var,
                                is_const,
                                decl_span: None,
                                tmp_var: None,
                            },
                        );
                    }
                } else {
                    // Destructuring or multi-declarator (`const { a, b } = expr; let x = 1, y = 2;`):
                    // Rename each persisted bound identifier to `__ibex$t_<name>` (handling shorthand
                    // `{ a }` and `{ a = 10 }` -> `{ a: __ibex$t_a }` / `{ a: __ibex$t_a = 10 }`)
                    // and append eager cell bindings immediately after the statement!
                    let mut post_cells = String::new();
                    let need_semi = !wrapped[..vd.span.end as usize].trim_end().ends_with(';');
                    for (sym_id, name, span) in decl_bindings {
                        if NON_PERSISTED_SANDBOX_GLOBALS.contains(&name.as_str()) {
                            local_names.insert(name);
                            continue;
                        }
                        if post_cells.is_empty() && need_semi {
                            post_cells.push(';');
                        }
                        let tmp = format!("__ibex$t_{name}");
                        let cell_var = format!("__ibex$c_{name}");
                        let is_shorthand = is_shorthand_binding_prop(semantic, span);
                        edits.push(TextEdit {
                            start: span.start as usize,
                            end: span.end as usize,
                            replacement: if is_shorthand {
                                format!("{name}: {tmp}")
                            } else {
                                tmp.clone()
                            },
                            priority: 0,
                        });
                        if local_names.contains(&name) {
                            post_cells.push_str(&format!(" {cell_var}.v = {tmp};"));
                        } else {
                            post_cells.push_str(&format!(
                                " const {cell_var} = (__ibex$chk(__ibex$scope.{name}, \"{name}\"), __ibex$scope.{name} = {{ v: {tmp}, c: {is_const} }});"
                            ));
                            declared_bindings.push(name.clone());
                            local_names.insert(name.clone());
                            local_cells.insert(
                                sym_id,
                                LocalCellInfo {
                                    name,
                                    cell_var,
                                    is_const,
                                    decl_span: Some(vd.span),
                                    tmp_var: Some(tmp),
                                },
                            );
                        }
                    }
                    if !post_cells.is_empty() {
                        edits.push(TextEdit {
                            start: vd.span.end as usize,
                            end: vd.span.end as usize,
                            replacement: post_cells,
                            priority: 8,
                        });
                    }
                }
            }
            Statement::FunctionDeclaration(f) if !f.declare && f.body.is_some() => {
                if let Some(id) = &f.id {
                    let name = id.name.to_string();
                    if NON_PERSISTED_SANDBOX_GLOBALS.contains(&name.as_str()) {
                        local_names.insert(name);
                        continue;
                    }
                    let cell_var = format!("__ibex$c_{name}");
                    if !local_names.contains(&name) {
                        hoisted_funcs.push(format!(
                            "const {cell_var} = (__ibex$chk(__ibex$scope.{name}, \"{name}\"), __ibex$scope.{name} = {{ v: {name}, c: false }}); "
                        ));
                        declared_bindings.push(name.clone());
                        local_names.insert(name.clone());
                        if let Some(sym_id) = id.symbol_id.get() {
                            local_cells.insert(
                                sym_id,
                                LocalCellInfo {
                                    name,
                                    cell_var,
                                    is_const: false,
                                    decl_span: None,
                                    tmp_var: None,
                                },
                            );
                        }
                    }
                }
            }
            Statement::ClassDeclaration(c) if !c.declare => {
                if let Some(id) = &c.id {
                    let name = id.name.to_string();
                    if NON_PERSISTED_SANDBOX_GLOBALS.contains(&name.as_str()) {
                        local_names.insert(name);
                        continue;
                    }
                    let cell_var = format!("__ibex$c_{name}");
                    if !local_names.contains(&name) {
                        edits.push(TextEdit {
                            start: c.span.end as usize,
                            end: c.span.end as usize,
                            replacement: format!(
                                "; const {cell_var} = (__ibex$chk(__ibex$scope.{name}, \"{name}\"), __ibex$scope.{name} = {{ v: {name}, c: false }});"
                            ),
                            priority: 8,
                        });
                        declared_bindings.push(name.clone());
                        local_names.insert(name.clone());
                        if let Some(sym_id) = id.symbol_id.get() {
                            local_cells.insert(
                                sym_id,
                                LocalCellInfo {
                                    name: name.clone(),
                                    cell_var,
                                    is_const: false,
                                    decl_span: Some(c.span),
                                    tmp_var: Some(name),
                                },
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }

    if !hoisted_funcs.is_empty() {
        edits.push(TextEdit {
            start: body_open_pos,
            end: body_open_pos,
            replacement: hoisted_funcs.join(""),
            priority: -20,
        });
    }

    // Rewrite every IdentifierReference inside `async_body`:
    // (a) references to local top-level cells -> `__ibex$c_<name>.v` (with const check on write),
    // (b) unbound references to previously persisted session bindings -> `__ibex$scope.<name>.v`
    //     or `(__ibex$chk(__ibex$scope.<name>, "<name>")).v` on write!
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();
    for node in nodes.iter() {
        let AstKind::IdentifierReference(id) = node.kind() else {
            continue;
        };
        if !async_body.span.contains_inclusive(id.span) {
            continue;
        }
        let Some(ref_id) = id.reference_id.get() else {
            continue;
        };
        let reference = scoping.get_reference(ref_id);
        let is_write = reference.is_write();
        let parent_kind = nodes.parent_kind(node.id());
        let is_shorthand_obj_prop = matches!(
            parent_kind,
            AstKind::ObjectProperty(p) if p.shorthand && p.value.span() == id.span
        ) || matches!(
            parent_kind,
            AstKind::AssignmentTargetPropertyIdentifier(p) if p.binding.span == id.span
        );
        // Preserve bare-call receiver semantics (`f()`, `f?.()`, ``f`...` ``): never pass the
        // private mutable `{ v, c }` cell as `this` (which would break strict `this === undefined`
        // AND allow guest code to mutate `this.c = false`!).
        let is_bare_call_callee = !is_write && {
            let mut cur_id = node.id();
            loop {
                let pid = nodes.parent_id(cur_id);
                if pid == cur_id {
                    break false;
                }
                match nodes.kind(pid) {
                    AstKind::ParenthesizedExpression(_)
                    | AstKind::TSNonNullExpression(_)
                    | AstKind::TSAsExpression(_)
                    | AstKind::TSTypeAssertion(_)
                    | AstKind::TSSatisfiesExpression(_)
                    | AstKind::TSInstantiationExpression(_) => {
                        cur_id = pid;
                    }
                    AstKind::CallExpression(c) => {
                        break c.callee.span().contains_inclusive(nodes.kind(cur_id).span());
                    }
                    AstKind::TaggedTemplateExpression(t) => {
                        break t.tag.span().contains_inclusive(nodes.kind(cur_id).span());
                    }
                    _ => break false,
                }
            }
        };

        if let Some(sym_id) = reference.symbol_id() {
            if let Some(cell) = local_cells.get(&sym_id) {
                let expr = if let (Some(ds), Some(tmp)) = (cell.decl_span, cell.tmp_var.as_ref())
                    && ds.contains_inclusive(id.span)
                {
                    tmp.clone()
                } else if is_write && cell.is_const {
                    format!("(__ibex$chk({}, \"{}\")).v", cell.cell_var, cell.name)
                } else if is_bare_call_callee {
                    format!("(0, {}.v)", cell.cell_var)
                } else {
                    format!("{}.v", cell.cell_var)
                };
                let replacement = if is_shorthand_obj_prop {
                    format!("{}: {expr}", cell.name)
                } else {
                    expr
                };
                edits.push(TextEdit {
                    start: id.span.start as usize,
                    end: id.span.end as usize,
                    replacement,
                    priority: 0,
                });
            }
        } else {
            let name = id.name.as_str();
            if persisted_bindings.contains(name)
                && !local_names.contains(name)
                && !NON_PERSISTED_SANDBOX_GLOBALS.contains(&name)
            {
                let expr = if is_write {
                    format!("(__ibex$chk(__ibex$scope.{name}, \"{name}\")).v")
                } else if is_bare_call_callee {
                    format!("(0, __ibex$scope.{name}.v)")
                } else {
                    format!("__ibex$scope.{name}.v")
                };
                let replacement = if is_shorthand_obj_prop {
                    format!("{name}: {expr}")
                } else {
                    expr
                };
                edits.push(TextEdit {
                    start: id.span.start as usize,
                    end: id.span.end as usize,
                    replacement,
                    priority: 0,
                });
            }
        }
    }
}

fn collect_binding_idents(
    pat: &BindingPattern<'_>,
    out: &mut Vec<(SymbolId, String, oxc_span::Span)>,
) {
    match pat {
        BindingPattern::BindingIdentifier(bi) => {
            if let Some(sym) = bi.symbol_id.get() {
                out.push((sym, bi.name.to_string(), bi.span));
            }
        }
        BindingPattern::ObjectPattern(o) => {
            for prop in &o.properties {
                collect_binding_idents(&prop.value, out);
            }
            if let Some(rest) = &o.rest {
                collect_binding_idents(&rest.argument, out);
            }
        }
        BindingPattern::ArrayPattern(a) => {
            for elem in a.elements.iter().flatten() {
                collect_binding_idents(elem, out);
            }
            if let Some(rest) = &a.rest {
                collect_binding_idents(&rest.argument, out);
            }
        }
        BindingPattern::AssignmentPattern(a) => collect_binding_idents(&a.left, out),
    }
}

fn is_shorthand_binding_prop(semantic: &Semantic<'_>, span: oxc_span::Span) -> bool {
    for node in semantic.nodes().iter() {
        if let AstKind::BindingProperty(bp) = node.kind()
            && bp.shorthand
        {
            if bp.value.span() == span {
                return true;
            }
            if let BindingPattern::AssignmentPattern(ap) = &bp.value
                && ap.left.span() == span
            {
                return true;
            }
        }
    }
    false
}

fn offset_to_user_line_col(source: &str, offset: u32, line_offset: i32) -> (u32, u32) {
    let clamped = (offset as usize).min(source.len());
    let prefix = &source[..clamped];
    let raw_line = prefix.bytes().filter(|&b| b == b'\n').count() as u32 + 1;
    let line_start = prefix.rfind('\n').map(|i| i + 1).unwrap_or(0);
    let col = source[line_start..clamped].encode_utf16().count() as u32 + 1;
    let line = (raw_line as i64 - line_offset as i64).max(1) as u32;
    (line, col)
}

fn extract_line(source: &str, line_1based: u32) -> Option<String> {
    if line_1based == 0 {
        return None;
    }
    source
        .split('\n')
        .nth((line_1based - 1) as usize)
        .map(|l| l.trim_end_matches('\r').to_owned())
}

fn first_line(source: &str) -> Option<String> {
    extract_line(source, 1)
}

fn make_single_diag_error(
    filename: &str,
    line: u32,
    col: u32,
    code: &str,
    message: &str,
    source_line: Option<String>,
) -> CompileError {
    CompileError::with_diagnostics(
        format!("{filename}:{line}:{col}: {message}"),
        vec![CompileDiagnostic {
            file: filename.to_owned(),
            line,
            col,
            end_line: None,
            end_col: None,
            code: code.to_owned(),
            message: message.to_owned(),
            source_line,
        }],
    )
}
