//! Oxc-based JS/TS REPL source transformer and multiline completeness detector.
//!
//! Responsibilities:
//! - Determine whether a multi-line REPL buffer is syntactically incomplete (`is_incomplete`)
//! - Rewrite top-level declarations (`const`/`let`/`var`/`function`/`class`/`enum`) so bindings
//!   persist across REPL evaluations on `globalThis` without shadowing later lines
//! - Transform static `import` declarations and dynamic `import(...)` expressions into calls to
//!   the REPL's live-binding cached module loader (`__ibex_repl_import` / `__ibex_repl_bind_import`)
//! - Capture ECMA-262 script completion values (including `{ a: 1 }` object-literal disambiguation)
//! - Detect top-level `await` / `for await` and wrap in `(async function() { ... }).call(globalThis)`
//!   when needed while preserving synchronous execution (and `Promise` display) otherwise

use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};

/// Language / parser syntax mode for the REPL.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub enum SyntaxMode {
    #[default]
    TypeScript,
    JavaScript,
    Tsx,
}

impl SyntaxMode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::TypeScript => "ts",
            Self::JavaScript => "js",
            Self::Tsx => "tsx",
        }
    }

    pub fn filename(self) -> &'static str {
        match self {
            Self::TypeScript => "<repl>.ts",
            Self::JavaScript => "<repl>.js",
            Self::Tsx => "<repl>.tsx",
        }
    }

    pub fn is_typescript(self) -> bool {
        matches!(self, Self::TypeScript | Self::Tsx)
    }

    pub fn oxc_source_type(self) -> SourceType {
        match self {
            Self::TypeScript => SourceType::ts().with_module(true),
            Self::JavaScript => SourceType::mjs(),
            Self::Tsx => SourceType::tsx().with_module(true),
        }
    }
}

/// Output of transforming one REPL input snippet.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TransformedInput {
    /// Blank or comment-only input; nothing to execute.
    Empty,
    /// Ready-to-compile wrapped JS/TS source that writes its result (or outer Promise if
    /// `is_async`) to `globalThis.__ibex_repl_ret`.
    Program {
        source: String,
        is_async: bool,
        /// Names newly declared at top level (for completion / diagnostics).
        declared_names: Vec<String>,
    },
}

/// Returns `true` if `source` looks syntactically incomplete and the REPL should continue reading
/// on the next line (`... `).
pub fn is_incomplete(source: &str, mode: SyntaxMode) -> bool {
    let trimmed = source.trim();
    if trimmed.is_empty() {
        return false;
    }

    // Quick lexical check for unclosed quotes, template literals, block comments, brackets, or
    // explicit line-continuation backslash.
    if has_unclosed_delimiters(source) {
        return true;
    }

    let source_type = mode.oxc_source_type();
    // If it parses cleanly as-is (or as a parenthesized object literal), it is complete!
    let alloc = Allocator::default();
    let parsed = Parser::new(&alloc, source, source_type).parse();
    if parsed.diagnostics.is_empty() {
        return false;
    }
    if looks_like_object_literal(trimmed) {
        let wrapped = format!("({trimmed})");
        let alloc2 = Allocator::default();
        if Parser::new(&alloc2, &wrapped, source_type)
            .parse()
            .diagnostics
            .is_empty()
        {
            return false;
        }
    }

    // Inspect Oxc parser diagnostics: if a diagnostic points at EOF or explicitly mentions
    // unexpected EOF / unterminated construct, treat the input as incomplete.
    let len = source.len();
    let trimmed_end = source.trim_end().len();
    for diag in &parsed.diagnostics {
        let msg = diag.message.as_ref();
        let at_eof = diag.labels.iter().any(|label| {
            let offset = label.offset() as usize;
            let end = offset + label.len() as usize;
            offset >= trimmed_end || end >= len
        });
        if msg.contains("Unexpected end of file") || msg.contains("Unterminated") || at_eof {
            return true;
        }
    }
    false
}

/// Lightweight JS/TS lexer check for unclosed brackets/braces/parens, strings, template literals,
/// block comments, or trailing `\` line continuation.
fn has_unclosed_delimiters(source: &str) -> bool {
    let bytes = source.as_bytes();
    let mut i = 0usize;
    let mut depth_paren = 0i32;
    let mut depth_bracket = 0i32;
    let mut depth_brace = 0i32;
    // Stack of template-expression brace depths so `${ { a: 1 } }` tracks template resume cleanly.
    let mut template_brace_stack: Vec<i32> = Vec::new();
    let mut in_template = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_template {
            match b {
                b'\\' => {
                    i += 2;
                    continue;
                }
                b'`' => {
                    in_template = false;
                    i += 1;
                    continue;
                }
                b'$' if i + 1 < bytes.len() && bytes[i + 1] == b'{' => {
                    in_template = false;
                    template_brace_stack.push(depth_brace);
                    depth_brace += 1;
                    i += 2;
                    continue;
                }
                _ => {
                    i += 1;
                    continue;
                }
            }
        }

        match b {
            b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'/' => {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'*' => {
                i += 2;
                let mut closed = false;
                while i + 1 < bytes.len() {
                    if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                        i += 2;
                        closed = true;
                        break;
                    }
                    i += 1;
                }
                if !closed {
                    return true;
                }
            }
            b'\'' | b'"' => {
                let quote = b;
                i += 1;
                let mut closed = false;
                while i < bytes.len() {
                    let c = bytes[i];
                    if c == b'\\' {
                        i += 2;
                        continue;
                    }
                    if c == b'\n' {
                        // Unterminated single/double quoted string on a line is a real syntax
                        // error, not valid multi-line continuation (unless escaped with `\`).
                        return false;
                    }
                    if c == quote {
                        i += 1;
                        closed = true;
                        break;
                    }
                    i += 1;
                }
                if !closed {
                    // Wait only if the line ends with a backslash continuation.
                    return source.ends_with('\\');
                }
            }
            b'`' => {
                in_template = true;
                i += 1;
            }
            b'(' => {
                depth_paren += 1;
                i += 1;
            }
            b')' => {
                depth_paren -= 1;
                i += 1;
            }
            b'[' => {
                depth_bracket += 1;
                i += 1;
            }
            b']' => {
                depth_bracket -= 1;
                i += 1;
            }
            b'{' => {
                depth_brace += 1;
                i += 1;
            }
            b'}' => {
                depth_brace -= 1;
                if template_brace_stack.last().copied() == Some(depth_brace) {
                    template_brace_stack.pop();
                    in_template = true;
                }
                i += 1;
            }
            _ => {
                i += 1;
            }
        }
    }

    in_template || depth_paren > 0 || depth_bracket > 0 || depth_brace > 0
}

fn looks_like_object_literal(trimmed: &str) -> bool {
    let s = trimmed.strip_suffix(';').unwrap_or(trimmed).trim();
    s.starts_with('{') && s.ends_with('}')
}

/// Transform a complete REPL snippet into executable wrapped JS/TS source.
pub fn transform_repl_input(
    raw_source: &str,
    mode: SyntaxMode,
) -> Result<TransformedInput, String> {
    let trimmed = raw_source.trim();
    if trimmed.is_empty() {
        return Ok(TransformedInput::Empty);
    }

    let source_type = mode.oxc_source_type();

    // Handle `{ a: 1 }` / `{ a: 1, b: 2 }` object-literal disambiguation (matching Node/Deno/Bun).
    let effective_source: String = if looks_like_object_literal(trimmed) {
        let bare = trimmed.strip_suffix(';').unwrap_or(trimmed).trim();
        let candidate = format!("({bare})");
        let a_raw = Allocator::default();
        let p_raw = Parser::new(&a_raw, raw_source, source_type).parse();
        let a_wrap = Allocator::default();
        let p_wrap = Parser::new(&a_wrap, &candidate, source_type).parse();
        let wrap_is_obj = p_wrap.diagnostics.is_empty()
            && p_wrap.program.body.len() == 1
            && matches!(
                &p_wrap.program.body[0],
                Statement::ExpressionStatement(e)
                    if matches!(e.expression.without_parentheses(), Expression::ObjectExpression(_))
            );
        let raw_is_labeled_block = p_raw.diagnostics.is_empty()
            && p_raw.program.body.len() == 1
            && matches!(
                &p_raw.program.body[0],
                Statement::BlockStatement(b)
                    if !b.body.is_empty()
                        && b.body.iter().all(|s| matches!(s, Statement::LabeledStatement(_)))
            );
        if wrap_is_obj && (!p_raw.diagnostics.is_empty() || raw_is_labeled_block) {
            candidate
        } else {
            raw_source.to_string()
        }
    } else {
        raw_source.to_string()
    };

    let alloc = Allocator::default();
    let parsed = Parser::new(&alloc, &effective_source, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        let msg = parsed
            .diagnostics
            .iter()
            .map(|d| d.clone().render_with_source_code(effective_source.as_str()))
            .collect::<Vec<_>>()
            .join("\n");
        return Err(msg);
    }

    let program = &parsed.program;
    if program.body.is_empty() {
        return Ok(TransformedInput::Empty);
    }

    // Collect every dynamic `import(...)` token offset across the entire program so we can rewrite
    // each `import` keyword to `__ibex_repl_import`.
    let mut dynamic_import_starts: Vec<usize> = Vec::new();
    let mut has_tla = false;
    for stmt in &program.body {
        scan_stmt_for_tla_and_imports(stmt, true, &mut has_tla, &mut dynamic_import_starts);
    }
    dynamic_import_starts.sort_unstable();
    dynamic_import_starts.dedup();

    let mut out = String::with_capacity(effective_source.len() + 256);
    let mut hoisted_fn_defs: Vec<String> = Vec::new();
    let mut declared_names: Vec<String> = Vec::new();
    let mut import_counter = 0usize;
    let mut has_runtime_import = false;

    // Pre-scan hoisted top-level FunctionDeclarations so we sync them to `globalThis` right away.
    for stmt in &program.body {
        match stmt {
            Statement::FunctionDeclaration(f) if !f.declare => {
                if let Some(id) = &f.id {
                    let name = id.name.as_str().to_string();
                    hoisted_fn_defs.push(name.clone());
                    declared_names.push(name);
                }
            }
            Statement::ExportDeclaration(e) => {
                if let Declaration::FunctionDeclaration(f) = &e.declaration
                    && !f.declare
                    && let Some(id) = &f.id
                {
                    let name = id.name.as_str().to_string();
                    hoisted_fn_defs.push(name.clone());
                    declared_names.push(name);
                }
            }
            Statement::ExportDefaultDeclaration(e) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &e.declaration
                    && !f.declare
                    && let Some(id) = &f.id
                {
                    let name = id.name.as_str().to_string();
                    hoisted_fn_defs.push(name.clone());
                    declared_names.push(name);
                }
            }
            _ => {}
        }
    }

    let mut body = String::with_capacity(effective_source.len() + 128);
    body.push_str("let __ibex_res;\n");
    for name in &hoisted_fn_defs {
        body.push_str(&format!(
            "__ibex_repl_def({}, {name});\n",
            js_string_literal(name)
        ));
    }

    for stmt in &program.body {
        emit_top_level_stmt(
            stmt,
            &effective_source,
            &dynamic_import_starts,
            &mut body,
            &mut declared_names,
            &mut import_counter,
            &mut has_runtime_import,
        );
    }

    let is_async = has_tla || has_runtime_import;
    if is_async {
        out.push_str("globalThis.__ibex_repl_ret = (async function() {\n");
    } else {
        out.push_str("globalThis.__ibex_repl_ret = (function() {\n");
    }
    out.push_str(&body);
    out.push_str("return __ibex_res;\n}).call(globalThis);\n");

    Ok(TransformedInput::Program {
        source: out,
        is_async,
        declared_names,
    })
}

/// Slice `source[start..end]` while rewriting any `ImportExpression` `import` keywords inside
/// that byte range to `__ibex_repl_import`.
fn slice_rewriting_dynamic_imports(
    source: &str,
    start: usize,
    end: usize,
    dynamic_import_starts: &[usize],
) -> String {
    let mut out = String::with_capacity(end.saturating_sub(start));
    let mut cursor = start;
    for &imp_start in dynamic_import_starts {
        if imp_start < start {
            continue;
        }
        if imp_start >= end {
            break;
        }
        out.push_str(&source[cursor..imp_start]);
        out.push_str("__ibex_repl_import");
        cursor = (imp_start + "import".len()).min(end);
    }
    if cursor < end {
        out.push_str(&source[cursor..end]);
    }
    out
}

fn emit_top_level_stmt(
    stmt: &Statement<'_>,
    source: &str,
    dyn_imports: &[usize],
    body: &mut String,
    declared_names: &mut Vec<String>,
    import_counter: &mut usize,
    has_runtime_import: &mut bool,
) {
    match stmt {
        Statement::ImportDeclaration(decl) => {
            if decl.import_kind.is_type() {
                return;
            }
            let spec = d_source_str(&decl.source);
            let mut runtime_specs = Vec::new();
            let has_nonempty_specifier_list =
                decl.specifiers.as_ref().is_some_and(|specs| !specs.is_empty());
            if let Some(specs) = &decl.specifiers {
                for s in specs {
                    match s {
                        ImportDeclarationSpecifier::ImportSpecifier(sp) => {
                            if sp.import_kind.is_type() {
                                continue;
                            }
                            let imported = module_export_name(&sp.imported);
                            let local = sp.local.name.as_str().to_string();
                            runtime_specs.push(ImportBinding::Named { local, imported });
                        }
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(sp) => {
                            let local = sp.local.name.as_str().to_string();
                            runtime_specs.push(ImportBinding::Default { local });
                        }
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(sp) => {
                            let local = sp.local.name.as_str().to_string();
                            runtime_specs.push(ImportBinding::Namespace { local });
                        }
                    }
                }
            }
            // If `import { type Foo } from "./types.ts"` had ONLY type specifiers, erase it.
            // Keep `import {} from "./mod.mjs"` so its side effects still execute.
            if has_nonempty_specifier_list && runtime_specs.is_empty() {
                return;
            }
            *has_runtime_import = true;
            let idx = *import_counter;
            *import_counter += 1;
            let spec_lit = js_string_literal(&spec);
            if runtime_specs.is_empty() {
                body.push_str(&format!("await __ibex_repl_import({spec_lit});\n"));
            } else {
                body.push_str(&format!(
                    "{{\nconst __ibex_m{idx} = await __ibex_repl_import({spec_lit});\n"
                ));
                for binding in runtime_specs {
                    match binding {
                        ImportBinding::Namespace { local } => {
                            declared_names.push(local.clone());
                            body.push_str(&format!(
                                "__ibex_repl_def({}, __ibex_m{idx});\n",
                                js_string_literal(&local)
                            ));
                        }
                        ImportBinding::Default { local } => {
                            declared_names.push(local.clone());
                            body.push_str(&format!(
                                "__ibex_repl_bind_import({}, __ibex_m{idx}, \"default\");\n",
                                js_string_literal(&local)
                            ));
                        }
                        ImportBinding::Named { local, imported } => {
                            declared_names.push(local.clone());
                            body.push_str(&format!(
                                "__ibex_repl_bind_import({}, __ibex_m{idx}, {});\n",
                                js_string_literal(&local),
                                js_string_literal(&imported)
                            ));
                        }
                    }
                }
                body.push_str("}\n");
            }
        }
        Statement::VariableDeclaration(decl) => {
            emit_var_decl(decl, source, dyn_imports, body, declared_names);
        }
        Statement::FunctionDeclaration(f) => {
            if f.declare {
                return;
            }
            let span = f.span();
            body.push_str(&slice_rewriting_dynamic_imports(
                source,
                span.start as usize,
                span.end as usize,
                dyn_imports,
            ));
            body.push('\n');
        }
        Statement::ClassDeclaration(c) => {
            if c.declare {
                return;
            }
            let span = c.span();
            let raw = slice_rewriting_dynamic_imports(
                source,
                span.start as usize,
                span.end as usize,
                dyn_imports,
            );
            if let Some(id) = &c.id {
                let name = id.name.as_str().to_string();
                declared_names.push(name.clone());
                body.push_str(&format!(
                    "{{ {raw}; __ibex_repl_def({}, {name}); }}\n",
                    js_string_literal(&name)
                ));
            } else {
                body.push_str(&raw);
                body.push('\n');
            }
        }
        Statement::TSEnumDeclaration(e) => {
            if e.declare {
                return;
            }
            let span = e.span();
            let raw = slice_rewriting_dynamic_imports(
                source,
                span.start as usize,
                span.end as usize,
                dyn_imports,
            );
            let name = e.id.name.as_str().to_string();
            declared_names.push(name.clone());
            body.push_str(&format!(
                "{{ {raw}; __ibex_repl_def({}, {name}); }}\n",
                js_string_literal(&name)
            ));
        }
        Statement::TSTypeAliasDeclaration(_)
        | Statement::TSInterfaceDeclaration(_)
        | Statement::TSImportEqualsDeclaration(_) => {
            // Keep TS declarations intact so `ibex-compile` strips or lowers them cleanly.
            let span = stmt.span();
            body.push_str(&slice_rewriting_dynamic_imports(
                source,
                span.start as usize,
                span.end as usize,
                dyn_imports,
            ));
            body.push('\n');
        }
        Statement::ExportDeclaration(exp) => {
            if exp.export_kind().is_type() {
                return;
            }
            match &exp.declaration {
                Declaration::VariableDeclaration(v) => {
                    emit_var_decl(v, source, dyn_imports, body, declared_names);
                }
                Declaration::FunctionDeclaration(f) if !f.declare => {
                    let span = f.span();
                    body.push_str(&slice_rewriting_dynamic_imports(
                        source,
                        span.start as usize,
                        span.end as usize,
                        dyn_imports,
                    ));
                    body.push('\n');
                }
                Declaration::ClassDeclaration(c) if !c.declare => {
                    let span = c.span();
                    let raw = slice_rewriting_dynamic_imports(
                        source,
                        span.start as usize,
                        span.end as usize,
                        dyn_imports,
                    );
                    if let Some(id) = &c.id {
                        let name = id.name.as_str().to_string();
                        declared_names.push(name.clone());
                        body.push_str(&format!(
                            "{{ {raw}; __ibex_repl_def({}, {name}); }}\n",
                            js_string_literal(&name)
                        ));
                    } else {
                        body.push_str(&raw);
                        body.push('\n');
                    }
                }
                Declaration::TSEnumDeclaration(e) if !e.declare => {
                    let span = e.span();
                    let raw = slice_rewriting_dynamic_imports(
                        source,
                        span.start as usize,
                        span.end as usize,
                        dyn_imports,
                    );
                    let name = e.id.name.as_str().to_string();
                    declared_names.push(name.clone());
                    body.push_str(&format!(
                        "{{ {raw}; __ibex_repl_def({}, {name}); }}\n",
                        js_string_literal(&name)
                    ));
                }
                _ => {}
            }
        }
        Statement::ExportNamedDeclaration(_) => {}
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) if !f.declare => {
                let span = f.span();
                let raw = slice_rewriting_dynamic_imports(
                    source,
                    span.start as usize,
                    span.end as usize,
                    dyn_imports,
                );
                if f.id.is_some() {
                    body.push_str(&raw);
                    body.push('\n');
                } else {
                    body.push_str(&format!("__ibex_res = ({raw});\n"));
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) if !c.declare => {
                let span = c.span();
                let raw = slice_rewriting_dynamic_imports(
                    source,
                    span.start as usize,
                    span.end as usize,
                    dyn_imports,
                );
                if let Some(id) = &c.id {
                    let name = id.name.as_str().to_string();
                    declared_names.push(name.clone());
                    body.push_str(&format!(
                        "{{ {raw}; __ibex_repl_def({}, {name}); __ibex_res = {name}; }}\n",
                        js_string_literal(&name)
                    ));
                } else {
                    body.push_str(&format!("__ibex_res = ({raw});\n"));
                }
            }
            ExportDefaultDeclarationKind::TSInterfaceDeclaration(_) => {}
            other => {
                let span = other.span();
                let raw = slice_rewriting_dynamic_imports(
                    source,
                    span.start as usize,
                    span.end as usize,
                    dyn_imports,
                );
                body.push_str(&format!("__ibex_res = ({raw});\n"));
            }
        },
        Statement::ExportAllDeclaration(_) => {}
        Statement::ExpressionStatement(expr_stmt) => {
            let span = expr_stmt.expression.span();
            let expr_src = slice_rewriting_dynamic_imports(
                source,
                span.start as usize,
                span.end as usize,
                dyn_imports,
            );
            body.push_str(&format!("__ibex_res = ({expr_src});\n"));
        }
        Statement::IfStatement(if_stmt) => {
            emit_completion_if(if_stmt, source, dyn_imports, body);
        }
        Statement::BlockStatement(block) => {
            body.push_str("{\n");
            for inner in &block.body {
                emit_completion_stmt(inner, source, dyn_imports, body);
            }
            body.push_str("}\n");
        }
        Statement::TryStatement(try_stmt) => {
            body.push_str("try {\n");
            for inner in &try_stmt.block.body {
                emit_completion_stmt(inner, source, dyn_imports, body);
            }
            body.push('}');
            if let Some(handler) = &try_stmt.handler {
                if let Some(param) = &handler.param {
                    let p_span = param.span();
                    let p_src = slice_rewriting_dynamic_imports(
                        source,
                        p_span.start as usize,
                        p_span.end as usize,
                        dyn_imports,
                    );
                    body.push_str(&format!(" catch ({p_src}) {{\n"));
                } else {
                    body.push_str(" catch {\n");
                }
                for inner in &handler.body.body {
                    emit_completion_stmt(inner, source, dyn_imports, body);
                }
                body.push('}');
            }
            if let Some(finalizer) = &try_stmt.finalizer {
                let f_span = finalizer.span();
                let f_src = slice_rewriting_dynamic_imports(
                    source,
                    f_span.start as usize,
                    f_span.end as usize,
                    dyn_imports,
                );
                body.push_str(" finally ");
                body.push_str(&f_src);
            }
            body.push('\n');
        }
        _ => {
            let span = stmt.span();
            body.push_str(&slice_rewriting_dynamic_imports(
                source,
                span.start as usize,
                span.end as usize,
                dyn_imports,
            ));
            body.push('\n');
        }
    }
}

fn emit_completion_if(
    if_stmt: &IfStatement<'_>,
    source: &str,
    dyn_imports: &[usize],
    body: &mut String,
) {
    let test_span = if_stmt.test.span();
    let test_src = slice_rewriting_dynamic_imports(
        source,
        test_span.start as usize,
        test_span.end as usize,
        dyn_imports,
    );
    body.push_str(&format!("if ({test_src}) {{\n"));
    emit_completion_stmt(&if_stmt.consequent, source, dyn_imports, body);
    body.push('}');
    if let Some(alt) = &if_stmt.alternate {
        body.push_str(" else {\n");
        emit_completion_stmt(alt, source, dyn_imports, body);
        body.push('}');
    }
    body.push('\n');
}

fn emit_completion_stmt(
    stmt: &Statement<'_>,
    source: &str,
    dyn_imports: &[usize],
    body: &mut String,
) {
    match stmt {
        Statement::ExpressionStatement(e) => {
            let span = e.expression.span();
            let expr_src = slice_rewriting_dynamic_imports(
                source,
                span.start as usize,
                span.end as usize,
                dyn_imports,
            );
            body.push_str(&format!("__ibex_res = ({expr_src});\n"));
        }
        Statement::BlockStatement(block) => {
            body.push_str("{\n");
            for inner in &block.body {
                emit_completion_stmt(inner, source, dyn_imports, body);
            }
            body.push_str("}\n");
        }
        Statement::IfStatement(if_stmt) => emit_completion_if(if_stmt, source, dyn_imports, body),
        _ => {
            let span = stmt.span();
            body.push_str(&slice_rewriting_dynamic_imports(
                source,
                span.start as usize,
                span.end as usize,
                dyn_imports,
            ));
            body.push('\n');
        }
    }
}

fn emit_var_decl(
    decl: &VariableDeclaration<'_>,
    source: &str,
    dyn_imports: &[usize],
    body: &mut String,
    declared_names: &mut Vec<String>,
) {
    if decl.declare {
        return;
    }
    let kw = decl.kind.as_str();
    // Emit each declarator inside its own `{ <kw> <decl>; __ibex_repl_def(...); }` block so
    // subsequent declarators & functions close over `globalThis.<name>` rather than a frozen
    // wrapper-frame local!
    for declarator in &decl.declarations {
        let mut names = Vec::new();
        collect_binding_names(&declarator.id, &mut names);
        let d_span = declarator.span();
        let d_src = slice_rewriting_dynamic_imports(
            source,
            d_span.start as usize,
            d_span.end as usize,
            dyn_imports,
        );
        body.push_str(&format!("{{ {kw} {d_src}; "));
        for name in &names {
            declared_names.push(name.clone());
            body.push_str(&format!(
                "__ibex_repl_def({}, {name}); ",
                js_string_literal(name)
            ));
        }
        body.push_str("}\n");
    }
}

enum ImportBinding {
    Namespace { local: String },
    Default { local: String },
    Named { local: String, imported: String },
}

fn d_source_str(lit: &StringLiteral<'_>) -> String {
    lit.value.display().to_string()
}

fn module_export_name(name: &ModuleExportName<'_>) -> String {
    match name {
        ModuleExportName::IdentifierName(id) => id.name.as_str().to_string(),
        ModuleExportName::IdentifierReference(id) => id.name.as_str().to_string(),
        ModuleExportName::StringLiteral(s) => s.value.display().to_string(),
    }
}

fn collect_binding_names(pat: &BindingPattern<'_>, out: &mut Vec<String>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => out.push(id.name.as_str().to_string()),
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_names(&prop.value, out);
            }
            if let Some(rest) = &obj.rest {
                collect_binding_names(&rest.argument, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for elem in arr.elements.iter().flatten() {
                collect_binding_names(elem, out);
            }
            if let Some(rest) = &arr.rest {
                collect_binding_names(&rest.argument, out);
            }
        }
        BindingPattern::AssignmentPattern(assign) => {
            collect_binding_names(&assign.left, out);
        }
    }
}

pub fn js_string_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{2028}' => out.push_str("\\u2028"),
            '\u{2029}' => out.push_str("\\u2029"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

// ---- Recursive AST scanner for top-level `await` and any-depth `import(...)` ----

fn scan_stmt_for_tla_and_imports(
    stmt: &Statement<'_>,
    at_top: bool,
    has_tla: &mut bool,
    dyn_imports: &mut Vec<usize>,
) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_stmt_for_tla_and_imports(s, at_top, has_tla, dyn_imports);
            }
        }
        Statement::ExpressionStatement(e) => {
            scan_expr(&e.expression, at_top, has_tla, dyn_imports);
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    scan_expr(init, at_top, has_tla, dyn_imports);
                }
                scan_binding_pattern(&d.id, at_top, has_tla, dyn_imports);
            }
        }
        Statement::FunctionDeclaration(f) => {
            scan_function(f, dyn_imports);
        }
        Statement::ClassDeclaration(c) => {
            scan_class(c, at_top, has_tla, dyn_imports);
        }
        Statement::IfStatement(i) => {
            scan_expr(&i.test, at_top, has_tla, dyn_imports);
            scan_stmt_for_tla_and_imports(&i.consequent, at_top, has_tla, dyn_imports);
            if let Some(alt) = &i.alternate {
                scan_stmt_for_tla_and_imports(alt, at_top, has_tla, dyn_imports);
            }
        }
        Statement::WhileStatement(w) => {
            scan_expr(&w.test, at_top, has_tla, dyn_imports);
            scan_stmt_for_tla_and_imports(&w.body, at_top, has_tla, dyn_imports);
        }
        Statement::DoWhileStatement(w) => {
            scan_stmt_for_tla_and_imports(&w.body, at_top, has_tla, dyn_imports);
            scan_expr(&w.test, at_top, has_tla, dyn_imports);
        }
        Statement::ForStatement(f) => {
            if let Some(init) = &f.init {
                match init {
                    ForStatementInit::VariableDeclaration(v) => {
                        for d in &v.declarations {
                            if let Some(e) = &d.init {
                                scan_expr(e, at_top, has_tla, dyn_imports);
                            }
                        }
                    }
                    other => {
                        if let Some(e) = other.as_expression() {
                            scan_expr(e, at_top, has_tla, dyn_imports);
                        }
                    }
                }
            }
            if let Some(test) = &f.test {
                scan_expr(test, at_top, has_tla, dyn_imports);
            }
            if let Some(update) = &f.update {
                scan_expr(update, at_top, has_tla, dyn_imports);
            }
            scan_stmt_for_tla_and_imports(&f.body, at_top, has_tla, dyn_imports);
        }
        Statement::ForInStatement(f) => {
            scan_expr(&f.right, at_top, has_tla, dyn_imports);
            scan_stmt_for_tla_and_imports(&f.body, at_top, has_tla, dyn_imports);
        }
        Statement::ForOfStatement(f) => {
            if at_top && f.r#await {
                *has_tla = true;
            }
            scan_expr(&f.right, at_top, has_tla, dyn_imports);
            scan_stmt_for_tla_and_imports(&f.body, at_top, has_tla, dyn_imports);
        }
        Statement::SwitchStatement(sw) => {
            scan_expr(&sw.discriminant, at_top, has_tla, dyn_imports);
            for case in &sw.cases {
                if let Some(test) = &case.test {
                    scan_expr(test, at_top, has_tla, dyn_imports);
                }
                for s in &case.consequent {
                    scan_stmt_for_tla_and_imports(s, at_top, has_tla, dyn_imports);
                }
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                scan_stmt_for_tla_and_imports(s, at_top, has_tla, dyn_imports);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    scan_stmt_for_tla_and_imports(s, at_top, has_tla, dyn_imports);
                }
            }
            if let Some(f) = &t.finalizer {
                for s in &f.body {
                    scan_stmt_for_tla_and_imports(s, at_top, has_tla, dyn_imports);
                }
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                scan_expr(arg, at_top, has_tla, dyn_imports);
            }
        }
        Statement::ThrowStatement(t) => {
            scan_expr(&t.argument, at_top, has_tla, dyn_imports);
        }
        Statement::LabeledStatement(l) => {
            scan_stmt_for_tla_and_imports(&l.body, at_top, has_tla, dyn_imports);
        }
        Statement::WithStatement(w) => {
            scan_expr(&w.object, at_top, has_tla, dyn_imports);
            scan_stmt_for_tla_and_imports(&w.body, at_top, has_tla, dyn_imports);
        }
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        scan_expr(init, at_top, has_tla, dyn_imports);
                    }
                }
            }
            Declaration::FunctionDeclaration(f) => scan_function(f, dyn_imports),
            Declaration::ClassDeclaration(c) => scan_class(c, at_top, has_tla, dyn_imports),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => scan_function(f, dyn_imports),
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                scan_class(c, at_top, has_tla, dyn_imports);
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    scan_expr(expr, at_top, has_tla, dyn_imports);
                }
            }
        },
        _ => {}
    }
}

fn scan_function(f: &Function<'_>, dyn_imports: &mut Vec<usize>) {
    let mut ignored = false;
    for p in &f.params.items {
        scan_binding_pattern(&p.pattern, false, &mut ignored, dyn_imports);
    }
    if let Some(body) = &f.body {
        for s in &body.statements {
            scan_stmt_for_tla_and_imports(s, false, &mut ignored, dyn_imports);
        }
    }
}

fn scan_class(c: &Class<'_>, at_top: bool, has_tla: &mut bool, dyn_imports: &mut Vec<usize>) {
    if let Some(heritage) = &c.heritage {
        scan_expr(&heritage.expression, at_top, has_tla, dyn_imports);
    }
    let mut ignored = false;
    for elem in &c.body.body {
        match elem {
            ClassElement::PropertyDefinition(p) => {
                if p.computed
                    && let Some(k) = p.key.as_expression()
                {
                    scan_expr(k, at_top, has_tla, dyn_imports);
                }
                if let Some(v) = &p.value {
                    scan_expr(v, false, &mut ignored, dyn_imports);
                }
            }
            ClassElement::MethodDefinition(m) => {
                if m.computed
                    && let Some(k) = m.key.as_expression()
                {
                    scan_expr(k, at_top, has_tla, dyn_imports);
                }
                scan_function(&m.value, dyn_imports);
            }
            ClassElement::StaticBlock(sb) => {
                for s in &sb.body {
                    scan_stmt_for_tla_and_imports(s, false, &mut ignored, dyn_imports);
                }
            }
            _ => {}
        }
    }
}

fn scan_binding_pattern(
    pat: &BindingPattern<'_>,
    at_top: bool,
    has_tla: &mut bool,
    dyn_imports: &mut Vec<usize>,
) {
    match pat {
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                if prop.computed
                    && let Some(k) = prop.key.as_expression()
                {
                    scan_expr(k, at_top, has_tla, dyn_imports);
                }
                scan_binding_pattern(&prop.value, at_top, has_tla, dyn_imports);
            }
            if let Some(rest) = &obj.rest {
                scan_binding_pattern(&rest.argument, at_top, has_tla, dyn_imports);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for elem in arr.elements.iter().flatten() {
                scan_binding_pattern(elem, at_top, has_tla, dyn_imports);
            }
            if let Some(rest) = &arr.rest {
                scan_binding_pattern(&rest.argument, at_top, has_tla, dyn_imports);
            }
        }
        BindingPattern::AssignmentPattern(assign) => {
            scan_binding_pattern(&assign.left, at_top, has_tla, dyn_imports);
            scan_expr(&assign.right, at_top, has_tla, dyn_imports);
        }
        BindingPattern::BindingIdentifier(_) => {}
    }
}

fn scan_expr(expr: &Expression<'_>, at_top: bool, has_tla: &mut bool, dyn_imports: &mut Vec<usize>) {
    match expr {
        Expression::AwaitExpression(a) => {
            if at_top {
                *has_tla = true;
            }
            scan_expr(&a.argument, at_top, has_tla, dyn_imports);
        }
        Expression::ImportExpression(ie) => {
            dyn_imports.push(ie.span.start as usize);
            scan_expr(&ie.source, at_top, has_tla, dyn_imports);
            if let Some(opt) = &ie.options {
                scan_expr(opt, at_top, has_tla, dyn_imports);
            }
        }
        Expression::ArrowFunctionExpression(af) => {
            let mut ignored = false;
            for p in &af.params.items {
                scan_binding_pattern(&p.pattern, false, &mut ignored, dyn_imports);
            }
            match &af.body {
                ArrowFunctionBody::FunctionBody(body) => {
                    for s in &body.statements {
                        scan_stmt_for_tla_and_imports(s, false, &mut ignored, dyn_imports);
                    }
                }
                other => {
                    scan_expr(other.to_expression(), false, &mut ignored, dyn_imports);
                }
            }
        }
        Expression::FunctionExpression(f) => scan_function(f, dyn_imports),
        Expression::ClassExpression(c) => scan_class(c, at_top, has_tla, dyn_imports),
        Expression::ParenthesizedExpression(p) => {
            scan_expr(&p.expression, at_top, has_tla, dyn_imports);
        }
        Expression::UnaryExpression(u) => scan_expr(&u.argument, at_top, has_tla, dyn_imports),
        Expression::BinaryExpression(b) => {
            scan_expr(&b.left, at_top, has_tla, dyn_imports);
            scan_expr(&b.right, at_top, has_tla, dyn_imports);
        }
        Expression::LogicalExpression(l) => {
            scan_expr(&l.left, at_top, has_tla, dyn_imports);
            scan_expr(&l.right, at_top, has_tla, dyn_imports);
        }
        Expression::ConditionalExpression(c) => {
            scan_expr(&c.test, at_top, has_tla, dyn_imports);
            scan_expr(&c.consequent, at_top, has_tla, dyn_imports);
            scan_expr(&c.alternate, at_top, has_tla, dyn_imports);
        }
        Expression::AssignmentExpression(a) => {
            scan_expr(&a.right, at_top, has_tla, dyn_imports);
        }
        Expression::SequenceExpression(s) => {
            for e in &s.expressions {
                scan_expr(e, at_top, has_tla, dyn_imports);
            }
        }
        Expression::CallExpression(c) => {
            scan_expr(&c.callee, at_top, has_tla, dyn_imports);
            for arg in &c.arguments {
                scan_argument(arg, at_top, has_tla, dyn_imports);
            }
        }
        Expression::NewExpression(n) => {
            scan_expr(&n.callee, at_top, has_tla, dyn_imports);
            for arg in &n.arguments {
                scan_argument(arg, at_top, has_tla, dyn_imports);
            }
        }
        Expression::ComputedMemberExpression(m) => {
            scan_expr(&m.object, at_top, has_tla, dyn_imports);
            scan_expr(&m.expression, at_top, has_tla, dyn_imports);
        }
        Expression::StaticMemberExpression(m) => {
            scan_expr(&m.object, at_top, has_tla, dyn_imports);
        }
        Expression::PrivateFieldExpression(m) => {
            scan_expr(&m.object, at_top, has_tla, dyn_imports);
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(ce) => {
                scan_expr(&ce.callee, at_top, has_tla, dyn_imports);
                for arg in &ce.arguments {
                    scan_argument(arg, at_top, has_tla, dyn_imports);
                }
            }
            ChainElement::TSNonNullExpression(ne) => {
                scan_expr(&ne.expression, at_top, has_tla, dyn_imports);
            }
            ChainElement::ComputedMemberExpression(m) => {
                scan_expr(&m.object, at_top, has_tla, dyn_imports);
                scan_expr(&m.expression, at_top, has_tla, dyn_imports);
            }
            ChainElement::StaticMemberExpression(m) => {
                scan_expr(&m.object, at_top, has_tla, dyn_imports);
            }
            ChainElement::PrivateFieldExpression(m) => {
                scan_expr(&m.object, at_top, has_tla, dyn_imports);
            }
        },
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                match el {
                    ArrayExpressionElement::SpreadElement(sp) => {
                        scan_expr(&sp.argument, at_top, has_tla, dyn_imports);
                    }
                    ArrayExpressionElement::Elision(_) => {}
                    other => {
                        if let Some(e) = other.as_expression() {
                            scan_expr(e, at_top, has_tla, dyn_imports);
                        }
                    }
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        if p.computed
                            && let Some(k) = p.key.as_expression()
                        {
                            scan_expr(k, at_top, has_tla, dyn_imports);
                        }
                        scan_expr(&p.value, at_top, has_tla, dyn_imports);
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => {
                        scan_expr(&sp.argument, at_top, has_tla, dyn_imports);
                    }
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                scan_expr(e, at_top, has_tla, dyn_imports);
            }
        }
        Expression::TaggedTemplateExpression(t) => {
            scan_expr(&t.tag, at_top, has_tla, dyn_imports);
            for e in &t.quasi.expressions {
                scan_expr(e, at_top, has_tla, dyn_imports);
            }
        }
        Expression::YieldExpression(y) => {
            if let Some(arg) = &y.argument {
                scan_expr(arg, at_top, has_tla, dyn_imports);
            }
        }
        Expression::TSAsExpression(e) => scan_expr(&e.expression, at_top, has_tla, dyn_imports),
        Expression::TSSatisfiesExpression(e) => {
            scan_expr(&e.expression, at_top, has_tla, dyn_imports);
        }
        Expression::TSTypeAssertion(e) => scan_expr(&e.expression, at_top, has_tla, dyn_imports),
        Expression::TSNonNullExpression(e) => scan_expr(&e.expression, at_top, has_tla, dyn_imports),
        Expression::TSInstantiationExpression(e) => {
            scan_expr(&e.expression, at_top, has_tla, dyn_imports);
        }
        _ => {}
    }
}

fn scan_argument(
    arg: &Argument<'_>,
    at_top: bool,
    has_tla: &mut bool,
    dyn_imports: &mut Vec<usize>,
) {
    match arg {
        Argument::SpreadElement(sp) => scan_expr(&sp.argument, at_top, has_tla, dyn_imports),
        other => {
            if let Some(e) = other.as_expression() {
                scan_expr(e, at_top, has_tla, dyn_imports);
            }
        }
    }
}
