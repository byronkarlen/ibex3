//! Zero-crate Oxc span-slicing TypeScript declaration (`.d.ts`) extractor shared by
//! `ibex3c --emit-dts`, `AgentWorkspace::emit_dts`, and `PreludeModule` sidecar drift checks
//! (`LLP 0017.003 §2.1`).
//!
//! Intentionally performs ZERO type inference: copies author-supplied TypeScript annotations by
//! source span, transitively includes module-private `type`/`interface` declarations referenced
//! by emitted signatures, and defaults unannotated positions to `unknown` (with warnings).
//!
//! @ref LLP 0017.003#21-shared-zero-crate-oxc-span-slicing-export-summarizer-ibex-compilesrcdtsrs-ibex3c-workspacers — shared Oxc span-slicing .d.ts extractor

use crate::CompileError;
use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

/// Extracted `.d.ts` text plus structured export metadata from a single JS/TS ES module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExtractedModuleDts {
    /// Emitted `.d.ts` source text (prefixed with `// ibex3-ibc-sha256: <hex>` when bound).
    pub dts: String,
    /// All exported symbol names (values + types).
    pub export_names: Vec<String>,
    /// Exported runtime value symbol names (`function`, `const`/`let`/`var`, `class`).
    pub value_export_names: Vec<String>,
    /// Exported `async function` / `async` arrow const symbol names (for missing-`await` checks).
    pub async_export_names: Vec<String>,
    /// Advisory warnings (e.g., unannotated exported `const` falling back to `unknown`).
    pub warnings: Vec<String>,
}

/// Parse `// ibex3-ibc-sha256: <64-hex>` header from a companion `.d.ts` file if present.
/// Returns `Err(...)` if a `// ibex3-ibc-sha256:` header is present but malformed (failing closed
/// rather than silently disabling drift verification).
pub fn parse_dts_ibc_sha256_header(dts: &str) -> Result<Option<String>, String> {
    for line in dts.lines().take(8) {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("// ibex3-ibc-sha256:") {
            let h = rest.trim();
            if h.len() == 64 && h.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Ok(Some(h.to_ascii_lowercase()));
            }
            return Err(format!(
                "malformed // ibex3-ibc-sha256 header: expected 64 hex chars, got '{}'",
                h
            ));
        }
    }
    Ok(None)
}

/// Extract `.d.ts` declarations and export metadata from `source` without type inference.
pub fn extract_module_dts(
    source: &str,
    filename: &str,
    ibc_sha256: Option<&str>,
) -> Result<ExtractedModuleDts, CompileError> {
    extract_module_dts_with_ts(source, filename, None, ibc_sha256)
}

/// Extract `.d.ts` declarations with an optional explicit `is_typescript` override (used by
/// `ibex3c --typescript --emit-dts` when compiling `.js` files as TypeScript).
pub fn extract_module_dts_with_ts(
    source: &str,
    filename: &str,
    is_typescript: Option<bool>,
    ibc_sha256: Option<&str>,
) -> Result<ExtractedModuleDts, CompileError> {
    let alloc = Allocator::default();
    let st = if filename.ends_with(".d.ts")
        || filename.ends_with(".d.mts")
        || filename.ends_with(".d.cts")
    {
        SourceType::d_ts()
    } else if filename.ends_with(".tsx") {
        SourceType::tsx()
    } else if filename.ends_with(".jsx") {
        if is_typescript == Some(true) {
            SourceType::tsx()
        } else {
            SourceType::jsx()
        }
    } else if is_typescript == Some(true) {
        SourceType::ts()
    } else if filename.ends_with(".js") || filename.ends_with(".mjs") || filename.ends_with(".cjs")
    {
        SourceType::mjs()
    } else {
        SourceType::ts()
    };
    let parsed = Parser::new(&alloc, source, st).parse();
    if !parsed.diagnostics.is_empty() {
        let diags = crate::limits::oxc_diagnostics_to_structured_with_offset(
            source,
            filename,
            "E_SYNTAX",
            &parsed.diagnostics,
            0,
            None,
        );
        let msg = parsed
            .diagnostics
            .iter()
            .map(|d| d.clone().render_with_source_code(source).to_string())
            .collect::<Vec<_>>()
            .join("\n");
        return Err(CompileError::with_diagnostics(msg, diags));
    }

    // Collect top-level module-private `interface` / `type` declarations so exported signatures
    // referencing a private type (e.g. `export function parse(): Row[]`) remain self-contained.
    let mut private_types: BTreeMap<String, String> = BTreeMap::new();
    let mut local_decls: BTreeMap<String, LocalDeclInfo> = BTreeMap::new();
    for stmt in &parsed.program.body {
        match stmt {
            Statement::TSInterfaceDeclaration(i) => {
                let name = i.id.name.to_string();
                private_types.insert(name, slice_span(source, i.span).to_owned());
            }
            Statement::TSTypeAliasDeclaration(t) => {
                let name = t.id.name.to_string();
                private_types.insert(name, slice_span(source, t.span).to_owned());
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    local_decls.insert(
                        id.name.to_string(),
                        LocalDeclInfo {
                            dts_line: format_function_signature(source, f, true),
                            is_async: f.r#async && !f.generator,
                            is_value: true,
                            warn: None,
                        },
                    );
                }
            }
            Statement::ClassDeclaration(c) => {
                if let Some(id) = &c.id {
                    local_decls.insert(
                        id.name.to_string(),
                        LocalDeclInfo {
                            dts_line: format_class_declaration(source, c, true),
                            is_async: false,
                            is_value: true,
                            warn: None,
                        },
                    );
                }
            }
            Statement::VariableDeclaration(v) => {
                for decl in &v.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &decl.id {
                        let (line, is_async, warn) =
                            format_var_declarator(source, id.name.as_str(), decl, true);
                        local_decls.insert(
                            id.name.to_string(),
                            LocalDeclInfo {
                                dts_line: line,
                                is_async,
                                is_value: true,
                                warn,
                            },
                        );
                    }
                }
            }
            _ => {}
        }
    }

    let mut export_lines: Vec<String> = Vec::new();
    let mut export_names = UniqueNames::default();
    let mut value_export_names = UniqueNames::default();
    let mut async_export_names = UniqueNames::default();
    let mut warnings: Vec<String> = Vec::new();
    let mut exported_type_names: BTreeSet<String> = BTreeSet::new();

    for stmt in &parsed.program.body {
        match stmt {
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        let name = id.name.to_string();
                        export_lines.push(format_function_signature(source, f, true));
                        export_names.push(&name);
                        value_export_names.push(&name);
                        if f.r#async && !f.generator {
                            async_export_names.push(&name);
                        }
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        collect_binding_exports(
                            source,
                            d,
                            &mut export_lines,
                            &mut export_names,
                            &mut value_export_names,
                            &mut async_export_names,
                            &mut warnings,
                        );
                    }
                }
                Declaration::ClassDeclaration(c) => {
                    if let Some(id) = &c.id {
                        let name = id.name.to_string();
                        export_lines.push(format_class_declaration(source, c, true));
                        export_names.push(&name);
                        value_export_names.push(&name);
                    }
                }
                Declaration::TSInterfaceDeclaration(i) => {
                    let name = i.id.name.to_string();
                    export_lines.push(format!("export {}", slice_span(source, i.span).trim()));
                    export_names.push(&name);
                    exported_type_names.insert(name);
                }
                Declaration::TSTypeAliasDeclaration(t) => {
                    let name = t.id.name.to_string();
                    export_lines.push(format!("export {}", slice_span(source, t.span).trim()));
                    export_names.push(&name);
                    exported_type_names.insert(name);
                }
                Declaration::TSEnumDeclaration(e) => {
                    let name = e.id.name.to_string();
                    export_lines.push(format!("export {}", slice_span(source, e.span).trim()));
                    export_names.push(&name);
                    value_export_names.push(&name);
                    exported_type_names.insert(name);
                }
                Declaration::TSNamespaceDeclaration(m) => {
                    let name = m.id.name.to_string();
                    export_lines.push(format!("export {}", slice_span(source, m.span).trim()));
                    export_names.push(&name);
                    value_export_names.push(&name);
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    let exported = spec.exported.name().to_string();
                    let local = spec.local.name().to_string();
                    let is_type_only = exp.export_kind.is_type() || spec.export_kind.is_type();
                    export_names.push(&exported);
                    if is_type_only
                        || (private_types.contains_key(&local) && !local_decls.contains_key(&local))
                    {
                        if let Some(def) = private_types.get(&local) {
                            if local == exported {
                                if exported_type_names.insert(local.clone()) {
                                    export_lines.push(format!("export {}", def.trim()));
                                }
                            } else {
                                // Emit private definition once (pulled in by transitive closure)
                                // and alias concisely so `export type { T as A, T as B }` never blows up!
                                export_lines.push(format!("export type {exported} = {local};"));
                                exported_type_names.insert(exported);
                            }
                        } else {
                            export_lines.push(format!("export type {exported} = unknown;"));
                            exported_type_names.insert(exported);
                        }
                        continue;
                    }
                    value_export_names.push(&exported);
                    if let Some(info) = local_decls.get(&local) {
                        if local == exported {
                            export_lines.push(info.dts_line.clone());
                        } else {
                            export_lines.push(format!("export const {exported}: unknown;"));
                        }
                        if info.is_async {
                            async_export_names.push(&exported);
                        }
                        if let Some(ref w) = info.warn {
                            warnings.push(w.clone());
                        }
                    } else {
                        export_lines.push(format!("export const {exported}: unknown;"));
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                export_names.push("default");
                value_export_names.push("default");
                match &exp.declaration {
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                        let sig = format_function_signature(source, f, false);
                        export_lines.push(format!("export default {sig}"));
                        if f.r#async && !f.generator {
                            async_export_names.push("default");
                        }
                    }
                    ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                        let sig = format_class_declaration(source, c, false);
                        export_lines.push(format!("export default {sig}"));
                    }
                    _ => {
                        export_lines.push(
                            "declare const __ibex_default: unknown;\nexport default __ibex_default;"
                                .to_owned(),
                        );
                    }
                }
            }
            _ => {}
        }
    }

    // Transitively pull in module-private `type` / `interface` declarations referenced by any
    // emitted exported signature so generated `.d.ts` never references an undefined local type!
    let mut needed_private: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = export_lines.iter().cloned().collect();
    while let Some(text) = queue.pop_front() {
        for ident in scan_identifiers(&text) {
            if !exported_type_names.contains(&ident)
                && !needed_private.contains(&ident)
                && let Some(def) = private_types.get(&ident)
            {
                needed_private.insert(ident);
                queue.push_back(def.clone());
            }
        }
    }

    let mut dts = String::new();
    if let Some(sha) = ibc_sha256 {
        dts.push_str("// ibex3-ibc-sha256: ");
        dts.push_str(sha);
        dts.push('\n');
    }
    for name in &needed_private {
        if let Some(def) = private_types.get(name) {
            dts.push_str(def.trim());
            dts.push('\n');
        }
    }
    for line in &export_lines {
        dts.push_str(line.trim());
        dts.push('\n');
    }

    Ok(ExtractedModuleDts {
        dts,
        export_names: export_names.items,
        value_export_names: value_export_names.items,
        async_export_names: async_export_names.items,
        warnings,
    })
}

#[derive(Default)]
struct UniqueNames {
    items: Vec<String>,
    seen: HashSet<String>,
}

impl UniqueNames {
    fn push(&mut self, name: &str) {
        if self.seen.insert(name.to_owned()) {
            self.items.push(name.to_owned());
        }
    }
}

struct LocalDeclInfo {
    dts_line: String,
    is_async: bool,
    #[allow(dead_code)]
    is_value: bool,
    warn: Option<String>,
}

fn slice_span(source: &str, span: oxc_span::Span) -> &str {
    let start = (span.start as usize).min(source.len());
    let end = (span.end as usize).min(source.len());
    if start <= end && source.is_char_boundary(start) && source.is_char_boundary(end) {
        &source[start..end]
    } else {
        ""
    }
}

fn format_params(source: &str, params: &FormalParameters<'_>) -> String {
    // Only trailing defaulted parameters may use `?`; an earlier defaulted parameter followed by
    // a required parameter must emit `T | undefined` to stay syntactically valid TypeScript!
    let mut has_required_after = vec![false; params.items.len()];
    let mut seen_required = false;
    for i in (0..params.items.len()).rev() {
        has_required_after[i] = seen_required;
        let p = &params.items[i];
        if !p.optional && p.initializer.is_none() {
            seen_required = true;
        }
    }
    let mut parts: Vec<String> = Vec::new();
    for (idx, p) in params.items.iter().enumerate() {
        let pat = slice_span(source, p.pattern.span()).trim();
        let has_ann = p.type_annotation.is_some();
        let opt = if p.optional && !pat.ends_with('?') && !has_required_after[idx] {
            "?"
        } else {
            ""
        };
        if has_ann {
            if p.initializer.is_some() {
                let name = match &p.pattern {
                    BindingPattern::BindingIdentifier(id) => id.name.as_str(),
                    _ => "arg",
                };
                let ty = slice_span(
                    source,
                    p.type_annotation
                        .as_ref()
                        .unwrap()
                        .type_annotation
                        .span(),
                )
                .trim();
                if has_required_after[idx] {
                    parts.push(format!("{name}: {ty} | undefined"));
                } else {
                    parts.push(format!("{name}?: {ty}"));
                }
            } else {
                parts.push(slice_span(source, p.span).trim().to_owned());
            }
        } else if p.initializer.is_some() {
            let name = match &p.pattern {
                BindingPattern::BindingIdentifier(id) => id.name.as_str(),
                _ => "arg",
            };
            if has_required_after[idx] {
                parts.push(format!("{name}: unknown"));
            } else {
                parts.push(format!("{name}?: unknown"));
            }
        } else {
            let name = match &p.pattern {
                BindingPattern::BindingIdentifier(id) => id.name.as_str(),
                _ => "arg",
            };
            parts.push(format!("{name}{opt}: unknown"));
        }
    }
    if let Some(ref rest) = params.rest {
        if rest.type_annotation.is_some() {
            parts.push(slice_span(source, rest.span).trim().to_owned());
        } else {
            let name = match &rest.rest.argument {
                BindingPattern::BindingIdentifier(id) => id.name.as_str(),
                _ => "args",
            };
            parts.push(format!("...{name}: unknown[]"));
        }
    }
    parts.join(", ")
}

fn format_function_signature(source: &str, f: &Function<'_>, export_kw: bool) -> String {
    let name_part = match f.id.as_ref() {
        Some(id) => format!(" {}", id.name),
        None => String::new(),
    };
    let type_params = f
        .type_parameters
        .as_ref()
        .map(|tp| slice_span(source, tp.span).trim())
        .unwrap_or("");
    let params = format_params(source, &f.params);
    let ret = f
        .return_type
        .as_ref()
        .map(|rt| slice_span(source, rt.type_annotation.span()).trim().to_owned())
        .unwrap_or_else(|| {
            if f.r#async && f.generator {
                "AsyncGenerator<unknown, unknown, unknown>".to_owned()
            } else if f.generator {
                "Generator<unknown, unknown, unknown>".to_owned()
            } else if f.r#async {
                "Promise<unknown>".to_owned()
            } else {
                "unknown".to_owned()
            }
        });
    let prefix = if export_kw { "export " } else { "" };
    format!("{prefix}function{name_part}{type_params}({params}): {ret};")
}

fn format_var_declarator(
    source: &str,
    name: &str,
    decl: &VariableDeclarator<'_>,
    export_kw: bool,
) -> (String, bool, Option<String>) {
    let prefix = if export_kw { "export " } else { "" };
    let mut is_async = false;
    if let Some(ref ann) = decl.type_annotation {
        let ty = slice_span(source, ann.type_annotation.span()).trim();
        if let Some(Expression::ArrowFunctionExpression(af)) = &decl.init {
            is_async = af.r#async;
        } else if let Some(Expression::FunctionExpression(fe)) = &decl.init {
            is_async = fe.r#async && !fe.generator;
        }
        return (format!("{prefix}const {name}: {ty};"), is_async, None);
    }
    match &decl.init {
        Some(Expression::ArrowFunctionExpression(af)) => {
            is_async = af.r#async;
            let tp = af
                .type_parameters
                .as_ref()
                .map(|t| slice_span(source, t.span).trim())
                .unwrap_or("");
            let params = format_params(source, &af.params);
            let ret = af
                .return_type
                .as_ref()
                .map(|rt| slice_span(source, rt.type_annotation.span()).trim().to_owned())
                .unwrap_or_else(|| {
                    if af.r#async {
                        "Promise<unknown>".to_owned()
                    } else {
                        "unknown".to_owned()
                    }
                });
            (
                format!("{prefix}function {name}{tp}({params}): {ret};"),
                is_async,
                None,
            )
        }
        Some(Expression::FunctionExpression(fe)) => {
            is_async = fe.r#async && !fe.generator;
            let tp = fe
                .type_parameters
                .as_ref()
                .map(|t| slice_span(source, t.span).trim())
                .unwrap_or("");
            let params = format_params(source, &fe.params);
            let ret = fe
                .return_type
                .as_ref()
                .map(|rt| slice_span(source, rt.type_annotation.span()).trim().to_owned())
                .unwrap_or_else(|| {
                    if fe.r#async && fe.generator {
                        "AsyncGenerator<unknown, unknown, unknown>".to_owned()
                    } else if fe.generator {
                        "Generator<unknown, unknown, unknown>".to_owned()
                    } else if fe.r#async {
                        "Promise<unknown>".to_owned()
                    } else {
                        "unknown".to_owned()
                    }
                });
            (
                format!("{prefix}function {name}{tp}({params}): {ret};"),
                is_async,
                None,
            )
        }
        Some(Expression::StringLiteral(_)) => (format!("{prefix}const {name}: string;"), false, None),
        Some(Expression::NumericLiteral(_)) => (format!("{prefix}const {name}: number;"), false, None),
        Some(Expression::BooleanLiteral(_)) => (format!("{prefix}const {name}: boolean;"), false, None),
        _ => (
            format!("{prefix}const {name}: unknown;"),
            false,
            Some(format!(
                "export '{name}' has no explicit type annotation; emitted as 'unknown'"
            )),
        ),
    }
}

fn collect_binding_exports(
    source: &str,
    decl: &VariableDeclarator<'_>,
    export_lines: &mut Vec<String>,
    export_names: &mut UniqueNames,
    value_export_names: &mut UniqueNames,
    async_export_names: &mut UniqueNames,
    warnings: &mut Vec<String>,
) {
    match &decl.id {
        BindingPattern::BindingIdentifier(id) => {
            let name = id.name.to_string();
            let (line, is_async, warn) = format_var_declarator(source, &name, decl, true);
            export_lines.push(line);
            export_names.push(&name);
            value_export_names.push(&name);
            if is_async {
                async_export_names.push(&name);
            }
            if let Some(w) = warn {
                warnings.push(w);
            }
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                if let BindingPattern::BindingIdentifier(id) = &prop.value {
                    let name = id.name.to_string();
                    export_lines.push(format!("export const {name}: unknown;"));
                    export_names.push(&name);
                    value_export_names.push(&name);
                }
            }
            if let Some(ref rest) = obj.rest
                && let BindingPattern::BindingIdentifier(id) = &rest.argument
            {
                let name = id.name.to_string();
                export_lines.push(format!("export const {name}: unknown;"));
                export_names.push(&name);
                value_export_names.push(&name);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for elem in arr.elements.iter().flatten() {
                if let BindingPattern::BindingIdentifier(id) = elem {
                    let name = id.name.to_string();
                    export_lines.push(format!("export const {name}: unknown;"));
                    export_names.push(&name);
                    value_export_names.push(&name);
                }
            }
        }
        BindingPattern::AssignmentPattern(ap) => {
            if let BindingPattern::BindingIdentifier(id) = &ap.left {
                let name = id.name.to_string();
                export_lines.push(format!("export const {name}: unknown;"));
                export_names.push(&name);
                value_export_names.push(&name);
            }
        }
    }
}

fn format_class_declaration(source: &str, c: &Class<'_>, export_kw: bool) -> String {
    let name = c
        .id
        .as_ref()
        .map(|id| id.name.as_str())
        .unwrap_or("DefaultClass");
    let tp = c
        .type_parameters
        .as_ref()
        .map(|t| slice_span(source, t.span).trim())
        .unwrap_or("");
    let mut members: Vec<String> = Vec::new();
    for el in &c.body.body {
        match el {
            ClassElement::MethodDefinition(m) => {
                let key = match &m.key {
                    PropertyKey::StaticIdentifier(id) => id.name.as_str(),
                    _ => continue,
                };
                let stat = if m.r#static { "static " } else { "" };
                let params = format_params(source, &m.value.params);
                let mtp = m
                    .value
                    .type_parameters
                    .as_ref()
                    .map(|t| slice_span(source, t.span).trim())
                    .unwrap_or("");
                match m.kind {
                    MethodDefinitionKind::Constructor => {
                        members.push(format!("  constructor({params});"));
                    }
                    MethodDefinitionKind::Get => {
                        let ret = m
                            .value
                            .return_type
                            .as_ref()
                            .map(|rt| {
                                slice_span(source, rt.type_annotation.span())
                                    .trim()
                                    .to_owned()
                            })
                            .unwrap_or_else(|| "unknown".to_owned());
                        members.push(format!("  {stat}get {key}(): {ret};"));
                    }
                    MethodDefinitionKind::Set => {
                        members.push(format!("  {stat}set {key}({params});"));
                    }
                    MethodDefinitionKind::Method => {
                        let ret = m
                            .value
                            .return_type
                            .as_ref()
                            .map(|rt| {
                                slice_span(source, rt.type_annotation.span())
                                    .trim()
                                    .to_owned()
                            })
                            .unwrap_or_else(|| {
                                if m.value.r#async && m.value.generator {
                                    "AsyncGenerator<unknown, unknown, unknown>".to_owned()
                                } else if m.value.generator {
                                    "Generator<unknown, unknown, unknown>".to_owned()
                                } else if m.value.r#async {
                                    "Promise<unknown>".to_owned()
                                } else {
                                    "unknown".to_owned()
                                }
                            });
                        members.push(format!("  {stat}{key}{mtp}({params}): {ret};"));
                    }
                }
            }
            ClassElement::PropertyDefinition(p) => {
                let key = match &p.key {
                    PropertyKey::StaticIdentifier(id) => id.name.as_str(),
                    _ => continue,
                };
                let stat = if p.r#static { "static " } else { "" };
                let ro = if p.readonly { "readonly " } else { "" };
                let opt = if p.optional { "?" } else { "" };
                let ty = p
                    .type_annotation
                    .as_ref()
                    .map(|ann| slice_span(source, ann.type_annotation.span()).trim())
                    .unwrap_or("unknown");
                members.push(format!("  {stat}{ro}{key}{opt}: {ty};"));
            }
            _ => {}
        }
    }
    let prefix = if export_kw { "export " } else { "" };
    if members.is_empty() {
        format!("{prefix}class {name}{tp} {{}}")
    } else {
        format!("{prefix}class {name}{tp} {{\n{}\n}}", members.join("\n"))
    }
}

fn scan_identifiers(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_alphabetic() || b == b'_' || b == b'$' {
            let start = i;
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$')
            {
                i += 1;
            }
            out.push(text[start..i].to_owned());
        } else {
            i += 1;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_exported_signatures_and_private_type_closure() {
        let src = r#"
interface Inner { tag: string; }
interface Row { id: number; meta: Inner; }
interface UnusedPrivate { secret: boolean; }

export function parseRows(raw: string, limit?: number): Row[] {
    return [];
}
export async function fetchRow(id: number): Promise<Row> {
    return { id, meta: { tag: "a" } };
}
export const VERSION: string = "1.0";
export const helper = (x: number): number => x * 2;
"#;
        let out = extract_module_dts(src, "mod.ts", Some(&"a".repeat(64))).unwrap();
        assert_eq!(
            parse_dts_ibc_sha256_header(&out.dts).unwrap().as_deref(),
            Some("a".repeat(64).as_str())
        );
        assert!(parse_dts_ibc_sha256_header("// ibex3-ibc-sha256: not-valid-hex\n").is_err());
        assert!(out.dts.contains("interface Row { id: number; meta: Inner; }"));
        assert!(out.dts.contains("interface Inner { tag: string; }"));
        assert!(!out.dts.contains("UnusedPrivate"));
        assert!(out.dts.contains("export function parseRows(raw: string, limit?: number): Row[];"));
        assert!(out.dts.contains("export function fetchRow(id: number): Promise<Row>;"));
        assert!(out.dts.contains("export const VERSION: string;"));
        assert!(out.dts.contains("export function helper(x: number): number;"));
        assert_eq!(out.async_export_names, vec!["fetchRow"]);
        assert_eq!(
            out.value_export_names,
            vec!["parseRows", "fetchRow", "VERSION", "helper"]
        );
    }
}
