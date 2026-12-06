//! Single-parse static admission hook (`AdmitPolicy`) operating directly on Oxc's parsed AST
//! with zero extra lexing or parsing and exact original `.ts`/`.tsx` `file:line:col` spans.
//!
//! @ref LLP 0006.003#1-single-parse-jsadmit-via-admitpolicy-hook-zero-double-parsing — single-parse AdmitPolicy AST visitor
//! @ref LLP 0006.004#4-node-built-in-policy-zero-ambient-authority-owned-by-exact3 — fail-closed node:* admission check

use std::{collections::HashSet, fmt};

use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType, Span};

use crate::{CompileError, Result, debug_info::LineIndex};

/// Provenance of a module being admitted.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
pub enum ModuleOrigin {
    #[default]
    AppAuthored,
    NodeModules,
}

/// Capabilities explicitly granted to a module during admission checking.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct GrantedCapabilities {
    pub random: bool,
    pub clock: bool,
    pub timers: bool,
    pub network: bool,
    pub allowed_node_builtins: HashSet<String>,
}

/// Outcome of admitting a module or individual AST finding.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum AdmitDisposition {
    Admitted,
    AdmittedLazyTrap,
    Rejected,
}

/// Single diagnostic finding emitted by `AdmitPolicy` with exact original `file:line:col`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmitFinding {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub rule: &'static str,
    pub disposition: AdmitDisposition,
    pub message: String,
}

impl fmt::Display for AdmitFinding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}:{}:{}: [{}] {}",
            self.file, self.line, self.col, self.rule, self.message
        )
    }
}

/// Full admission report returned by `check_program` / `admit_source`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmitReport {
    pub disposition: AdmitDisposition,
    pub findings: Vec<AdmitFinding>,
}

impl AdmitReport {
    pub fn is_rejected(&self) -> bool {
        self.disposition == AdmitDisposition::Rejected
    }

    pub fn into_compile_error(self) -> CompileError {
        let mut msgs = Vec::new();
        let mut diags = Vec::new();
        for f in self
            .findings
            .into_iter()
            .filter(|f| f.disposition == AdmitDisposition::Rejected)
        {
            msgs.push(f.to_string());
            diags.push(crate::CompileDiagnostic {
                file: f.file,
                line: f.line,
                col: f.col,
                end_line: None,
                end_col: None,
                code: f.rule.to_owned(),
                message: f.message,
                source_line: None,
            });
        }
        CompileError::with_diagnostics(msgs.join("\n"), diags)
    }
}

/// Configurable single-parse Exact3 admission policy run directly on Oxc's AST.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmitPolicy {
    pub origin: ModuleOrigin,
    pub granted: GrantedCapabilities,
    pub check_nondeterminism: bool,
    pub lazy_trap_node_modules_foreign_globals: bool,
    pub allow_static_dynamic_import: bool,
}

impl Default for AdmitPolicy {
    fn default() -> Self {
        Self::strict_app()
    }
}

impl AdmitPolicy {
    pub fn strict_app() -> Self {
        Self {
            origin: ModuleOrigin::AppAuthored,
            granted: GrantedCapabilities::default(),
            check_nondeterminism: true,
            lazy_trap_node_modules_foreign_globals: true,
            allow_static_dynamic_import: true,
        }
    }

    pub fn node_modules() -> Self {
        Self {
            origin: ModuleOrigin::NodeModules,
            ..Self::strict_app()
        }
    }

    pub fn with_origin(&self, origin: ModuleOrigin) -> Self {
        let mut cloned = self.clone();
        cloned.origin = origin;
        cloned
    }
}

const FOREIGN_GLOBALS: &[&str] = &[
    "window",
    "document",
    "navigator",
    "self",
    "process",
    "global",
    "top",
    "parent",
    "frames",
    "opener",
    "content",
    "localStorage",
];

const NODE_BUILTINS: &[&str] = &[
    "assert",
    "assert/strict",
    "async_hooks",
    "buffer",
    "child_process",
    "cluster",
    "constants",
    "crypto",
    "dgram",
    "diagnostics_channel",
    "dns",
    "dns/promises",
    "domain",
    "events",
    "fs",
    "fs/promises",
    "http",
    "http2",
    "https",
    "inspector",
    "module",
    "net",
    "os",
    "path",
    "path/posix",
    "path/win32",
    "perf_hooks",
    "process",
    "punycode",
    "querystring",
    "readline",
    "readline/promises",
    "repl",
    "stream",
    "stream/consumers",
    "stream/promises",
    "stream/web",
    "string_decoder",
    "sys",
    "timers",
    "timers/promises",
    "tls",
    "tty",
    "url",
    "util",
    "v8",
    "vm",
    "wasi",
    "worker_threads",
    "zlib",
];

/// Returns true if `specifier` names a `node:*` or bare Node.js built-in module.
pub fn is_node_builtin_specifier(specifier: &str) -> bool {
    specifier.starts_with("node:") || NODE_BUILTINS.contains(&specifier)
}

/// Standalone helper to parse and admit a single source string with exact `file:line:col` spans.
pub fn admit_source(
    source: &str,
    filename: &str,
    is_typescript: bool,
    policy: &AdmitPolicy,
) -> Result<AdmitReport> {
    let mut ty = SourceType::from_path(filename)
        .unwrap_or_else(|_| SourceType::default().with_module(true));
    if is_typescript {
        ty = ty.with_typescript(true);
    }
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, ty).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(CompileError::new(
            parsed
                .diagnostics
                .iter()
                .map(|d| d.clone().render_with_source_code(source).to_string())
                .collect::<Vec<_>>()
                .join("\n"),
        ));
    }
    let built = SemanticBuilder::new()
        .with_build_nodes(true)
        .with_check_syntax_error(true)
        .build(&parsed.program);
    if !built.diagnostics.is_empty() {
        return Err(CompileError::new(
            built
                .diagnostics
                .iter()
                .map(|d| d.clone().render_with_source_code(source).to_string())
                .collect::<Vec<_>>()
                .join("\n"),
        ));
    }
    let line_index = LineIndex::new(source);
    Ok(check_program(
        &parsed.program,
        &built.semantic,
        &line_index,
        filename,
        policy,
    ))
}

/// Run `AdmitPolicy` directly on an already-parsed Oxc `Program` + `Semantic` (zero extra parsing).
pub(crate) fn check_program<'a>(
    program: &'a Program<'a>,
    semantic: &Semantic<'a>,
    line_index: &LineIndex<'_>,
    filename: &str,
    policy: &AdmitPolicy,
) -> AdmitReport {
    let mut ctx = AdmitCtx {
        semantic,
        line_index,
        filename,
        policy,
        findings: Vec::new(),
        reported_spans: HashSet::new(),
    };
    ctx.check_module_specifiers(program);
    ctx.check_nodes();
    let disposition = if ctx
        .findings
        .iter()
        .any(|f| f.disposition == AdmitDisposition::Rejected)
    {
        AdmitDisposition::Rejected
    } else if ctx
        .findings
        .iter()
        .any(|f| f.disposition == AdmitDisposition::AdmittedLazyTrap)
    {
        AdmitDisposition::AdmittedLazyTrap
    } else {
        AdmitDisposition::Admitted
    };
    AdmitReport {
        disposition,
        findings: ctx.findings,
    }
}

struct AdmitCtx<'a, 's> {
    semantic: &'s Semantic<'a>,
    line_index: &'s LineIndex<'s>,
    filename: &'s str,
    policy: &'s AdmitPolicy,
    findings: Vec<AdmitFinding>,
    reported_spans: HashSet<(u32, &'static str)>,
}

impl<'a> AdmitCtx<'a, '_> {
    fn push(&mut self, span: Span, rule: &'static str, disposition: AdmitDisposition, msg: String) {
        if !self.reported_spans.insert((span.start, rule)) {
            return;
        }
        let (line, col) = self.line_index.line_col(span.start);
        self.findings.push(AdmitFinding {
            file: self.filename.to_string(),
            line,
            col,
            rule,
            disposition,
            message: msg,
        });
    }

    fn is_unbound(&self, id: &IdentifierReference<'a>) -> bool {
        id.reference_id
            .get()
            .and_then(|r| self.semantic.scoping().get_reference(r).symbol_id())
            .is_none()
    }

    fn is_node_builtin_allowed(&self, spec: &str) -> bool {
        if self.policy.granted.allowed_node_builtins.contains(spec) {
            return true;
        }
        if let Some(bare) = spec.strip_prefix("node:")
            && self.policy.granted.allowed_node_builtins.contains(bare)
        {
            return true;
        }
        let prefixed = format!("node:{spec}");
        self.policy.granted.allowed_node_builtins.contains(&prefixed)
    }

    fn check_specifier(&mut self, spec: &str, span: Span) {
        if is_node_builtin_specifier(spec) && !self.is_node_builtin_allowed(spec) {
            self.push(
                span,
                "forbidden.node_builtin",
                AdmitDisposition::Rejected,
                format!("Node built-in specifier {spec:?} is forbidden by admission policy"),
            );
        }
    }

    fn check_module_specifiers(&mut self, program: &'a Program<'a>) {
        for stmt in &program.body {
            match stmt {
                Statement::ImportDeclaration(d) if !d.import_kind.is_type() => {
                    self.check_specifier(&d.source.value.display().to_string(), d.source.span);
                }
                Statement::ExportFromDeclaration(d) if !d.export_kind.is_type() => {
                    self.check_specifier(&d.source.value.display().to_string(), d.source.span);
                }
                Statement::ExportAllDeclaration(d) if !d.export_kind.is_type() => {
                    self.check_specifier(&d.source.value.display().to_string(), d.source.span);
                }
                _ => {}
            }
        }
    }

    fn check_nodes(&mut self) {
        let nodes = self.semantic.nodes();
        for node in nodes.iter() {
            match node.kind() {
                AstKind::WithStatement(w) => {
                    self.push(
                        w.span,
                        "disallowed.with",
                        AdmitDisposition::Rejected,
                        "`with` statement is disallowed in capability-safe mode".into(),
                    );
                }
                AstKind::ImportExpression(ie) => {
                    if let Expression::StringLiteral(lit) = ie.source.without_parentheses() {
                        if !self.policy.allow_static_dynamic_import {
                            self.push(
                                ie.span,
                                "disallowed.dynamic_import",
                                AdmitDisposition::Rejected,
                                "dynamic `import()` is disallowed by admission policy".into(),
                            );
                        } else {
                            self.check_specifier(&lit.value.display().to_string(), lit.span);
                        }
                    } else {
                        self.push(
                            ie.span,
                            "disallowed.dynamic_import",
                            AdmitDisposition::Rejected,
                            "dynamic non-literal `import(expr)` is disallowed".into(),
                        );
                    }
                }
                AstKind::CallExpression(call) => {
                    if let Expression::Identifier(id) = call.callee.without_parentheses()
                        && self.is_unbound(id)
                    {
                        match id.name.as_str() {
                            "eval" => {
                                self.push(
                                    call.span,
                                    "disallowed.eval",
                                    AdmitDisposition::Rejected,
                                    "direct `eval(...)` is disallowed".into(),
                                );
                            }
                            "Function" => {
                                self.push(
                                    call.span,
                                    "disallowed.function_ctor",
                                    AdmitDisposition::Rejected,
                                    "`Function(...)` constructor is disallowed".into(),
                                );
                            }
                            "require" => {
                                if call.arguments.len() == 1
                                    && let Some(Expression::StringLiteral(lit)) = call.arguments[0]
                                        .as_expression()
                                        .map(|e| e.without_parentheses())
                                {
                                    self.check_specifier(&lit.value.display().to_string(), lit.span);
                                } else {
                                    self.push(
                                        call.span,
                                        "disallowed.dynamic_require",
                                        AdmitDisposition::Rejected,
                                        "dynamic `require(expr)` is disallowed".into(),
                                    );
                                }
                            }
                            _ => {}
                        }
                    }
                }
                AstKind::NewExpression(ne) => {
                    if let Expression::Identifier(id) = ne.callee.without_parentheses()
                        && self.is_unbound(id)
                        && id.name == "Function"
                    {
                        self.push(
                            ne.span,
                            "disallowed.function_ctor",
                            AdmitDisposition::Rejected,
                            "`new Function(...)` is disallowed".into(),
                        );
                    }
                }
                AstKind::StaticMemberExpression(m) => {
                    self.check_member_access(&m.object, m.property.name.as_str(), m.span);
                }
                AstKind::ComputedMemberExpression(m) => {
                    if let Expression::StringLiteral(lit) = m.expression.without_parentheses()
                        && let Some(prop) = lit.value.as_str()
                    {
                        self.check_member_access(&m.object, prop, m.span);
                    }
                }
                AstKind::IdentifierReference(id) if self.is_unbound(id) => {
                    let name = id.name.as_str();
                    if name == "eval" {
                        self.push(
                            id.span,
                            "disallowed.eval",
                            AdmitDisposition::Rejected,
                            "indirect `eval` reference is disallowed".into(),
                        );
                    } else if FOREIGN_GLOBALS.contains(&name) {
                        if !self.is_typeof_guarded(node.id(), name) {
                            let disp = if self.policy.origin == ModuleOrigin::NodeModules
                                && self.policy.lazy_trap_node_modules_foreign_globals
                            {
                                AdmitDisposition::AdmittedLazyTrap
                            } else {
                                AdmitDisposition::Rejected
                            };
                            self.push(
                                id.span,
                                "foreign.global",
                                disp,
                                format!("unguarded access to foreign global `{name}`"),
                            );
                        }
                    } else if self.policy.check_nondeterminism && !self.is_direct_typeof(node.id())
                    {
                        match name {
                            "setInterval" | "setImmediate" if !self.policy.granted.timers => {
                                self.push(
                                    id.span,
                                    "nondeterministic.global",
                                    AdmitDisposition::Rejected,
                                    format!("ungranted nondeterministic global `{name}`"),
                                );
                            }
                            "XMLHttpRequest" if !self.policy.granted.network => {
                                self.push(
                                    id.span,
                                    "nondeterministic.global",
                                    AdmitDisposition::Rejected,
                                    "ungranted nondeterministic global `XMLHttpRequest`".into(),
                                );
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn check_member_access(&mut self, obj: &Expression<'a>, prop: &str, span: Span) {
        let Expression::Identifier(id) = obj.without_parentheses() else {
            return;
        };
        if !self.is_unbound(id) {
            return;
        }
        match (id.name.as_str(), prop) {
            ("globalThis", "eval") => {
                self.push(
                    span,
                    "disallowed.eval",
                    AdmitDisposition::Rejected,
                    "`globalThis.eval` is disallowed".into(),
                );
            }
            ("globalThis", "Function") => {
                self.push(
                    span,
                    "disallowed.function_ctor",
                    AdmitDisposition::Rejected,
                    "`globalThis.Function` is disallowed".into(),
                );
            }
            ("Math", "random")
                if self.policy.check_nondeterminism && !self.policy.granted.random =>
            {
                self.push(
                    span,
                    "nondeterministic.random",
                    AdmitDisposition::Rejected,
                    "`Math.random` requires the `random` capability".into(),
                );
            }
            ("Date", "now") if self.policy.check_nondeterminism && !self.policy.granted.clock => {
                self.push(
                    span,
                    "nondeterministic.clock",
                    AdmitDisposition::Rejected,
                    "`Date.now` requires the `clock` capability".into(),
                );
            }
            _ => {}
        }
    }

    fn is_direct_typeof(&self, id: NodeId) -> bool {
        let mut cur = id;
        loop {
            let parent = self.semantic.nodes().parent_id(cur);
            if parent == cur {
                return false;
            }
            match self.semantic.nodes().kind(parent) {
                AstKind::ParenthesizedExpression(_) => cur = parent,
                AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Typeof => return true,
                _ => return false,
            }
        }
    }

    /// True if `id` is either directly inside `typeof <name>` OR guarded by a dominating
    /// `typeof <name> !== "undefined"` / `typeof <name> === "object"` check.
    fn is_typeof_guarded(&self, id: NodeId, name: &str) -> bool {
        if self.is_direct_typeof(id) {
            return true;
        }
        let target_span = self.semantic.nodes().kind(id).span();
        for ancestor in self.semantic.nodes().ancestors(id).skip(1) {
            match ancestor.kind() {
                AstKind::IfStatement(if_stmt) => {
                    let cons_span = if_stmt.consequent.span();
                    if contains_span(cons_span, target_span)
                        && expr_guards_defined(&if_stmt.test, name)
                    {
                        return true;
                    }
                    if let Some(alt) = &if_stmt.alternate
                        && contains_span(alt.span(), target_span)
                        && expr_guards_undefined(&if_stmt.test, name)
                    {
                        return true;
                    }
                }
                AstKind::ConditionalExpression(cond) => {
                    if contains_span(cond.consequent.span(), target_span)
                        && expr_guards_defined(&cond.test, name)
                    {
                        return true;
                    }
                    if contains_span(cond.alternate.span(), target_span)
                        && expr_guards_undefined(&cond.test, name)
                    {
                        return true;
                    }
                }
                AstKind::LogicalExpression(log) => {
                    if log.operator == LogicalOperator::And
                        && contains_span(log.right.span(), target_span)
                        && expr_guards_defined(&log.left, name)
                    {
                        return true;
                    }
                    if log.operator == LogicalOperator::Or
                        && contains_span(log.right.span(), target_span)
                        && expr_guards_undefined(&log.left, name)
                    {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }
}

fn contains_span(outer: Span, inner: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

fn is_typeof_of(expr: &Expression<'_>, name: &str) -> bool {
    if let Expression::UnaryExpression(u) = expr.without_parentheses()
        && u.operator == UnaryOperator::Typeof
        && let Expression::Identifier(id) = u.argument.without_parentheses()
    {
        return id.name == name;
    }
    false
}

fn string_lit<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    if let Expression::StringLiteral(s) = expr.without_parentheses() {
        s.value.as_str()
    } else {
        None
    }
}

/// True if `test` positively guards that `name` is defined (e.g., `typeof window !== "undefined"`
/// or `typeof window === "object"` or compound `&&` containing such a check).
fn expr_guards_defined(test: &Expression<'_>, name: &str) -> bool {
    match test.without_parentheses() {
        Expression::BinaryExpression(b) => {
            let (typeof_side, str_side) = if is_typeof_of(&b.left, name) {
                (true, string_lit(&b.right))
            } else if is_typeof_of(&b.right, name) {
                (true, string_lit(&b.left))
            } else {
                (false, None)
            };
            if !typeof_side {
                return false;
            }
            matches!(
                (b.operator, str_side),
                (
                    BinaryOperator::StrictInequality | BinaryOperator::Inequality,
                    Some("undefined"),
                ) | (
                    BinaryOperator::StrictEquality | BinaryOperator::Equality,
                    Some("object" | "function"),
                )
            )
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            expr_guards_defined(&l.left, name) || expr_guards_defined(&l.right, name)
        }
        _ => false,
    }
}

/// True if `test` checks that `name` is undefined (so the else/alternate branch is guarded).
fn expr_guards_undefined(test: &Expression<'_>, name: &str) -> bool {
    match test.without_parentheses() {
        Expression::BinaryExpression(b) => {
            let (typeof_side, str_side) = if is_typeof_of(&b.left, name) {
                (true, string_lit(&b.right))
            } else if is_typeof_of(&b.right, name) {
                (true, string_lit(&b.left))
            } else {
                (false, None)
            };
            typeof_side
                && matches!(
                    b.operator,
                    BinaryOperator::StrictEquality | BinaryOperator::Equality
                )
                && str_side == Some("undefined")
        }
        _ => false,
    }
}
