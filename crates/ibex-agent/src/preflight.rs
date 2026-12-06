//! Single-parse Oxc static capability manifest extraction, runtime attenuation policy,
//! and three-valued zero-drift pre-flight diagnostics (`LLP 0016.003 §2.1–2.2`).
//!
//! Runs strictly inside `crates/ibex-agent` (`ibex-compile` stays tool-agnostic).
//!
//! @ref LLP 0016.003#21-transitive-static-capability-manifest--runtime-attenuation-cratesibex-agentsrcpreflightrs — StaticCapabilityManifest & TurnGrantPolicy
//! @ref LLP 0016.003#22-honest-three-valued-pre-flight-diagnostics--runtime-output_schema-validation-preflightrs-toolsrs — three-valued pre-flight diagnostics

use crate::hints::{absent_global_hint, closest_tool_name};
use crate::json::{JsonValue, PreflightValue, SchemaCheckVerdict, validate_json_schema_tri};
use crate::tools::{EffectClass, ToolMeta};
use crate::web_core::WebCoreProfile;
use crate::workspace::AgentWorkspace;
use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

/// Static capability manifest computed across the entry snippet and its transitively imported
/// workspace modules.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StaticCapabilityManifest {
    /// Static `tools.<name>` / `tools.<ns>.<op>` paths referenced.
    pub tools: BTreeSet<String>,
    /// Maximum [`EffectClass`] among statically matched registered tools (informational).
    pub max_effect: Option<EffectClass>,
    /// `true` if `tools` or `globalThis` escapes via aliasing, computed access, destructuring,
    /// or references to persisted session bindings that may hold captured closures.
    pub open: bool,
    /// Reasons `open` was set (helpful for audit/approval UIs).
    pub open_reasons: Vec<String>,
}

impl StaticCapabilityManifest {
    pub fn merge(&mut self, other: StaticCapabilityManifest) {
        self.tools.extend(other.tools);
        if let Some(eff) = other.max_effect {
            self.max_effect = Some(match self.max_effect {
                Some(cur) => max_effect_class(cur, eff),
                None => eff,
            });
        }
        if other.open {
            self.open = true;
            for r in other.open_reasons {
                if !self.open_reasons.contains(&r) {
                    self.open_reasons.push(r);
                }
            }
        }
    }
}

fn effect_rank(e: EffectClass) -> u8 {
    match e {
        EffectClass::Pure => 0,
        EffectClass::Read => 1,
        EffectClass::Idempotent => 2,
        EffectClass::Effect => 3,
    }
}

fn max_effect_class(a: EffectClass, b: EffectClass) -> EffectClass {
    if effect_rank(a) >= effect_rank(b) { a } else { b }
}

/// Per-turn runtime capability attenuation policy enforced inside `ToolRegistry::make_callback`
/// via `ToolRuntimeState.allowed_tools` (throwing authentic `FLAG_CAP_DENIED`, never revoking
/// prelude `CapSlot`s).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum TurnGrantPolicy {
    /// Allow all registered tools granted to the session.
    #[default]
    All,
    /// Attenuate the turn strictly to the explicitly named host set of tools.
    Only(BTreeSet<String>),
    /// Attenuate the turn strictly to the tools statically declared in the turn's manifest.
    /// When `reject_open == true`, turns with `manifest.open == true` are rejected before execution.
    Manifest { reject_open: bool },
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum PreflightSeverity {
    Warning,
    Error,
}

impl PreflightSeverity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Warning => "warning",
            Self::Error => "error",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreflightDiagnostic {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub severity: PreflightSeverity,
    pub code: String,
    pub message: String,
    pub hint: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct PreflightReport {
    pub manifest: StaticCapabilityManifest,
    pub diagnostics: Vec<PreflightDiagnostic>,
}

impl PreflightReport {
    pub fn blocking_errors(&self, strict: bool) -> Vec<&PreflightDiagnostic> {
        self.diagnostics
            .iter()
            .filter(|d| d.severity == PreflightSeverity::Error || (strict && d.code != "W_MISSING_AWAIT"))
            .collect()
    }

    pub fn first_hint(&self) -> Option<String> {
        self.diagnostics.iter().find_map(|d| d.hint.clone())
    }
}

/// Analyze an already-parsed Oxc `Program` + `Semantic` for capability manifest + pre-flight
/// diagnostics, using `line_offset` so wrapped entry snippets report exact user 1-based `(line, col)`.
#[allow(clippy::too_many_arguments)]
pub fn analyze_parsed_program<'a>(
    source: &str,
    filename: &str,
    line_offset: i32,
    program: &'a Program<'a>,
    semantic: &Semantic<'a>,
    metas: &[ToolMeta],
    visible_filter: Option<&BTreeSet<String>>,
    persisted_bindings: &BTreeSet<String>,
    web_core: &WebCoreProfile,
) -> PreflightReport {
    let mut ctx = PreflightCtx {
        line_starts: build_line_starts(source),
        source,
        filename,
        line_offset,
        semantic,
        metas,
        visible_filter,
        persisted_bindings,
        web_core,
        manifest: StaticCapabilityManifest::default(),
        diagnostics: Vec::new(),
        reported: BTreeSet::new(),
    };
    let _ = program;
    ctx.walk_nodes();
    PreflightReport {
        manifest: ctx.manifest,
        diagnostics: ctx.diagnostics,
    }
}

/// Analyze transitively imported [`AgentWorkspace`] modules and merge their manifests and
/// pre-flight diagnostics into `entry_report`.
#[allow(clippy::too_many_arguments)]
pub fn analyze_workspace_imports(
    entry_report: &mut PreflightReport,
    resolved_paths: &[String],
    workspace: &AgentWorkspace,
    metas: &[ToolMeta],
    visible_filter: Option<&BTreeSet<String>>,
    web_core: &WebCoreProfile,
) {
    let empty_persisted = BTreeSet::new();
    for path in resolved_paths {
        let Some(m) = workspace.get(path) else {
            entry_report.manifest.open = true;
            entry_report
                .manifest
                .open_reasons
                .push(format!("workspace module '{path}' missing during static preflight"));
            continue;
        };
        if ibex_compile::limits::check_source_limits(
            &m.source,
            path,
            &ibex_compile::CompileLimits::default(),
        )
        .is_err()
        {
            entry_report.manifest.open = true;
            entry_report
                .manifest
                .open_reasons
                .push(format!("workspace module '{path}' exceeded static preflight nesting limits"));
            continue;
        }
        let allocator = Allocator::default();
        let st = SourceType::from_path(path)
            .unwrap_or_else(|_| SourceType::mjs())
            .with_module(true);
        let parsed = Parser::new(&allocator, &m.source, st).parse();
        if !parsed.diagnostics.is_empty() {
            entry_report.manifest.open = true;
            entry_report
                .manifest
                .open_reasons
                .push(format!("workspace module '{path}' failed static preflight parse"));
            continue;
        }
        let built = SemanticBuilder::new()
            .with_build_nodes(true)
            .build(&parsed.program);
        let sub = analyze_parsed_program(
            &m.source,
            path,
            0,
            &parsed.program,
            &built.semantic,
            metas,
            visible_filter,
            &empty_persisted,
            web_core,
        );
        entry_report.manifest.merge(sub.manifest);
        entry_report.diagnostics.extend(sub.diagnostics);
    }
}

struct PreflightCtx<'a, 's> {
    source: &'s str,
    line_starts: Vec<u32>,
    filename: &'s str,
    line_offset: i32,
    semantic: &'s Semantic<'a>,
    metas: &'s [ToolMeta],
    visible_filter: Option<&'s BTreeSet<String>>,
    persisted_bindings: &'s BTreeSet<String>,
    web_core: &'s WebCoreProfile,
    manifest: StaticCapabilityManifest,
    diagnostics: Vec<PreflightDiagnostic>,
    reported: BTreeSet<(u32, String)>,
}

impl<'a> PreflightCtx<'a, '_> {
    fn line_col(&self, offset: u32) -> (u32, u32) {
        let clamped = (offset as usize).min(self.source.len()) as u32;
        let line_idx = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts[line_idx] as usize;
        let col_slice = self.source.get(line_start..clamped as usize).unwrap_or("");
        let col = col_slice.encode_utf16().count() as u32 + 1;
        let raw_line = line_idx as u32 + 1;
        let line = if self.line_offset != 0 {
            (raw_line as i64 - self.line_offset as i64).max(1) as u32
        } else {
            raw_line
        };
        (line, col)
    }

    fn is_unbound(&self, id: &IdentifierReference<'a>) -> bool {
        id.reference_id
            .get()
            .and_then(|r| self.semantic.scoping().get_reference(r).symbol_id())
            .is_none()
    }

    fn mark_open(&mut self, reason: impl Into<String>) {
        self.manifest.open = true;
        let r = reason.into();
        if !self.manifest.open_reasons.contains(&r) {
            self.manifest.open_reasons.push(r);
        }
    }

    fn push_diag(
        &mut self,
        span: Span,
        severity: PreflightSeverity,
        code: &str,
        message: String,
        hint: Option<String>,
    ) {
        if !self.reported.insert((span.start, code.to_owned())) {
            return;
        }
        let (line, col) = self.line_col(span.start);
        self.diagnostics.push(PreflightDiagnostic {
            file: self.filename.to_owned(),
            line,
            col,
            severity,
            code: code.to_owned(),
            message,
            hint,
        });
    }

    fn find_meta(&self, name: &str) -> Option<&ToolMeta> {
        self.metas.iter().find(|m| {
            m.name == name
                && self
                    .visible_filter
                    .is_none_or(|allowed| allowed.contains(&m.name))
        })
    }

    fn is_namespace_prefix(&self, prefix: &str) -> bool {
        let dot = format!("{prefix}.");
        self.metas.iter().any(|m| {
            m.name.starts_with(&dot)
                && self
                    .visible_filter
                    .is_none_or(|allowed| allowed.contains(&m.name))
        })
    }

    fn walk_nodes(&mut self) {
        let nodes = self.semantic.nodes();
        for node in nodes.iter() {
            match node.kind() {
                AstKind::IdentifierReference(id) if self.is_unbound(id) => {
                    let name = id.name.as_str();
                    if name == "tools" || name == "globalThis" {
                        self.inspect_root_usage(node.id(), name);
                    } else if self.persisted_bindings.contains(name) {
                        // A persisted session binding may hold an earlier closure or tool alias.
                        self.mark_open(format!("references persisted session binding '{name}'"));
                    } else if let Some(hint) =
                        absent_global_hint(name, self.metas, self.visible_filter, self.web_core)
                        && !self.is_typeof_operand(node.id())
                    {
                        self.push_diag(
                            id.span,
                            PreflightSeverity::Warning,
                            "W_ABSENT_GLOBAL",
                            format!("'{name}' is not defined in this ibex3 sandbox"),
                            Some(hint),
                        );
                    }
                }
                AstKind::CallExpression(call) => {
                    self.inspect_call(node.id(), call);
                }
                _ => {}
            }
        }
    }

    fn is_typeof_operand(&self, node_id: NodeId) -> bool {
        matches!(
            self.semantic.nodes().parent_kind(node_id),
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Typeof
        )
    }

    fn parent_node(&self, cur: NodeId) -> Option<NodeId> {
        let pid = self.semantic.nodes().parent_id(cur);
        (pid != cur).then_some(pid)
    }

    fn is_guarded_or_optional(&self, start_id: NodeId, call_optional: bool) -> bool {
        if call_optional {
            return true;
        }
        let nodes = self.semantic.nodes();
        let mut cur = start_id;
        while let Some(pid) = self.parent_node(cur) {
            match nodes.kind(pid) {
                AstKind::ChainExpression(_)
                | AstKind::TryStatement(_)
                | AstKind::IfStatement(_)
                | AstKind::ConditionalExpression(_)
                | AstKind::LogicalExpression(_) => return true,
                AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => {
                    // Only ignore our exact outer/inner wrapper arrows (`export default (...) =>
                    // { return (async () => { ... })(); }`), skipping intermediate parentheses,
                    // NOT user callbacks passed as arguments (e.g. `arr.map(() => tools.bad())`)!
                    let mut gp_opt = self.parent_node(pid);
                    while let Some(gp) = gp_opt
                        && matches!(nodes.kind(gp), AstKind::ParenthesizedExpression(_))
                    {
                        gp_opt = self.parent_node(gp);
                    }
                    let is_wrapper = gp_opt.is_some_and(|gp| match nodes.kind(gp) {
                        AstKind::ExportDefaultDeclaration(_) => true,
                        AstKind::CallExpression(call) => {
                            call.callee.span().contains_inclusive(nodes.kind(pid).span())
                                && self.parent_node(gp).is_some_and(|ggp| {
                                    matches!(nodes.kind(ggp), AstKind::ReturnStatement(_))
                                        && self
                                            .parent_node(ggp)
                                            .and_then(|b| self.parent_node(b))
                                            .and_then(|ow| self.parent_node(ow))
                                            .is_some_and(|ed| {
                                                matches!(
                                                    nodes.kind(ed),
                                                    AstKind::ExportDefaultDeclaration(_)
                                                )
                                            })
                                })
                        }
                        _ => false,
                    });
                    if is_wrapper {
                        cur = pid;
                        continue;
                    }
                    return true;
                }
                _ => cur = pid,
            }
        }
        false
    }

    /// Walk upward from an unbound `tools` or `globalThis` identifier to detect static paths vs escapes.
    fn inspect_root_usage(&mut self, id_node: NodeId, root_name: &str) {
        let nodes = self.semantic.nodes();
        let mut cur = id_node;
        let mut segments: Vec<String> = Vec::new();
        let mut saw_tools = root_name == "tools";

        while let Some(pid) = self.parent_node(cur) {
            match nodes.kind(pid) {
                AstKind::ParenthesizedExpression(_)
                | AstKind::ChainExpression(_)
                | AstKind::TSNonNullExpression(_)
                | AstKind::TSAsExpression(_)
                | AstKind::TSTypeAssertion(_)
                | AstKind::TSSatisfiesExpression(_) => {
                    cur = pid;
                }
                AstKind::StaticMemberExpression(m) => {
                    if m.object.span().contains_inclusive(nodes.kind(cur).span()) {
                        let prop = m.property.name.as_str();
                        if !saw_tools {
                            if prop == "tools" {
                                saw_tools = true;
                                cur = pid;
                                continue;
                            } else if prop == "globalThis" {
                                // `globalThis.globalThis.tools.*` keeps walking through globalThis!
                                cur = pid;
                                continue;
                            } else {
                                // Accessing `globalThis.Math` etc. does not touch `tools`.
                                return;
                            }
                        }
                        // Treat `.call`/`.apply`/`.bind` on a known leaf tool as referencing that tool.
                        if matches!(prop, "call" | "apply" | "bind") && !segments.is_empty() {
                            let leaf = segments.join(".");
                            if self.find_meta(&leaf).is_some() {
                                self.record_tool_path(&leaf);
                                return;
                            }
                        }
                        segments.push(prop.to_owned());
                        cur = pid;
                    } else {
                        break;
                    }
                }
                AstKind::ComputedMemberExpression(m) => {
                    if m.object.span().contains_inclusive(nodes.kind(cur).span()) {
                        if let Expression::StringLiteral(lit) = m.expression.without_parentheses() {
                            let prop = lit.value.display().to_string();
                            if !saw_tools {
                                if prop == "tools" {
                                    saw_tools = true;
                                    // Using `globalThis["tools"]` is dynamic-style; mark open if
                                    // chained further or not directly calling a known tool.
                                    self.mark_open("computed access on globalThis[\"tools\"]");
                                    cur = pid;
                                    continue;
                                } else if prop == "globalThis" {
                                    // `globalThis["globalThis"].tools.*` keeps walking through globalThis!
                                    cur = pid;
                                    continue;
                                } else {
                                    return;
                                }
                            }
                            segments.push(prop);
                            cur = pid;
                        } else {
                            self.mark_open(format!("computed access on {root_name}[expr]"));
                            return;
                        }
                    } else {
                        break;
                    }
                }
                AstKind::CallExpression(call) => {
                    if saw_tools
                        && call.callee.span().contains_inclusive(nodes.kind(cur).span())
                        && !segments.is_empty()
                    {
                        let path = segments.join(".");
                        if path != "$describe" {
                            self.record_tool_path(&path);
                        }
                        return;
                    }
                    if saw_tools {
                        if !segments.is_empty() {
                            let path = segments.join(".");
                            if self.find_meta(&path).is_some() {
                                self.record_tool_path(&path);
                            }
                        }
                        self.mark_open("tools passed as call argument or invoked directly");
                    } else {
                        self.mark_open("globalThis escaped as call argument");
                    }
                    return;
                }
                AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Typeof => {
                    // `typeof tools.foo` is a safe feature probe.
                    return;
                }
                _ => break,
            }
        }

        // Reached non-call parent: deny-by-default for any escaped bare `globalThis` or `tools`!
        if !saw_tools {
            // Any bare `globalThis` reference not consumed directly by a non-tools static member
            // read or `typeof` could escape via comma/ternary/logical/IIFE/for-in/default param!
            self.mark_open("globalThis escaped by value or non-static expression");
            return;
        }
        if segments.is_empty() {
            self.mark_open("tools namespace escaped by value or destructuring");
            return;
        }
        let path = segments.join(".");
        if path == "$describe" {
            return;
        }
        if self.is_namespace_prefix(&path) {
            self.mark_open(format!("tool namespace 'tools.{path}' escaped without call"));
        } else if self.find_meta(&path).is_some() {
            // Referencing a tool function by value (e.g. `rows.map(tools.x)`): record it in manifest!
            self.record_tool_path(&path);
        }
    }

    fn record_tool_path(&mut self, path: &str) {
        self.manifest.tools.insert(path.to_owned());
        if let Some(meta) = self.find_meta(path) {
            self.manifest.max_effect = Some(match self.manifest.max_effect {
                Some(cur) => max_effect_class(cur, meta.effect),
                None => meta.effect,
            });
        }
    }

    /// Extract static `tools.<a.b>` path from a call callee expression if root is unbound `tools`
    /// or `globalThis.tools`.
    fn extract_static_tool_callee(&self, expr: &Expression<'a>) -> Option<String> {
        let mut parts: Vec<String> = Vec::new();
        let mut cur = expr.without_parentheses();
        loop {
            match cur {
                Expression::StaticMemberExpression(m) => {
                    parts.push(m.property.name.to_string());
                    cur = m.object.without_parentheses();
                }
                Expression::ComputedMemberExpression(m) => {
                    if let Expression::StringLiteral(lit) = m.expression.without_parentheses() {
                        parts.push(lit.value.display().to_string());
                        cur = m.object.without_parentheses();
                    } else {
                        return None;
                    }
                }
                Expression::Identifier(id) if self.is_unbound(id) => {
                    if id.name == "tools" {
                        if parts.is_empty() {
                            return None;
                        }
                        parts.reverse();
                        return Some(parts.join("."));
                    }
                    if id.name == "globalThis" {
                        parts.reverse();
                        if parts.first().map(String::as_str) == Some("tools") && parts.len() >= 2 {
                            return Some(parts[1..].join("."));
                        }
                        return None;
                    }
                    return None;
                }
                _ => return None,
            }
        }
    }

    fn inspect_call(&mut self, call_node_id: NodeId, call: &CallExpression<'a>) {
        let Some(tool_name) = self.extract_static_tool_callee(&call.callee) else {
            return;
        };
        if tool_name == "$describe" {
            return;
        }
        let guarded = self.is_guarded_or_optional(call_node_id, call.optional);
        let sev = if guarded {
            PreflightSeverity::Warning
        } else {
            PreflightSeverity::Error
        };

        let Some(meta) = self.find_meta(&tool_name).cloned() else {
            let suggestion = closest_tool_name(&tool_name, self.metas, self.visible_filter, 2);
            let hint = suggestion.map(|s| format!("did you mean 'tools.{s}'?"));
            let msg = match &hint {
                Some(h) => format!("unknown tool 'tools.{tool_name}'; {h}"),
                None => format!("unknown tool 'tools.{tool_name}'"),
            };
            self.push_diag(call.span, sev, "E_UNKNOWN_TOOL", msg, hint);
            return;
        };

        // 1. Arity check (tools take at most 1 argument object).
        if call.arguments.len() > 1 {
            self.push_diag(
                call.span,
                sev,
                "E_TOOL_ARITY",
                format!(
                    "tools.{} accepts at most 1 argument object, got {}",
                    meta.name,
                    call.arguments.len()
                ),
                Some(format!("pass a single object argument to tools.{}", meta.name)),
            );
        }

        // 2. Three-valued schema check on static literal argument.
        let arg_val = match call.arguments.first() {
            None => {
                if meta.input_schema.get("type").and_then(JsonValue::as_str) == Some("object") {
                    PreflightValue::Known(JsonValue::Object(BTreeMap::new()))
                } else {
                    PreflightValue::Known(JsonValue::Null)
                }
            }
            Some(Argument::SpreadElement(_)) => PreflightValue::Unknown,
            Some(arg) => arg
                .as_expression()
                .map(expr_to_preflight_value)
                .unwrap_or(PreflightValue::Unknown),
        };
        if let SchemaCheckVerdict::Invalid(reason) =
            validate_json_schema_tri(&meta.input_schema, &arg_val)
        {
            self.push_diag(
                call.span,
                sev,
                "E_TOOL_SCHEMA",
                format!("tools.{}: {reason}", meta.name),
                Some(format!("inspect signature via `tools.$describe(\"{}\")`", meta.name)),
            );
        }

        // 3. Advisory forgotten-`await` check on `is_async` tools.
        if meta.is_async
            && let Some(pid) = self.parent_node(call_node_id)
        {
            let missing_await = match self.semantic.nodes().kind(pid) {
                AstKind::StaticMemberExpression(m) => {
                    let p = m.property.name.as_str();
                    !matches!(p, "then" | "catch" | "finally")
                        && m.object.span().contains_inclusive(call.span)
                }
                AstKind::BinaryExpression(_) | AstKind::TemplateLiteral(_) => true,
                _ => false,
            };
            if missing_await {
                self.push_diag(
                    call.span,
                    PreflightSeverity::Warning,
                    "W_MISSING_AWAIT",
                    format!(
                        "tools.{} is async and returns a Promise; accessing its result directly without `await`",
                        meta.name
                    ),
                    Some(format!("did you forget `await tools.{}(...)`?", meta.name)),
                );
            }
        }
    }
}

fn expr_to_preflight_value(expr: &Expression<'_>) -> PreflightValue {
    match expr.without_parentheses() {
        Expression::NullLiteral(_) => PreflightValue::Known(JsonValue::Null),
        Expression::BooleanLiteral(b) => PreflightValue::Known(JsonValue::Bool(b.value)),
        Expression::NumericLiteral(n) => {
            if n.value.is_finite() {
                PreflightValue::Known(JsonValue::Number(n.value))
            } else {
                PreflightValue::Known(JsonValue::Null)
            }
        }
        Expression::StringLiteral(s) => {
            PreflightValue::Known(JsonValue::String(s.value.display().to_string()))
        }
        Expression::UnaryExpression(u) => match (u.operator, u.argument.without_parentheses()) {
            (UnaryOperator::UnaryNegation, Expression::NumericLiteral(n)) => {
                PreflightValue::Known(JsonValue::Number(-n.value))
            }
            (UnaryOperator::UnaryPlus, Expression::NumericLiteral(n)) => {
                PreflightValue::Known(JsonValue::Number(n.value))
            }
            _ => PreflightValue::Unknown,
        },
        Expression::Identifier(id) if id.name == "NaN" || id.name == "Infinity" => {
            PreflightValue::Known(JsonValue::Null)
        }
        Expression::ArrayExpression(arr) => {
            let mut items = Vec::with_capacity(arr.elements.len());
            let mut all_known = true;
            for el in &arr.elements {
                match el {
                    ArrayExpressionElement::SpreadElement(_) => return PreflightValue::Unknown,
                    ArrayExpressionElement::Elision(_) => {
                        items.push(PreflightValue::Known(JsonValue::Null));
                    }
                    _ => {
                        let pv = el
                            .as_expression()
                            .map(expr_to_preflight_value)
                            .unwrap_or(PreflightValue::Unknown);
                        if !matches!(pv, PreflightValue::Known(_)) {
                            all_known = false;
                        }
                        items.push(pv);
                    }
                }
            }
            if all_known {
                let vals = items
                    .into_iter()
                    .filter_map(|p| match p {
                        PreflightValue::Known(j) => Some(j),
                        _ => None,
                    })
                    .collect();
                PreflightValue::Known(JsonValue::Array(vals))
            } else {
                PreflightValue::PartialArray(items)
            }
        }
        Expression::ObjectExpression(obj) => {
            let mut fields = BTreeMap::new();
            let mut has_spread = false;
            let mut all_known = true;
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::SpreadProperty(_) => {
                        has_spread = true;
                        all_known = false;
                    }
                    ObjectPropertyKind::ObjectProperty(p) => {
                        if p.computed || p.kind != PropertyKind::Init {
                            has_spread = true;
                            all_known = false;
                            continue;
                        }
                        let Some(key_name) = p.key.static_name() else {
                            has_spread = true;
                            all_known = false;
                            continue;
                        };
                        let key_str = key_name.display().to_string();
                        if key_str == "__proto__" {
                            continue;
                        }
                        // `undefined` properties are omitted by `js_to_json`.
                        if matches!(
                            p.value.without_parentheses(),
                            Expression::Identifier(id) if id.name == "undefined"
                        ) {
                            fields.remove(key_str.as_str());
                            continue;
                        }
                        let pv = expr_to_preflight_value(&p.value);
                        if !matches!(pv, PreflightValue::Known(_)) {
                            all_known = false;
                        }
                        fields.insert(key_str, pv);
                    }
                }
            }
            if !has_spread && all_known {
                let map = fields
                    .into_iter()
                    .filter_map(|(k, v)| match v {
                        PreflightValue::Known(j) => Some((k, j)),
                        _ => None,
                    })
                    .collect();
                PreflightValue::Known(JsonValue::Object(map))
            } else {
                PreflightValue::PartialObject { fields, has_spread }
            }
        }
        _ => PreflightValue::Unknown,
    }
}

fn build_line_starts(source: &str) -> Vec<u32> {
    let mut starts = vec![0u32];
    for (idx, b) in source.bytes().enumerate() {
        if b == b'\n' {
            starts.push((idx + 1) as u32);
        }
    }
    starts
}
