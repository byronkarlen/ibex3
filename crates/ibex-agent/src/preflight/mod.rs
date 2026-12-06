//! Single-parse Oxc static capability manifest extraction, runtime attenuation policy,
//! and zero-false-positive three-valued pre-flight diagnostics (`LLP 0016.003`, `LLP 0017.002`).
//!
//! Runs strictly inside `crates/ibex-agent` (`ibex-compile` stays tool-agnostic).
//!
//! @ref LLP 0016.003#21-transitive-static-capability-manifest--runtime-attenuation-cratesibex-agentsrcpreflightrs — StaticCapabilityManifest & TurnGrantPolicy
//! @ref LLP 0017.002#21-live-realm-anchored-unbound-value-identifier-check-preflight-sessioninspectrs — live-realm unbound value-identifier check
//! @ref LLP 0017.002#22-sound-non-escaping-1-hop-const-propagation-outputschema-member-checks--asyncfloating-warnings — sound 1-hop const, outputSchema, floating call & async checks

mod checks;

use crate::hints::{absent_global_hint, closest_tool_name, levenshtein};
use crate::json::{JsonValue, PreflightValue, SchemaCheckVerdict, validate_json_schema_tri};
use crate::tools::{EffectClass, ToolMeta};
use crate::web_core::{LivePreludeModuleMeta, WebCoreProfile};
use crate::workspace::AgentWorkspace;
use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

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
            .filter(|d| {
                d.severity == PreflightSeverity::Error
                    || (strict && !matches!(d.code.as_str(), "W_MISSING_AWAIT" | "W_FLOATING_TOOL_CALL"))
            })
            .collect()
    }

    pub fn first_hint(&self) -> Option<String> {
        self.diagnostics.iter().find_map(|d| d.hint.clone())
    }
}

/// Live realm + workspace environment anchored into static pre-flight (`LLP 0017.002`).
pub struct PreflightEnv<'a> {
    pub metas: &'a [ToolMeta],
    pub visible_filter: Option<&'a BTreeSet<String>>,
    pub persisted_bindings: &'a BTreeSet<String>,
    pub web_core: &'a WebCoreProfile,
    pub global_env_names: &'a BTreeSet<String>,
    pub freeze_global_this: bool,
    pub live_preludes: &'a [LivePreludeModuleMeta],
    pub workspace: &'a AgentWorkspace,
    pub importer_id: Option<&'a str>,
    /// Span of the trailing expression statement in an entry snippet (excluded from `W_FLOATING_TOOL_CALL`
    /// because the snippet compiler auto-returns it!).
    pub trailing_expr_stmt_span: Option<Span>,
}

/// Analyze an already-parsed Oxc `Program` + `Semantic` for capability manifest + pre-flight
/// diagnostics, using `line_offset` so wrapped entry snippets report exact user 1-based `(line, col)`.
pub fn analyze_parsed_program<'a>(
    source: &str,
    filename: &str,
    line_offset: i32,
    program: &'a Program<'a>,
    semantic: &Semantic<'a>,
    env: &PreflightEnv<'_>,
) -> PreflightReport {
    let mut ctx = PreflightCtx {
        line_starts: build_line_starts(source),
        source,
        filename,
        line_offset,
        semantic,
        metas: env.metas,
        visible_filter: env.visible_filter,
        persisted_bindings: env.persisted_bindings,
        web_core: env.web_core,
        global_env_names: env.global_env_names,
        freeze_global_this: env.freeze_global_this,
        live_preludes: env.live_preludes,
        workspace: env.workspace,
        importer_id: env.importer_id,
        trailing_expr_stmt_span: env.trailing_expr_stmt_span,
        safe_const_values: HashMap::new(),
        output_schema_bindings: HashMap::new(),
        async_fn_symbols: HashSet::new(),
        unawaited_promise_symbols: HashMap::new(),
        manifest: StaticCapabilityManifest::default(),
        diagnostics: Vec::new(),
        reported: BTreeSet::new(),
        cached_candidates: None,
        suggestions_remaining: 16,
    };
    ctx.collect_symbol_facts(program);
    ctx.walk_nodes();
    PreflightReport {
        manifest: ctx.manifest,
        diagnostics: ctx.diagnostics,
    }
}

/// Analyze transitively imported [`AgentWorkspace`] modules and merge their manifests and
/// pre-flight diagnostics into `entry_report`.
pub fn analyze_workspace_imports(
    entry_report: &mut PreflightReport,
    resolved_paths: &[String],
    env: &PreflightEnv<'_>,
) {
    let empty_persisted = BTreeSet::new();
    for path in resolved_paths {
        let Some(m) = env.workspace.get(path) else {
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
        let sub_env = PreflightEnv {
            metas: env.metas,
            visible_filter: env.visible_filter,
            persisted_bindings: &empty_persisted,
            web_core: env.web_core,
            global_env_names: env.global_env_names,
            freeze_global_this: env.freeze_global_this,
            live_preludes: env.live_preludes,
            workspace: env.workspace,
            importer_id: Some(path.as_str()),
            trailing_expr_stmt_span: None,
        };
        let sub = analyze_parsed_program(
            &m.source,
            path,
            0,
            &parsed.program,
            &built.semantic,
            &sub_env,
        );
        entry_report.manifest.merge(sub.manifest);
        entry_report.diagnostics.extend(sub.diagnostics);
    }
}

pub(crate) struct OutputSchemaBinding {
    pub tool_name: String,
    pub allowed_props: BTreeSet<String>,
}

pub(crate) struct PreflightCtx<'a, 's> {
    pub(crate) source: &'s str,
    pub(crate) line_starts: Vec<u32>,
    pub(crate) filename: &'s str,
    pub(crate) line_offset: i32,
    pub(crate) semantic: &'s Semantic<'a>,
    pub(crate) metas: &'s [ToolMeta],
    pub(crate) visible_filter: Option<&'s BTreeSet<String>>,
    pub(crate) persisted_bindings: &'s BTreeSet<String>,
    pub(crate) web_core: &'s WebCoreProfile,
    pub(crate) global_env_names: &'s BTreeSet<String>,
    pub(crate) freeze_global_this: bool,
    pub(crate) live_preludes: &'s [LivePreludeModuleMeta],
    pub(crate) workspace: &'s AgentWorkspace,
    pub(crate) importer_id: Option<&'s str>,
    pub(crate) trailing_expr_stmt_span: Option<Span>,
    pub(crate) safe_const_values: HashMap<SymbolId, PreflightValue>,
    pub(crate) output_schema_bindings: HashMap<SymbolId, OutputSchemaBinding>,
    pub(crate) async_fn_symbols: HashSet<SymbolId>,
    pub(crate) unawaited_promise_symbols: HashMap<SymbolId, String>,
    pub(crate) manifest: StaticCapabilityManifest,
    pub(crate) diagnostics: Vec<PreflightDiagnostic>,
    pub(crate) reported: BTreeSet<(u32, String)>,
    pub(crate) cached_candidates: Option<Vec<String>>,
    pub(crate) suggestions_remaining: usize,
}

impl<'a> PreflightCtx<'a, '_> {
    pub(crate) fn line_col(&self, offset: u32) -> (u32, u32) {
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

    pub(crate) fn is_unbound(&self, id: &IdentifierReference<'a>) -> bool {
        id.reference_id
            .get()
            .and_then(|r| self.semantic.scoping().get_reference(r).symbol_id())
            .is_none()
    }

    pub(crate) fn is_unbound_value_ref(&self, id: &IdentifierReference<'a>) -> bool {
        let Some(ref_id) = id.reference_id.get() else {
            return false;
        };
        let r = self.semantic.scoping().get_reference(ref_id);
        if r.symbol_id().is_some() {
            return false;
        }
        let flags = r.flags();
        flags.is_value() && !flags.is_value_as_type()
    }

    pub(crate) fn mark_open(&mut self, reason: impl Into<String>) {
        self.manifest.open = true;
        let r = reason.into();
        if !self.manifest.open_reasons.contains(&r) {
            self.manifest.open_reasons.push(r);
        }
    }

    pub(crate) fn push_diag(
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

    pub(crate) fn find_meta(&self, name: &str) -> Option<&ToolMeta> {
        self.metas.iter().find(|m| {
            m.name == name
                && self
                    .visible_filter
                    .is_none_or(|allowed| allowed.contains(&m.name))
        })
    }

    pub(crate) fn is_namespace_prefix(&self, prefix: &str) -> bool {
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
                AstKind::IdentifierReference(id) => {
                    if self.is_unbound_value_ref(id) {
                        let name = id.name.as_str();
                        if name == "tools" || name == "globalThis" {
                            self.inspect_root_usage(node.id(), name);
                        } else if name == "prelude" {
                            self.inspect_prelude_usage(node.id(), id.span);
                        } else if self.persisted_bindings.contains(name) {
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
                        } else {
                            self.inspect_unbound_value_ident(node.id(), id);
                        }
                    } else if let Some(ref_id) = id.reference_id.get()
                        && let Some(sym_id) = self.semantic.scoping().get_reference(ref_id).symbol_id()
                    {
                        self.inspect_bound_symbol_read(node.id(), id, sym_id);
                    }
                }
                AstKind::CallExpression(call) => {
                    self.inspect_call(node.id(), call);
                    self.inspect_async_local_call(node.id(), call);
                }
                _ => {}
            }
        }
    }

    pub(crate) fn is_typeof_operand(&self, node_id: NodeId) -> bool {
        let nodes = self.semantic.nodes();
        let mut cur = node_id;
        while let Some(pid) = self.parent_node(cur) {
            match nodes.kind(pid) {
                AstKind::ParenthesizedExpression(_) => cur = pid,
                AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Typeof => return true,
                _ => return false,
            }
        }
        false
    }

    pub(crate) fn parent_node(&self, cur: NodeId) -> Option<NodeId> {
        let pid = self.semantic.nodes().parent_id(cur);
        (pid != cur).then_some(pid)
    }

    pub(crate) fn is_inside_regular_function(&self, start_id: NodeId) -> bool {
        let nodes = self.semantic.nodes();
        let mut cur = start_id;
        while let Some(pid) = self.parent_node(cur) {
            if matches!(nodes.kind(pid), AstKind::Function(_)) {
                return true;
            }
            cur = pid;
        }
        false
    }

    pub(crate) fn is_guarded_or_optional(&self, start_id: NodeId, call_optional: bool) -> bool {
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
                                cur = pid;
                                continue;
                            } else {
                                return;
                            }
                        }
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
                    return;
                }
                _ => break,
            }
        }

        if !saw_tools {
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

    pub(crate) fn extract_static_tool_callee(&self, expr: &Expression<'a>) -> Option<String> {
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

        // 2. Three-valued schema check on static literal OR sound non-escaping 1-hop const!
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
                .map(|e| self.resolve_arg_preflight_value(e))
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

        // 3. Advisory forgotten-`await` AND floating bare statement checks on `is_async` tools.
        if meta.is_async {
            self.check_async_tool_usage(call_node_id, call, &meta.name);
        }
    }
}

pub(crate) fn closest_name<'a>(
    needle: &str,
    candidates: impl IntoIterator<Item = &'a str>,
    max_dist: usize,
) -> Option<String> {
    let mut best: Option<(usize, &str)> = None;
    let needle_len = needle.len();
    for cand in candidates {
        if cand == needle || cand.starts_with("__ibex$") {
            continue;
        }
        if needle_len.abs_diff(cand.len()) > max_dist * 4 {
            continue;
        }
        let d = levenshtein(needle, cand);
        if d <= max_dist && best.is_none_or(|(bd, _)| d < bd) {
            best = Some((d, cand));
            if d == 1 {
                break;
            }
        }
    }
    best.map(|(_, s)| s.to_owned())
}

fn is_unshadowed_ident(id: &IdentifierReference<'_>, semantic: &Semantic<'_>) -> bool {
    id.reference_id
        .get()
        .and_then(|r| semantic.scoping().get_reference(r).symbol_id())
        .is_none()
}

pub(crate) fn expr_to_preflight_value(
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
) -> PreflightValue {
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
        Expression::Identifier(id)
            if (id.name == "NaN" || id.name == "Infinity") && is_unshadowed_ident(id, semantic) =>
        {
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
                            .map(|e| expr_to_preflight_value(e, semantic))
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
                        if matches!(
                            p.value.without_parentheses(),
                            Expression::Identifier(id)
                                if id.name == "undefined" && is_unshadowed_ident(id, semantic)
                        ) {
                            fields.remove(key_str.as_str());
                            continue;
                        }
                        let pv = expr_to_preflight_value(&p.value, semantic);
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
