//! Zero-false-positive pre-flight analyses (`LLP 0017.002 §2.1–2.2`):
//! - Live-realm-anchored `E_UNBOUND_IDENT` (strictly value references, prototype chain aware)
//! - Sound non-escaping 1-hop `const` literal propagation into `tools.*`
//! - `W_UNKNOWN_OUTPUT_PROP` against `ToolMeta.output_schema` (`additionalProperties: false`)
//! - `W_FLOATING_TOOL_CALL` for bare un-awaited async tool expression statements
//! - Narrow local & workspace `async` `W_MISSING_AWAIT`
//! - `E_UNKNOWN_PRELUDE_MEMBER` against live `globalThis.prelude`

use super::*;

const OBJECT_PROTO_PROPS: &[&str] = &[
    "toString",
    "valueOf",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "toLocaleString",
    "constructor",
    "__proto__",
];

const ALWAYS_KNOWN_GLOBALS: &[&str] = &[
    "input",
    "tools",
    "artifacts",
    "prelude",
    "globalThis",
    "undefined",
    "NaN",
    "Infinity",
];

impl<'a> PreflightCtx<'a, '_> {
    /// Pre-pass over the parsed `Program` + `Semantic` collecting:
    /// 1. Sound non-escaping 1-hop `const` literal/object values used strictly as direct `tools.*` args.
    /// 2. `const r = [await] tools.<name>(...)` bindings whose `output_schema` closes properties.
    /// 3. Local `async function` / `const f = async (...) =>` and imported workspace `async` functions.
    /// 4. 1-hop un-awaited `const x = localAsync(...)` bindings (never awaited / passed to `Promise.all`).
    pub(crate) fn collect_symbol_facts(&mut self, program: &'a Program<'a>) {
        // 3a. Imported workspace `async` functions (`LLP 0017.003` -> `LLP 0017.002`).
        for stmt in &program.body {
            if let Statement::ImportDeclaration(imp) = stmt {
                let Some(spec) = imp.source.value.as_str() else {
                    continue;
                };
                let async_exports = self.workspace.async_exports_for(spec, self.importer_id);
                if async_exports.is_empty() {
                    continue;
                }
                if let Some(ref specs) = imp.specifiers {
                    for s in specs {
                        match s {
                            ImportDeclarationSpecifier::ImportSpecifier(is) => {
                                let imp_name = is.imported.name().as_str();
                                if async_exports.iter().any(|n| n == imp_name)
                                    && let Some(sym) = is.local.symbol_id.get()
                                {
                                    self.async_fn_symbols.insert(sym);
                                }
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(id) => {
                                if async_exports.iter().any(|n| n == "default")
                                    && let Some(sym) = id.local.symbol_id.get()
                                {
                                    self.async_fn_symbols.insert(sym);
                                }
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => {}
                        }
                    }
                }
            }
        }

        let nodes = self.semantic.nodes();
        for node in nodes.iter() {
            match node.kind() {
                AstKind::Function(f) if f.r#async && !f.generator => {
                    if let Some(ref id) = f.id
                        && let Some(sym) = id.symbol_id.get()
                    {
                        self.async_fn_symbols.insert(sym);
                    }
                }
                AstKind::VariableDeclaration(decl) if decl.kind == VariableDeclarationKind::Const => {
                    for d in &decl.declarations {
                        let BindingPattern::BindingIdentifier(id) = &d.id else {
                            continue;
                        };
                        let Some(sym) = id.symbol_id.get() else {
                            continue;
                        };
                        let Some(ref init) = d.init else {
                            continue;
                        };
                        let init_expr = init.without_parentheses();

                        // 3b. Local `const f = async (...) => ...` / `async function() {}`
                        match init_expr {
                            Expression::ArrowFunctionExpression(af) if af.r#async => {
                                self.async_fn_symbols.insert(sym);
                                continue;
                            }
                            Expression::FunctionExpression(fe) if fe.r#async && !fe.generator => {
                                self.async_fn_symbols.insert(sym);
                                continue;
                            }
                            _ => {}
                        }

                        // 2. `const r = await tools.<name>(...)` (or sync `tools.<name>(...)`)
                        //    against closed `output_schema` (`additionalProperties: false`).
                        if let Some((tool_name, is_awaited)) = self.extract_tool_init(init_expr)
                            && let Some(meta) = self.find_meta(&tool_name)
                            && (!meta.is_async || is_awaited)
                            && let Some(ref os) = meta.output_schema
                            && let Some(props) = closed_object_schema_properties(os)
                            && self.symbol_has_no_writes(sym)
                        {
                            self.output_schema_bindings.insert(
                                sym,
                                OutputSchemaBinding {
                                    tool_name: meta.name.clone(),
                                    allowed_props: props,
                                },
                            );
                            continue;
                        }

                        // 1. Sound non-escaping 1-hop `const` literal/object propagation!
                        let pv = expr_to_preflight_value(init_expr, self.semantic);
                        if !matches!(pv, PreflightValue::Unknown)
                            && self.is_sound_tool_arg_const(sym)
                        {
                            self.safe_const_values.insert(sym, pv);
                        }
                    }
                }
                _ => {}
            }
        }

        // 4. Second tiny pass for 1-hop `const x = localAsync(...)` (un-awaited!) so `x.length`
        //    is caught while `const a = asyncHelper(); await Promise.all([a])` emits ZERO warnings!
        for node in nodes.iter() {
            let AstKind::VariableDeclaration(decl) = node.kind() else {
                continue;
            };
            if decl.kind != VariableDeclarationKind::Const {
                continue;
            }
            for d in &decl.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else {
                    continue;
                };
                let Some(sym) = id.symbol_id.get() else {
                    continue;
                };
                let Some(ref init) = d.init else {
                    continue;
                };
                if let Expression::CallExpression(call) = init.without_parentheses()
                    && let Expression::Identifier(callee_id) = call.callee.without_parentheses()
                    && let Some(r_id) = callee_id.reference_id.get()
                    && let Some(callee_sym) = self.semantic.scoping().get_reference(r_id).symbol_id()
                    && self.async_fn_symbols.contains(&callee_sym)
                    && self.symbol_never_awaited_or_passed_as_promise(sym)
                {
                    self.unawaited_promise_symbols
                        .insert(sym, callee_id.name.to_string());
                }
            }
        }
    }

    fn extract_tool_init(&self, expr: &Expression<'a>) -> Option<(String, bool)> {
        match expr.without_parentheses() {
            Expression::AwaitExpression(aw) => {
                if let Expression::CallExpression(call) = aw.argument.without_parentheses() {
                    return self
                        .extract_static_tool_callee(&call.callee)
                        .map(|n| (n, true));
                }
                None
            }
            Expression::CallExpression(call) => self
                .extract_static_tool_callee(&call.callee)
                .map(|n| (n, false)),
            _ => None,
        }
    }

    fn symbol_has_no_writes(&self, sym: SymbolId) -> bool {
        self.semantic
            .scoping()
            .get_resolved_references(sym)
            .all(|r| !r.is_write())
    }

    /// Soundness check for 1-hop `const` propagation: returns `true` ONLY when `sym` has >= 1
    /// resolved reference AND EVERY reference is a pure direct read passed as arg 0 to a static
    /// `tools.<name>(sym)` call (zero member mutations, zero escapes, zero non-tool calls).
    fn is_sound_tool_arg_const(&self, sym: SymbolId) -> bool {
        let nodes = self.semantic.nodes();
        let mut saw_any = false;
        for r in self.semantic.scoping().get_resolved_references(sym) {
            if r.is_write() || !r.is_read() {
                return false;
            }
            saw_any = true;
            let mut cur = r.node_id();
            while let Some(pid) = self.parent_node(cur) {
                if matches!(nodes.kind(pid), AstKind::ParenthesizedExpression(_)) {
                    cur = pid;
                    continue;
                }
                let AstKind::CallExpression(call) = nodes.kind(pid) else {
                    return false;
                };
                if self.extract_static_tool_callee(&call.callee).is_none() {
                    return false;
                }
                let ref_span = nodes.kind(cur).span();
                let is_arg0 = call
                    .arguments
                    .first()
                    .and_then(|a| a.as_expression())
                    .is_some_and(|e| e.without_parentheses().span() == ref_span);
                if !is_arg0 {
                    return false;
                }
                break;
            }
        }
        saw_any
    }

    fn symbol_never_awaited_or_passed_as_promise(&self, sym: SymbolId) -> bool {
        let nodes = self.semantic.nodes();
        for r in self.semantic.scoping().get_resolved_references(sym) {
            if r.is_write() {
                return false;
            }
            let mut cur = r.node_id();
            while let Some(pid) = self.parent_node(cur) {
                match nodes.kind(pid) {
                    AstKind::ParenthesizedExpression(_) => cur = pid,
                    AstKind::AwaitExpression(_)
                    | AstKind::ReturnStatement(_)
                    | AstKind::ArrayExpression(_)
                    | AstKind::CallExpression(_) => return false,
                    AstKind::StaticMemberExpression(m)
                        if matches!(m.property.name.as_str(), "then" | "catch" | "finally") =>
                    {
                        return false;
                    }
                    _ => break,
                }
            }
        }
        true
    }

    pub(crate) fn resolve_arg_preflight_value(&self, expr: &Expression<'a>) -> PreflightValue {
        if let Expression::Identifier(id) = expr.without_parentheses()
            && let Some(ref_id) = id.reference_id.get()
            && let Some(sym) = self.semantic.scoping().get_reference(ref_id).symbol_id()
            && let Some(pv) = self.safe_const_values.get(&sym)
        {
            return pv.clone();
        }
        expr_to_preflight_value(expr, self.semantic)
    }

    /// Check unbound value identifiers against live `globalThis` + prototype chain, persisted
    /// bindings, and `typeof` / `arguments` exclusions (`LLP 0017.002 §2.1`).
    pub(crate) fn inspect_unbound_value_ident(
        &mut self,
        node_id: NodeId,
        id: &IdentifierReference<'a>,
    ) {
        let name = id.name.as_str();
        if name.starts_with("__ibex$")
            || ALWAYS_KNOWN_GLOBALS.contains(&name)
            || self.global_env_names.contains(name)
            || self.persisted_bindings.contains(name)
            || self.is_typeof_operand(node_id)
        {
            return;
        }
        if name == "arguments" && self.is_inside_regular_function(node_id) {
            return;
        }

        // Build candidate list at most once per snippet & bound total Levenshtein suggestions!
        let suggestion = if self.suggestions_remaining > 0 {
            self.suggestions_remaining -= 1;
            let cands = self.cached_candidates.get_or_insert_with(|| {
                let mut v: Vec<String> = Vec::new();
                for sym_id in self.semantic.scoping().symbol_ids() {
                    let s = self.semantic.scoping().symbol_name(sym_id);
                    if !s.starts_with("__ibex$") {
                        v.push(s.to_owned());
                    }
                }
                for b in self.persisted_bindings {
                    v.push(b.clone());
                }
                for g in self.global_env_names {
                    v.push(g.clone());
                }
                v.sort();
                v.dedup();
                v
            });
            closest_name(name, cands.iter().map(String::as_str), 2)
        } else {
            None
        };
        let hint = suggestion.map(|s| format!("did you mean '{s}'?"));
        let msg = match &hint {
            Some(h) => format!("unbound identifier '{name}'; {h}"),
            None => format!("unbound identifier '{name}' is not defined in this session"),
        };

        let guarded = self.is_guarded_or_optional(node_id, false);
        let sev = if !guarded && self.freeze_global_this {
            PreflightSeverity::Error
        } else {
            PreflightSeverity::Warning
        };
        self.push_diag(id.span, sev, "E_UNBOUND_IDENT", msg, hint);
    }

    /// Inspect `prelude.<mod>` and `prelude.<mod>.<member>` against live `globalThis.prelude`
    /// metadata (`LLP 0017.002 §2.2`, `LLP 0017.003 §2.2`).
    pub(crate) fn inspect_prelude_usage(&mut self, node_id: NodeId, id_span: Span) {
        if self.is_typeof_operand(node_id) {
            return;
        }
        let nodes = self.semantic.nodes();
        let mut cur = node_id;
        let mut segments: Vec<(String, Span)> = Vec::new();
        while let Some(pid) = self.parent_node(cur) {
            match nodes.kind(pid) {
                AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_) => cur = pid,
                AstKind::StaticMemberExpression(m)
                    if m.object.span().contains_inclusive(nodes.kind(cur).span()) =>
                {
                    segments.push((m.property.name.to_string(), m.span));
                    cur = pid;
                    if segments.len() >= 2 {
                        // Still check if the full `prelude.mod.member` chain is inside `typeof`!
                        if self.is_typeof_operand(cur) {
                            return;
                        }
                        break;
                    }
                }
                AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Typeof => return,
                _ => break,
            }
        }
        let Some((mod_name, mod_span)) = segments.first() else {
            return;
        };
        let guarded = self.is_guarded_or_optional(node_id, false);
        let sev = if guarded {
            PreflightSeverity::Warning
        } else {
            PreflightSeverity::Error
        };
        let Some(live_mod) = self.live_preludes.iter().find(|m| &m.name == mod_name) else {
            let suggestion = closest_name(
                mod_name,
                self.live_preludes.iter().map(|m| m.name.as_str()),
                2,
            );
            let avail: Vec<&str> = self.live_preludes.iter().map(|m| m.name.as_str()).collect();
            let hint = match suggestion {
                Some(s) => Some(format!("did you mean 'prelude.{s}'?")),
                None if !avail.is_empty() => {
                    Some(format!("available preludes: [{}]", avail.join(", ")))
                }
                None => Some("no AOT preludes are loaded in this session".to_owned()),
            };
            let msg = match &hint {
                Some(h) => format!("unknown prelude module 'prelude.{mod_name}'; {h}"),
                None => format!("unknown prelude module 'prelude.{mod_name}'"),
            };
            self.push_diag(mod_span.merge(id_span), sev, "E_UNKNOWN_PRELUDE_MEMBER", msg, hint);
            return;
        };
        if let Some((member, mem_span)) = segments.get(1)
            && !live_mod.exports.iter().any(|e| &e.name == member)
        {
            let suggestion = closest_name(
                member,
                live_mod.exports.iter().map(|e| e.name.as_str()),
                2,
            );
            let avail: Vec<&str> = live_mod.exports.iter().map(|e| e.name.as_str()).collect();
            let hint = match suggestion {
                Some(s) => Some(format!(
                    "did you mean 'prelude.{mod_name}.{s}'? available exports: [{}]",
                    avail.join(", ")
                )),
                None => Some(format!(
                    "available exports on prelude.{mod_name}: [{}]",
                    avail.join(", ")
                )),
            };
            let msg = match &hint {
                Some(h) => format!("unknown prelude member 'prelude.{mod_name}.{member}'; {h}"),
                None => format!("unknown prelude member 'prelude.{mod_name}.{member}'"),
            };
            self.push_diag(*mem_span, sev, "E_UNKNOWN_PRELUDE_MEMBER", msg, hint);
        }
    }

    /// Inspect resolved reads of:
    /// - `const r = await tools.<name>(...)` against closed `output_schema` (`W_UNKNOWN_OUTPUT_PROP`)
    /// - 1-hop un-awaited `const x = localAsync(...)` (`W_MISSING_AWAIT`)
    pub(crate) fn inspect_bound_symbol_read(
        &mut self,
        node_id: NodeId,
        id: &IdentifierReference<'a>,
        sym_id: SymbolId,
    ) {
        let nodes = self.semantic.nodes();
        let mut cur = node_id;
        while let Some(pid) = self.parent_node(cur) {
            if matches!(nodes.kind(pid), AstKind::ParenthesizedExpression(_)) {
                cur = pid;
                continue;
            }
            let AstKind::StaticMemberExpression(m) = nodes.kind(pid) else {
                break;
            };
            if !m.object.span().contains_inclusive(nodes.kind(cur).span()) || m.optional {
                break;
            }
            let prop = m.property.name.as_str();

            // Skip `W_UNKNOWN_OUTPUT_PROP` if this member access is an assignment/update LHS
            // (e.g. `r.localTag = 1` mutates the returned JS object rather than misreading a prop!).
            let is_write_lhs = self.parent_node(pid).is_some_and(|gp| match nodes.kind(gp) {
                AstKind::AssignmentExpression(a) => a.left.span().contains_inclusive(m.span),
                AstKind::UpdateExpression(_) => true,
                _ => false,
            });
            // Check `W_UNKNOWN_OUTPUT_PROP` on closed tool `output_schema`!
            if !is_write_lhs
                && let Some(binding) = self.output_schema_bindings.get(&sym_id)
                && !OBJECT_PROTO_PROPS.contains(&prop)
                && !binding.allowed_props.contains(prop)
            {
                let tool_name = binding.tool_name.clone();
                let suggestion = closest_name(
                    prop,
                    binding.allowed_props.iter().map(String::as_str),
                    2,
                );
                let avail: Vec<&str> = binding.allowed_props.iter().map(String::as_str).collect();
                let hint = match suggestion {
                    Some(s) => format!(
                        "did you mean '{s}'? available properties: [{}]",
                        avail.join(", ")
                    ),
                    None => format!("available properties: [{}]", avail.join(", ")),
                };
                self.push_diag(
                    m.span,
                    PreflightSeverity::Warning,
                    "W_UNKNOWN_OUTPUT_PROP",
                    format!(
                        "property '{prop}' is not declared in tools.{tool_name} outputSchema; {hint}"
                    ),
                    Some(hint),
                );
            }

            // Check 1-hop un-awaited local/workspace async function result (`W_MISSING_AWAIT`)!
            if let Some(fn_name) = self.unawaited_promise_symbols.get(&sym_id).cloned()
                && !matches!(prop, "then" | "catch" | "finally")
            {
                let hint = format!(
                    "did you forget `await {fn_name}(...)` when assigning '{}'?",
                    id.name
                );
                self.push_diag(
                    m.span,
                    PreflightSeverity::Warning,
                    "W_MISSING_AWAIT",
                    format!(
                        "'{}' holds a Promise returned by async function '{fn_name}'; accessing '.{prop}' without `await`",
                        id.name
                    ),
                    Some(hint),
                );
            }
            break;
        }
    }

    /// Check async `tools.*` calls for both immediate non-Promise consumption (`W_MISSING_AWAIT`)
    /// and bare un-awaited expression statements (`W_FLOATING_TOOL_CALL`).
    pub(crate) fn check_async_tool_usage(
        &mut self,
        call_node_id: NodeId,
        call: &CallExpression<'a>,
        tool_name: &str,
    ) {
        let nodes = self.semantic.nodes();
        let mut cur = call_node_id;
        while let Some(pid) = self.parent_node(cur) {
            if matches!(nodes.kind(pid), AstKind::ParenthesizedExpression(_)) {
                cur = pid;
                continue;
            }
            match nodes.kind(pid) {
                AstKind::StaticMemberExpression(m) => {
                    let p = m.property.name.as_str();
                    if !matches!(p, "then" | "catch" | "finally")
                        && m.object.span().contains_inclusive(call.span)
                    {
                        self.push_diag(
                            call.span,
                            PreflightSeverity::Warning,
                            "W_MISSING_AWAIT",
                            format!(
                                "tools.{tool_name} is async and returns a Promise; accessing its result directly without `await`"
                            ),
                            Some(format!("did you forget `await tools.{tool_name}(...)`?")),
                        );
                    }
                }
                AstKind::BinaryExpression(b)
                    if !matches!(
                        b.operator,
                        BinaryOperator::Instanceof
                            | BinaryOperator::StrictEquality
                            | BinaryOperator::StrictInequality
                            | BinaryOperator::Equality
                            | BinaryOperator::Inequality
                    ) =>
                {
                    self.push_diag(
                        call.span,
                        PreflightSeverity::Warning,
                        "W_MISSING_AWAIT",
                        format!(
                            "tools.{tool_name} is async and returns a Promise; using its result directly without `await`"
                        ),
                        Some(format!("did you forget `await tools.{tool_name}(...)`?")),
                    );
                }
                AstKind::TemplateLiteral(_) => {
                    self.push_diag(
                        call.span,
                        PreflightSeverity::Warning,
                        "W_MISSING_AWAIT",
                        format!(
                            "tools.{tool_name} is async and returns a Promise; using its result directly without `await`"
                        ),
                        Some(format!("did you forget `await tools.{tool_name}(...)`?")),
                    );
                }
                AstKind::ExpressionStatement(es) => {
                    // Do NOT warn on the snippet's trailing expression statement because
                    // `snippet.rs` auto-returns it (and the turn driver awaits the returned Promise!).
                    let is_auto_returned = self
                        .trailing_expr_stmt_span
                        .is_some_and(|s| s == es.span);
                    if !is_auto_returned {
                        self.push_diag(
                            call.span,
                            PreflightSeverity::Warning,
                            "W_FLOATING_TOOL_CALL",
                            format!(
                                "async tool call 'tools.{tool_name}(...)' result is ignored and will be cancelled at turn end; add 'await'"
                            ),
                            Some(format!("add `await tools.{tool_name}(...)`")),
                        );
                    }
                }
                _ => {}
            }
            break;
        }
    }

    /// Check direct calls to local or imported workspace `async` functions immediately consumed as
    /// non-Promise values (`W_MISSING_AWAIT`). Never flags `Promise.all([f()])` or `return f()`.
    pub(crate) fn inspect_async_local_call(
        &mut self,
        call_node_id: NodeId,
        call: &CallExpression<'a>,
    ) {
        let Expression::Identifier(callee_id) = call.callee.without_parentheses() else {
            return;
        };
        let Some(ref_id) = callee_id.reference_id.get() else {
            return;
        };
        let Some(sym) = self.semantic.scoping().get_reference(ref_id).symbol_id() else {
            return;
        };
        if !self.async_fn_symbols.contains(&sym) {
            return;
        }
        let fn_name = callee_id.name.as_str();
        let nodes = self.semantic.nodes();
        let mut cur = call_node_id;
        while let Some(pid) = self.parent_node(cur) {
            if matches!(nodes.kind(pid), AstKind::ParenthesizedExpression(_)) {
                cur = pid;
                continue;
            }
            let missing = match nodes.kind(pid) {
                AstKind::StaticMemberExpression(m) => {
                    !matches!(m.property.name.as_str(), "then" | "catch" | "finally")
                        && m.object.span().contains_inclusive(call.span)
                }
                AstKind::BinaryExpression(b) => !matches!(
                    b.operator,
                    BinaryOperator::Instanceof
                        | BinaryOperator::StrictEquality
                        | BinaryOperator::StrictInequality
                        | BinaryOperator::Equality
                        | BinaryOperator::Inequality
                ),
                AstKind::TemplateLiteral(_) => true,
                _ => false,
            };
            if missing {
                self.push_diag(
                    call.span,
                    PreflightSeverity::Warning,
                    "W_MISSING_AWAIT",
                    format!(
                        "async function '{fn_name}' returns a Promise; accessing its result directly without `await`"
                    ),
                    Some(format!("did you forget `await {fn_name}(...)`?")),
                );
            }
            break;
        }
    }
}

fn closed_object_schema_properties(schema: &JsonValue) -> Option<BTreeSet<String>> {
    if schema.get("type").and_then(JsonValue::as_str) != Some("object") {
        return None;
    }
    if schema.get("additionalProperties").and_then(JsonValue::as_bool) != Some(false) {
        return None;
    }
    // Decline closed-property diagnostics when `patternProperties` permits dynamic keys!
    if schema.get("patternProperties").is_some() {
        return None;
    }
    let props = schema.get("properties").and_then(JsonValue::as_object)?;
    Some(props.keys().cloned().collect())
}
