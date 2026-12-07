//! Whole-module proofs used by the local lowering passes. Unknown aliases stay mutable.
//!
//! @ref LLP 0001#35-typescript-frontend-and-aot-compiler-ibex-compile — array and capture proofs

use oxc_ast::{AstKind, ast::*};
use oxc_semantic::{AstNodes, SymbolId};
use oxc_span::{GetSpan, Span};

use crate::{
    opt,
    pool::{FxHashMap, FxHashSet},
    scope::{Analysis, Unit},
};

/// Proven own data properties on an unescaped plain object literal (name -> guaranteed primitive).
#[derive(Clone, Default)]
pub(crate) struct PlainDataShape {
    pub props: FxHashMap<String, bool>,
}

#[derive(Default)]
pub(crate) struct Facts<'a> {
    pub by_value: FxHashSet<SymbolId>,
    pub arrow_this: Vec<bool>,
    pub inline: FxHashMap<SymbolId, u16>,
    pub inline_owner: FxHashMap<SymbolId, Option<u16>>,
    pub inline_stmts: Vec<Option<&'a [Statement<'a>]>>,
    pub callables: FxHashMap<SymbolId, u16>,
    pub methods: FxHashMap<(SymbolId, String), u16>,
    pub returns: Vec<Option<&'a Expression<'a>>>,
    pub arrays: FxHashSet<SymbolId>,
    escaped_arrays: FxHashSet<SymbolId>,
    array_mutations: FxHashMap<SymbolId, Vec<(Span, u16)>>,
    pub plain_objects: FxHashMap<SymbolId, PlainDataShape>,
    pub plain_object_arrays: FxHashMap<SymbolId, PlainDataShape>,
    pub dynamic_globals: bool,
}

impl<'a> Facts<'a> {
    pub fn new(analysis: &Analysis<'a>, nodes: &AstNodes<'a>) -> Self {
        let mut facts = Self {
            arrow_this: vec![false; analysis.functions.len()],
            inline_stmts: vec![None; analysis.functions.len()],
            returns: analysis
                .functions
                .iter()
                .map(|&u| single_return(u))
                .collect(),
            dynamic_globals: nodes.iter().any(|n| match n.kind() {
                AstKind::IdentifierReference(id) if analysis.symbol(id).is_none() => {
                    matches!(id.name.as_str(), "globalThis" | "eval")
                        || id
                            .reference_id
                            .get()
                            .is_some_and(|r| analysis.scoping.get_reference(r).is_write())
                }
                AstKind::AssignmentExpression(e) => match &e.left {
                    AssignmentTarget::StaticMemberExpression(m) => {
                        ambient_object(&m.object, analysis)
                    }
                    AssignmentTarget::ComputedMemberExpression(m) => {
                        ambient_object(&m.object, analysis)
                    }
                    _ => false,
                },
                AstKind::ThisExpression(_) => analysis.owner(n.scope_id()) == 0,
                _ => false,
            }),
            ..Self::default()
        };
        for node in nodes.iter() {
            if matches!(node.kind(), AstKind::ThisExpression(_) | AstKind::Super(_)) {
                let mut owner = analysis.owner(node.scope_id());
                while analysis.functions[owner as usize].is_arrow() {
                    if analysis.derived_this_target.contains_key(&owner) {
                        break;
                    }
                    facts.arrow_this[owner as usize] = true;
                    let Some(parent) = analysis.effective_parent_function(owner) else {
                        break;
                    };
                    owner = parent;
                }
            }
            if let AstKind::ForStatement(statement) = node.kind() {
                facts.loop_captures(analysis, nodes, statement);
            }
            let (symbol, function) = match node.kind() {
                AstKind::Function(f) if f.r#type == FunctionType::FunctionDeclaration => (
                    f.id.as_ref().and_then(|b| b.symbol_id.get()),
                    f.scope_id
                        .get()
                        .and_then(|s| analysis.function_ids.get(&s).copied()),
                ),
                AstKind::VariableDeclarator(d) => {
                    let BindingPattern::BindingIdentifier(id) = &d.id else {
                        continue;
                    };
                    let function = match d.init.as_ref() {
                        Some(Expression::FunctionExpression(f)) => f.scope_id.get(),
                        Some(Expression::ArrowFunctionExpression(f)) => f.scope_id.get(),
                        _ => None,
                    };
                    (
                        id.symbol_id.get(),
                        function.and_then(|s| analysis.function_ids.get(&s).copied()),
                    )
                }
                _ => continue,
            };
            if let (Some(symbol), Some(function)) = (symbol, function)
                && analysis.writes[&symbol].is_empty()
                && (!facts.dynamic_globals || analysis.owners.contains_key(&symbol))
            {
                facts.callables.insert(symbol, function);
            }
        }
        // Redeclarations can replace a hoisted function without a reference marked Write.
        let mut declarations = FxHashMap::<SymbolId, usize>::default();
        for node in nodes.iter() {
            if let AstKind::BindingIdentifier(id) = node.kind()
                && let Some(symbol) = id.symbol_id.get()
            {
                *declarations.entry(symbol).or_default() += 1;
            }
        }
        facts
            .callables
            .retain(|symbol, _| declarations.get(symbol) == Some(&1));
        let mut var_decl_ends = FxHashMap::<SymbolId, (u32, Span)>::default();
        for node in nodes.iter() {
            let block: Option<(&[Statement<'a>], Span)> = match node.kind() {
                AstKind::Program(prog) => Some((prog.body.as_slice(), prog.span)),
                AstKind::FunctionBody(body) => Some((body.statements.as_slice(), body.span)),
                AstKind::BlockStatement(blk) => Some((blk.body.as_slice(), blk.span)),
                _ => None,
            };
            if let Some((stmts, blk_span)) = block {
                for stmt in stmts {
                    if let Statement::VariableDeclaration(vd) = stmt {
                        for d in &vd.declarations {
                            if let BindingPattern::BindingIdentifier(id) = &d.id
                                && let Some(sym) = id.symbol_id.get()
                            {
                                var_decl_ends.insert(sym, (d.span.end, blk_span));
                            }
                        }
                    }
                }
            }
        }
        for (&symbol, &id) in &facts.callables {
            let sym_scope = analysis.scoping.symbol_scope_id(symbol);
            let decl_owner = analysis.owner(sym_scope);
            let (is_hoisted_decl, params_list, body_stmts) = match analysis.functions[id as usize] {
                Unit::Function(f) => {
                    if f.params.rest.is_some() || f.r#async || f.generator {
                        continue;
                    }
                    let Some(body) = f.body.as_ref() else { continue };
                    (
                        f.r#type == FunctionType::FunctionDeclaration,
                        &f.params.items,
                        Some(body.statements.as_slice()),
                    )
                }
                Unit::Arrow(f) => {
                    if f.params.rest.is_some() || f.r#async {
                        continue;
                    }
                    let stmts = match &f.body {
                        ArrowFunctionBody::FunctionBody(body) => Some(body.statements.as_slice()),
                        _ => None,
                    };
                    (false, &f.params.items, stmts)
                }
                _ => continue,
            };
            let mut same_owner_only = false;
            if is_hoisted_decl {
                let is_top_of_fn = sym_scope == analysis.scoping.root_scope_id()
                    || matches!(
                        nodes.kind(analysis.scoping.get_node_id(sym_scope)),
                        AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) | AstKind::Program(_)
                    );
                if !is_top_of_fn {
                    continue;
                }
            } else {
                let Some(&(decl_end, blk_span)) = var_decl_ends.get(&symbol) else {
                    continue;
                };
                let is_top_of_fn = sym_scope == analysis.scoping.root_scope_id()
                    || matches!(
                        nodes.kind(analysis.scoping.get_node_id(sym_scope)),
                        AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) | AstKind::Program(_)
                    );
                if !is_top_of_fn {
                    same_owner_only = true;
                }
                let safe_order = analysis
                    .scoping
                    .get_resolved_references(symbol)
                    .all(|r| {
                        let rspan = nodes.kind(r.node_id()).span();
                        if rspan.start <= decl_end || !contains(blk_span, rspan) {
                            return false;
                        }
                        let mut cur = analysis.owner(r.scope_id());
                        while cur != decl_owner {
                            match analysis.functions[cur as usize] {
                                Unit::Function(ef) => {
                                    if ef.r#type == FunctionType::FunctionDeclaration
                                        || ef.span.start <= decl_end
                                    {
                                        return false;
                                    }
                                }
                                Unit::Arrow(ef) => {
                                    if ef.span.start <= decl_end {
                                        return false;
                                    }
                                }
                                _ => return false,
                            }
                            let Some(p) = analysis.effective_parent_function(cur) else {
                                return false;
                            };
                            cur = p;
                        }
                        true
                    });
                if !safe_order {
                    continue;
                }
            }
            let params = params_list
                .iter()
                .map(|p| {
                    if p.initializer.is_some() {
                        return None;
                    }
                    let BindingPattern::BindingIdentifier(id) = &p.pattern else {
                        return None;
                    };
                    id.symbol_id.get()
                })
                .collect::<Option<FxHashSet<_>>>();
            let Some(params) = params else { continue };
            if let Some(body) = facts.returns[id as usize] {
                if let Some(cost) = leaf_cost(body, analysis, &params, None, None)
                    && cost <= 24
                {
                    facts.inline.insert(symbol, id);
                    facts.inline_owner.insert(symbol, same_owner_only.then_some(decl_owner));
                } else if leaf_cost(body, analysis, &params, Some(decl_owner), None)
                    .is_some_and(|cost| cost <= 24)
                {
                    facts.inline.insert(symbol, id);
                    facts.inline_owner.insert(symbol, Some(decl_owner));
                }
            } else if let Some(stmts) = body_stmts
                && inline_stmts_cost(stmts, analysis, &params).is_some_and(|cost| cost <= 40)
            {
                facts.inline_stmts[id as usize] = Some(stmts);
                facts.inline.insert(symbol, id);
                facts.inline_owner.insert(symbol, same_owner_only.then_some(decl_owner));
            }
        }
        // @ref LLP 0021.004#31-bottom-up-factsinline-cratesibex-compilesrcfactsrs--exprrs — bottom-up acyclic leaf inlining
        let mut root_inline_candidates = Vec::new();
        let mut inline_costs: FxHashMap<SymbolId, usize> = FxHashMap::default();
        for (&symbol, &id) in &facts.callables {
            if analysis.scoping.symbol_scope_id(symbol) != analysis.scoping.root_scope_id() {
                continue;
            }
            if !analysis.writes[&symbol].is_empty() {
                continue;
            }
            let Unit::Function(f) = analysis.functions[id as usize] else {
                continue;
            };
            if f.r#type != FunctionType::FunctionDeclaration
                || f.params.rest.is_some()
                || f.r#async
                || f.generator
            {
                continue;
            }
            let Some(params) = f
                .params
                .items
                .iter()
                .map(|p| {
                    if p.initializer.is_some() {
                        return None;
                    }
                    let BindingPattern::BindingIdentifier(id) = &p.pattern else {
                        return None;
                    };
                    id.symbol_id.get()
                })
                .collect::<Option<FxHashSet<_>>>()
            else {
                continue;
            };
            if let Some(body) = facts.returns[id as usize] {
                if let Some(cost) = leaf_cost(body, analysis, &params, None, None)
                    && cost <= 32
                {
                    inline_costs.insert(symbol, cost);
                    facts.inline.insert(symbol, id);
                    facts.inline_owner.entry(symbol).or_insert(None);
                } else {
                    root_inline_candidates.push((symbol, id, params, body));
                }
            }
        }
        root_inline_candidates.sort_by_key(|&(_, id, _, _)| id);
        for _round in 0..4 {
            let mut newly_accepted = Vec::new();
            for &(symbol, id, ref params, body) in &root_inline_candidates {
                if inline_costs.contains_key(&symbol) {
                    continue;
                }
                if let Some(cost) = leaf_cost(body, analysis, params, None, Some(&inline_costs))
                    && cost <= 32
                {
                    newly_accepted.push((symbol, id, cost));
                }
            }
            if newly_accepted.is_empty() {
                break;
            }
            for (symbol, id, cost) in newly_accepted {
                inline_costs.insert(symbol, cost);
                facts.inline.insert(symbol, id);
                facts.inline_owner.entry(symbol).or_insert(None);
            }
        }
        facts.immutable_captures(analysis, nodes, &declarations);
        facts.array_facts(analysis, nodes, &declarations);
        facts.plain_object_facts(analysis, nodes, &declarations);
        facts.wrapped_callables(analysis, nodes, &declarations);
        facts
    }

    fn immutable_captures(
        &mut self,
        analysis: &Analysis<'a>,
        nodes: &AstNodes<'a>,
        declarations: &FxHashMap<SymbolId, usize>,
    ) {
        let mut self_bindings = FxHashSet::default();
        for &unit in &analysis.functions {
            if let Unit::Function(f) = unit
                && f.r#type == FunctionType::FunctionExpression
                && let Some(sym) = f.id.as_ref().and_then(|id| id.symbol_id.get())
            {
                self_bindings.insert(sym);
            }
        }
        // Unmutated simple formal parameters (no default/rest initializers).
        for &unit in &analysis.functions {
            let Some(params) = unit.params() else {
                continue;
            };
            if params.rest.is_some() || params.items.iter().any(|p| p.initializer.is_some()) {
                continue;
            }
            for param in &params.items {
                if let BindingPattern::BindingIdentifier(id) = &param.pattern
                    && let Some(sym) = id.symbol_id.get()
                    && analysis.captured.contains(&sym)
                    && !analysis.needs_tdz(sym)
                    && !self.by_value.contains(&sym)
                    && !self_bindings.contains(&sym)
                    && analysis.writes[&sym].is_empty()
                    && declarations.get(&sym) == Some(&1)
                {
                    self.by_value.insert(sym);
                }
            }
        }
        // Unmutated const/let declarators where every capturing closure is non-hoisted
        // and starts strictly after the declarator finishes.
        for node in nodes.iter() {
            let AstKind::VariableDeclarator(d) = node.kind() else {
                continue;
            };
            let BindingPattern::BindingIdentifier(id) = &d.id else {
                continue;
            };
            let (Some(sym), Some(_init)) = (id.symbol_id.get(), &d.init) else {
                continue;
            };
            if !analysis.captured.contains(&sym)
                || analysis.needs_tdz(sym)
                || self.by_value.contains(&sym)
                || self_bindings.contains(&sym)
                || !analysis.owners.contains_key(&sym)
                || !analysis.writes[&sym].is_empty()
                || declarations.get(&sym) != Some(&1)
            {
                continue;
            }
            let decl_node = nodes.parent_node(node.id());
            let AstKind::VariableDeclaration(decl) = decl_node.kind() else {
                continue;
            };
            if !matches!(
                decl.kind,
                VariableDeclarationKind::Const | VariableDeclarationKind::Let
            ) {
                continue;
            }
            if matches!(
                nodes.parent_kind(decl_node.id()),
                AstKind::SwitchCase(_)
                    | AstKind::ForStatement(_)
                    | AstKind::ForInStatement(_)
                    | AstKind::ForOfStatement(_)
            ) {
                continue;
            }
            let decl_end = d.span.end;
            let all_after = analysis
                .upvalues
                .iter()
                .enumerate()
                .filter(|(_, uvs)| uvs.contains(&sym))
                .all(|(fn_id, _)| match analysis.functions[fn_id] {
                    Unit::Arrow(f) => f.span.start >= decl_end,
                    Unit::Function(f) if f.r#type == FunctionType::FunctionExpression => {
                        f.span.start >= decl_end
                    }
                    _ => false,
                });
            if all_after {
                self.by_value.insert(sym);
            }
        }
    }

    fn loop_captures(
        &mut self,
        analysis: &Analysis<'a>,
        nodes: &AstNodes<'a>,
        f: &ForStatement<'a>,
    ) {
        let Some(ForStatementInit::VariableDeclaration(init)) = &f.init else {
            return;
        };
        if init.kind != VariableDeclarationKind::Let || self.dynamic_globals {
            return;
        }
        for declaration in &init.declarations {
            let BindingPattern::BindingIdentifier(id) = &declaration.id else {
                continue;
            };
            let Some(symbol) = id.symbol_id.get() else {
                continue;
            };
            if !analysis.captured.contains(&symbol) || analysis.needs_tdz(symbol) {
                continue;
            }
            let owner = analysis.owners[&symbol];
            let writes_only_in_update = analysis.scoping.get_resolved_references(symbol).all(|r| {
                let span = nodes.kind(r.node_id()).span();
                if r.is_write() {
                    analysis.owner(r.scope_id()) == owner
                        && f.update.as_ref().is_some_and(|u| contains(u.span(), span))
                } else {
                    analysis.owner(r.scope_id()) == owner || contains(f.body.span(), span)
                }
            });
            // A closure in the test/update shares a binding with the next body. Capturing
            // that value early would miss a later update, even if the body only reads it.
            let captures_only_in_body = analysis.scoping.get_resolved_references(symbol).all(|r| {
                analysis.owner(r.scope_id()) == owner
                    || contains(f.body.span(), nodes.kind(r.node_id()).span())
            });
            if writes_only_in_update && captures_only_in_body {
                self.by_value.insert(symbol);
            }
        }
    }

    fn array_facts(
        &mut self,
        analysis: &Analysis<'a>,
        nodes: &AstNodes<'a>,
        declarations: &FxHashMap<SymbolId, usize>,
    ) {
        loop {
            let before = self.arrays.len();
            for node in nodes.iter() {
                if let AstKind::VariableDeclarator(d) = node.kind()
                    && let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(symbol) = id.symbol_id.get()
                    && analysis.writes[&symbol].is_empty()
                    && declarations.get(&symbol) == Some(&1)
                    && let Some(init) = &d.init
                    && self.array_expression(init, analysis, nodes)
                {
                    self.arrays.insert(symbol);
                }
            }
            if self.arrays.len() == before {
                break;
            }
        }
        for &symbol in &self.arrays {
            for reference in analysis.scoping.get_resolved_references(symbol) {
                let node = nodes.get_node(reference.node_id());
                let parent = nodes.parent_node(node.id());
                let member = match parent.kind() {
                    AstKind::StaticMemberExpression(m) if m.object.span() == node.kind().span() => {
                        if m.property.name != "length" {
                            self.array_mutations
                                .entry(symbol)
                                .or_default()
                                .push((m.span, analysis.owner(node.scope_id())));
                            if !matches!(m.property.name.as_str(), "push" | "fill")
                                || !matches!(nodes.parent_kind(parent.id()), AstKind::CallExpression(c) if c.callee.span() == m.span)
                            {
                                self.escaped_arrays.insert(symbol);
                            }
                        }
                        Some(m.span)
                    }
                    AstKind::ComputedMemberExpression(m)
                        if m.object.span() == node.kind().span() =>
                    {
                        if matches!(nodes.parent_kind(parent.id()), AstKind::CallExpression(c) if c.callee.span() == m.span)
                        {
                            self.escaped_arrays.insert(symbol);
                        }
                        Some(m.span)
                    }
                    _ => None,
                };
                let Some(span) = member else {
                    self.escaped_arrays.insert(symbol);
                    continue;
                };
                if let AstKind::StaticMemberExpression(m) = parent.kind()
                    && m.property.name == "fill"
                    && let AstKind::CallExpression(_) = nodes.parent_kind(parent.id())
                    && !matches!(
                        nodes.parent_kind(nodes.parent_id(parent.id())),
                        AstKind::ExpressionStatement(_)
                    )
                {
                    self.escaped_arrays.insert(symbol);
                }
                let mutated = nodes.ancestors(parent.id()).any(|n| match n.kind() {
                    AstKind::AssignmentExpression(e) => contains(e.left.span(), span),
                    AstKind::UpdateExpression(e) => contains(e.argument.span(), span),
                    AstKind::UnaryExpression(e) => e.operator.as_str() == "delete",
                    AstKind::ForInStatement(e) => contains(e.left.span(), span),
                    AstKind::ForOfStatement(e) => contains(e.left.span(), span),
                    _ => false,
                });
                if mutated {
                    if let AstKind::ComputedMemberExpression(m) = parent.kind()
                        && !opt::is_number(&m.expression, analysis, &analysis.numeric)
                    {
                        self.escaped_arrays.insert(symbol);
                    }
                    self.array_mutations
                        .entry(symbol)
                        .or_default()
                        .push((span, analysis.owner(node.scope_id())));
                }
            }
        }
    }

    fn array_expression(
        &self,
        e: &Expression<'a>,
        analysis: &Analysis<'a>,
        nodes: &AstNodes<'a>,
    ) -> bool {
        match e.without_parentheses() {
            Expression::ArrayExpression(_) => true,
            Expression::NewExpression(n) => {
                matches!(&n.callee, Expression::Identifier(id)
                if analysis.symbol(id).is_none() && matches!(id.name.as_str(), "Array" | "Uint8Array" | "Int8Array" | "Uint16Array" | "Int16Array" | "Uint32Array" | "Int32Array" | "Float32Array" | "Float64Array"))
                    && !self.dynamic_globals
            }
            Expression::CallExpression(c) => {
                if matches!(&c.callee, Expression::StaticMemberExpression(m)
                    if m.property.name == "keys" && matches!(&m.object, Expression::Identifier(id) if id.name == "Object" && analysis.symbol(id).is_none()))
                {
                    return !self.dynamic_globals;
                }
                let Expression::Identifier(id) = &c.callee else {
                    return false;
                };
                let Some(function) = analysis.symbol(id).and_then(|s| self.callables.get(&s))
                else {
                    return false;
                };
                let Unit::Function(f) = analysis.functions[*function as usize] else {
                    return false;
                };
                if !matches!(
                    f.body.as_ref().and_then(|b| b.statements.last()),
                    Some(Statement::ReturnStatement(_))
                ) {
                    return false;
                }
                let mut returned = false;
                for node in nodes
                    .iter()
                    .filter(|n| analysis.owner(n.scope_id()) == *function)
                {
                    if let AstKind::ReturnStatement(r) = node.kind() {
                        returned = true;
                        if !matches!(&r.argument, Some(Expression::Identifier(id)) if analysis.symbol(id).is_some_and(|s| {
                            self.arrays.contains(&s) && !analysis.captured.contains(&s)
                                && analysis.owners.get(&s) == Some(function)
                                && analysis.scoping.get_resolved_references(s).all(|r| match nodes.parent_kind(r.node_id()) {
                                    AstKind::StaticMemberExpression(m) => m.property.name == "length",
                                    AstKind::ComputedMemberExpression(m) => opt::is_number(&m.expression, analysis, &analysis.numeric),
                                    AstKind::ReturnStatement(_) => true,
                                    _ => false,
                                })
                        })) {
                            return false;
                        }
                    }
                }
                returned
            }
            _ => false,
        }
    }

    fn wrapped_callables(
        &mut self,
        analysis: &Analysis<'a>,
        nodes: &AstNodes<'a>,
        declarations: &FxHashMap<SymbolId, usize>,
    ) {
        let wrappers = self
            .callables
            .iter()
            .filter_map(|(&symbol, &function)| {
                self.identity_wrapper(function, analysis, nodes)
                    .then_some(symbol)
            })
            .collect::<FxHashSet<_>>();
        for node in nodes.iter() {
            let AstKind::VariableDeclarator(d) = node.kind() else {
                continue;
            };
            let BindingPattern::BindingIdentifier(binding) = &d.id else {
                continue;
            };
            let Some(symbol) = binding.symbol_id.get() else {
                continue;
            };
            if !analysis.writes[&symbol].is_empty()
                || self.dynamic_globals
                || declarations.get(&symbol) != Some(&1)
            {
                continue;
            }
            let Some(mut init) = d.init.as_ref() else {
                continue;
            };
            if let Expression::CallExpression(call) = init
                && let Expression::Identifier(id) = &call.callee
                && analysis.symbol(id).is_some_and(|s| wrappers.contains(&s))
                && call.arguments.len() == 1
                && let Some(argument) = call.arguments[0].as_expression()
            {
                init = argument;
            }
            let scope = match init {
                Expression::FunctionExpression(f) => f.scope_id.get(),
                Expression::ArrowFunctionExpression(f) => f.scope_id.get(),
                _ => None,
            };
            if let Some(function) = scope.and_then(|s| analysis.function_ids.get(&s)) {
                self.callables.insert(symbol, *function);
            }
            let Expression::NewExpression(new) = init else {
                continue;
            };
            let Expression::Identifier(class) = &new.callee else {
                continue;
            };
            let Some(class_symbol) = analysis.symbol(class) else {
                continue;
            };
            if !analysis.writes[&class_symbol].is_empty() {
                continue;
            }
            let Some(class) = analysis.classes.iter().find_map(|ci| {
                (ci.class.id.as_ref().and_then(|id| id.symbol_id.get()) == Some(class_symbol))
                    .then_some(ci.class)
            }) else {
                continue;
            };
            if class.heritage.is_some()
                || !class.body.body.iter().all(|e| {
                    matches!(e,
                ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Method
                    && crate::aggregate::static_key(&m.key).is_some())
                })
            {
                continue;
            }
            if !analysis.scoping.get_resolved_references(class_symbol).all(|r| matches!(nodes.parent_kind(r.node_id()), AstKind::NewExpression(_)))
                || !analysis.scoping.get_resolved_references(symbol).all(|r| {
                    let parent = nodes.parent_node(r.node_id());
                    matches!(parent.kind(), AstKind::StaticMemberExpression(m)
                        if m.object.span() == nodes.kind(r.node_id()).span()
                            && matches!(nodes.parent_kind(parent.id()), AstKind::CallExpression(c) if c.callee.span() == m.span))
                })
            { continue; }
            for element in &class.body.body {
                if let ClassElement::MethodDefinition(m) = element
                    && !m.r#static
                    && let Some(key) = crate::aggregate::static_key(&m.key)
                    && let Some(function) = m
                        .value
                        .scope_id
                        .get()
                        .and_then(|s| analysis.function_ids.get(&s))
                {
                    let params = m
                        .value
                        .params
                        .items
                        .iter()
                        .filter_map(|p| match &p.pattern {
                            BindingPattern::BindingIdentifier(id) if p.initializer.is_none() => {
                                id.symbol_id.get()
                            }
                            _ => None,
                        })
                        .collect::<FxHashSet<_>>();
                    if self.returns[*function as usize]
                        .is_some_and(|body| leaf_cost(body, analysis, &params, None, None).is_some())
                    {
                        self.methods.insert((symbol, key), *function);
                    }
                }
            }
        }
    }

    // This is a return-value proof, never an inlining rule. The retained array may
    // observe every invocation, so all calls and allocations remain in the bytecode.
    fn identity_wrapper(
        &self,
        function: u16,
        analysis: &Analysis<'a>,
        nodes: &AstNodes<'a>,
    ) -> bool {
        let Unit::Function(f) = analysis.functions[function as usize] else {
            return false;
        };
        if f.params.items.len() != 1 || f.params.rest.is_some() {
            return false;
        }
        let param = &f.params.items[0];
        let BindingPattern::BindingIdentifier(param_id) = &param.pattern else {
            return false;
        };
        if param.initializer.is_some() {
            return false;
        }
        let param_symbol = param_id.symbol_id.get();
        let Some(body) = &f.body else { return false };
        let [
            Statement::ExpressionStatement(push),
            Statement::ReturnStatement(ret),
        ] = body.statements.as_slice()
        else {
            return false;
        };
        let Expression::CallExpression(push) = &push.expression else {
            return false;
        };
        let Expression::StaticMemberExpression(method) = &push.callee else {
            return false;
        };
        let Expression::Identifier(array) = &method.object else {
            return false;
        };
        let Some(array) = analysis.symbol(array) else {
            return false;
        };
        if method.property.name != "push"
            || push.arguments.len() != 1
            || !matches!(push.arguments[0].as_expression(), Some(Expression::Identifier(id)) if analysis.symbol(id) == param_symbol)
            || !self.arrays.contains(&array)
            || !analysis.writes[&array].is_empty()
            || !analysis
                .scoping
                .get_resolved_references(array)
                .all(|r| contains(body.span, nodes.kind(r.node_id()).span()))
        {
            return false;
        }
        let Some(Expression::ComputedMemberExpression(index)) = &ret.argument else {
            return false;
        };
        let Expression::BinaryExpression(last) = &index.expression else {
            return false;
        };
        let Expression::StaticMemberExpression(length) = &last.left else {
            return false;
        };
        matches!(&index.object, Expression::Identifier(id) if analysis.symbol(id) == Some(array))
            && matches!(&length.object, Expression::Identifier(id) if analysis.symbol(id) == Some(array))
            && length.property.name == "length"
            && last.operator.as_str() == "-"
            && matches!(&last.right, Expression::NumericLiteral(n) if n.value == 1.0)
    }

    fn plain_object_facts(
        &mut self,
        analysis: &Analysis<'a>,
        nodes: &AstNodes<'a>,
        declarations: &FxHashMap<SymbolId, usize>,
    ) {
        // 1. Unescaped local/root single-assignment plain object literals (`const o = { x: 1, ... }`).
        for node in nodes.iter() {
            let AstKind::VariableDeclarator(d) = node.kind() else {
                continue;
            };
            let BindingPattern::BindingIdentifier(id) = &d.id else {
                continue;
            };
            let (Some(symbol), Some(init)) = (id.symbol_id.get(), &d.init) else {
                continue;
            };
            if declarations.get(&symbol) != Some(&1)
                || !analysis.writes[&symbol].is_empty()
                || analysis.captured.contains(&symbol)
                || analysis.tdz.contains(&symbol)
                || analysis.module_imports.contains_key(&symbol)
            {
                continue;
            }
            let Some(mut shape) = plain_object_literal(init, analysis) else {
                continue;
            };
            let mut safe = true;
            for r in analysis.scoping.get_resolved_references(symbol) {
                let rnode = nodes.get_node(r.node_id());
                let parent = nodes.parent_node(rnode.id());
                let AstKind::StaticMemberExpression(m) = parent.kind() else {
                    safe = false;
                    break;
                };
                if m.object.span() != rnode.kind().span() {
                    safe = false;
                    break;
                }
                let mut gp = nodes.parent_node(parent.id());
                while matches!(gp.kind(), AstKind::ParenthesizedExpression(_)) {
                    gp = nodes.parent_node(gp.id());
                }
                match gp.kind() {
                    AstKind::CallExpression(c) if c.callee.span() == m.span => {
                        safe = false;
                        break;
                    }
                    AstKind::UnaryExpression(u) if u.operator.as_str() == "delete" => {
                        safe = false;
                        break;
                    }
                    AstKind::ForInStatement(f) if contains(f.left.span(), m.span) => {
                        safe = false;
                        break;
                    }
                    AstKind::ForOfStatement(f) if contains(f.left.span(), m.span) => {
                        safe = false;
                        break;
                    }
                    AstKind::ArrayAssignmentTarget(_)
                    | AstKind::ObjectAssignmentTarget(_)
                    | AstKind::AssignmentTargetPropertyIdentifier(_)
                    | AstKind::AssignmentTargetPropertyProperty(_)
                    | AstKind::AssignmentTargetRest(_)
                    | AstKind::AssignmentTargetWithDefault(_) => {
                        safe = false;
                        break;
                    }
                    AstKind::AssignmentExpression(a) if contains(a.left.span(), m.span) => {
                        let prim = a.operator.as_str() == "=" && is_primitive_expr(&a.right, analysis);
                        if let Some(p) = shape.props.get_mut(m.property.name.as_str()) {
                            *p &= prim;
                        }
                    }
                    AstKind::UpdateExpression(_) => {}
                    _ => {}
                }
            }
            if safe && !shape.props.is_empty() {
                self.plain_objects.insert(symbol, shape);
            }
        }

        // 2. Unescaped arrays whose elements are provably plain object literals (e.g. `ITEMS` in `j1-*`).
        let ambient_proto_tamper = self.dynamic_globals
            || nodes.iter().any(|n| match n.kind() {
                AstKind::IdentifierReference(id) if analysis.symbol(id).is_none() => {
                    matches!(id.name.as_str(), "Object" | "Reflect" | "Proxy")
                        || (id.name == "Array"
                            && !matches!(
                                nodes.parent_kind(n.id()),
                                AstKind::NewExpression(_)
                            ))
                }
                AstKind::StaticMemberExpression(m) => {
                    matches!(
                        m.property.name.as_str(),
                        "__defineGetter__" | "__defineSetter__" | "__proto__"
                    )
                }
                AstKind::StringLiteral(s) => {
                    matches!(
                        s.value.as_str(),
                        Some("__defineGetter__" | "__defineSetter__" | "__proto__")
                    )
                }
                _ => false,
            });
        if ambient_proto_tamper {
            return;
        }
        let mut init_by_sym: FxHashMap<SymbolId, &'a Expression<'a>> = FxHashMap::default();
        for node in nodes.iter() {
            if let AstKind::VariableDeclarator(d) = node.kind()
                && let BindingPattern::BindingIdentifier(id) = &d.id
                && let (Some(sym), Some(init)) = (id.symbol_id.get(), &d.init)
            {
                init_by_sym.insert(sym, init);
            }
        }
        for &symbol in &self.arrays {
            if self.escaped_arrays.contains(&symbol)
                || declarations.get(&symbol) != Some(&1)
                || !analysis.writes[&symbol].is_empty()
            {
                continue;
            }
            // Verify elements read from `symbol[i]` never escape and are never mutated.
            let mut reads_safe = true;
            for r in analysis.scoping.get_resolved_references(symbol) {
                let rnode = nodes.get_node(r.node_id());
                let parent = nodes.parent_node(rnode.id());
                match parent.kind() {
                    AstKind::StaticMemberExpression(m) if m.property.name == "length" => {}
                    AstKind::ComputedMemberExpression(m) if m.object.span() == rnode.kind().span() => {
                        if !opt::is_number(&m.expression, analysis, &analysis.numeric) {
                            reads_safe = false;
                            break;
                        }
                        let mut gp = nodes.parent_node(parent.id());
                        while matches!(gp.kind(), AstKind::ParenthesizedExpression(_)) {
                            gp = nodes.parent_node(gp.id());
                        }
                        let ok = match gp.kind() {
                            AstKind::StaticMemberExpression(sm) if sm.object.span() == m.span => {
                                let mut ggp = nodes.parent_node(gp.id());
                                while matches!(ggp.kind(), AstKind::ParenthesizedExpression(_)) {
                                    ggp = nodes.parent_node(ggp.id());
                                }
                                !matches!(ggp.kind(), AstKind::CallExpression(c) if c.callee.span() == sm.span)
                                    && !matches!(ggp.kind(), AstKind::AssignmentExpression(a) if contains(a.left.span(), sm.span))
                                    && !matches!(ggp.kind(), AstKind::UnaryExpression(u) if u.operator.as_str() == "delete")
                                    && !matches!(
                                        ggp.kind(),
                                        AstKind::ForInStatement(_)
                                            | AstKind::ForOfStatement(_)
                                            | AstKind::ArrayAssignmentTarget(_)
                                            | AstKind::ObjectAssignmentTarget(_)
                                            | AstKind::AssignmentTargetPropertyIdentifier(_)
                                            | AstKind::AssignmentTargetPropertyProperty(_)
                                            | AstKind::AssignmentTargetRest(_)
                                            | AstKind::AssignmentTargetWithDefault(_)
                                    )
                            }
                            AstKind::CallExpression(c) => {
                                if let Expression::Identifier(cid) = &c.callee
                                    && let Some(cs) = analysis.symbol(cid)
                                    && let Some(&fn_id) = self.inline.get(&cs)
                                    && self.returns[fn_id as usize].is_some()
                                    && let Some(params) = analysis.functions[fn_id as usize].params()
                                    && let Some(arg_idx) = c.arguments.iter().position(|a| {
                                        a.as_expression()
                                            .is_some_and(|ae| contains(ae.span(), m.span))
                                    })
                                    && !c.arguments[..=arg_idx]
                                        .iter()
                                        .any(|a| matches!(a, Argument::SpreadElement(_)))
                                    && let Some(param) = params.items.get(arg_idx)
                                    && let BindingPattern::BindingIdentifier(pid) = &param.pattern
                                    && let Some(psym) = pid.symbol_id.get()
                                {
                                    analysis.writes[&psym].is_empty()
                                        && analysis.scoping.get_resolved_references(psym).all(|pr| {
                                            let pn = nodes.get_node(pr.node_id());
                                            let pp = nodes.parent_node(pn.id());
                                            matches!(pp.kind(), AstKind::StaticMemberExpression(sm) if sm.object.span() == pn.kind().span())
                                        })
                                } else {
                                    false
                                }
                            }
                            _ => false,
                        };
                        if !ok {
                            reads_safe = false;
                            break;
                        }
                    }
                    _ => {
                        reads_safe = false;
                        break;
                    }
                }
            }
            if !reads_safe {
                continue;
            }
            let Some(&init) = init_by_sym.get(&symbol) else {
                continue;
            };
            let shape = match init.without_parentheses() {
                Expression::ArrayExpression(arr) if !arr.elements.is_empty() => {
                    let mut acc: Option<PlainDataShape> = None;
                    let mut ok = true;
                    for el in &arr.elements {
                        let Some(e) = el.as_expression() else {
                            ok = false;
                            break;
                        };
                        let Some(s) = plain_object_literal(e, analysis) else {
                            ok = false;
                            break;
                        };
                        acc = Some(match acc {
                            None => s,
                            Some(prev) => intersect_shapes(&prev, &s),
                        });
                    }
                    if ok { acc } else { None }
                }
                Expression::CallExpression(c) => {
                    self.helper_plain_object_array_shape(c, analysis, nodes)
                }
                _ => None,
            };
            if let Some(s) = shape
                && !s.props.is_empty()
            {
                self.plain_object_arrays.insert(symbol, s);
            }
        }
    }

    fn helper_plain_object_array_shape(
        &self,
        c: &CallExpression<'a>,
        analysis: &Analysis<'a>,
        nodes: &AstNodes<'a>,
    ) -> Option<PlainDataShape> {
        let Expression::Identifier(id) = &c.callee else {
            return None;
        };
        let &function = analysis.symbol(id).and_then(|s| self.callables.get(&s))?;
        let mut returned_sym = None;
        for node in nodes.iter().filter(|n| analysis.owner(n.scope_id()) == function) {
            if let AstKind::ReturnStatement(r) = node.kind() {
                let Some(Expression::Identifier(rid)) = &r.argument else {
                    return None;
                };
                let s = analysis.symbol(rid)?;
                if returned_sym.is_some_and(|prev| prev != s) {
                    return None;
                }
                returned_sym = Some(s);
            }
        }
        let arr_sym = returned_sym?;
        let mut acc: Option<PlainDataShape> = None;
        for r in analysis.scoping.get_resolved_references(arr_sym) {
            let rnode = nodes.get_node(r.node_id());
            let parent = nodes.parent_node(rnode.id());
            match parent.kind() {
                AstKind::ReturnStatement(_) => {}
                AstKind::StaticMemberExpression(m) if m.property.name == "length" => {}
                AstKind::ComputedMemberExpression(m) if m.object.span() == rnode.kind().span() => {
                    let gp = nodes.parent_node(parent.id());
                    let AstKind::AssignmentExpression(a) = gp.kind() else {
                        return None;
                    };
                    if a.operator.as_str() != "=" || a.left.span() != m.span {
                        return None;
                    }
                    let s = plain_object_literal(&a.right, analysis)?;
                    acc = Some(match acc {
                        None => s,
                        Some(prev) => intersect_shapes(&prev, &s),
                    });
                }
                _ => return None,
            }
        }
        acc
    }

    pub fn stable_length(&self, symbol: SymbolId, span: Span, owner: u16) -> bool {
        self.arrays.contains(&symbol)
            && !self.escaped_arrays.contains(&symbol)
            && !self.dynamic_globals
            && self.array_mutations.get(&symbol).is_none_or(|mutations| {
                mutations.iter().all(|&(mutation, writer)| {
                    !contains(span, mutation) && (writer == owner || writer == 0)
                })
            })
    }
}

pub(crate) fn is_primitive_expr(e: &Expression<'_>, analysis: &Analysis<'_>) -> bool {
    if opt::is_number(e, analysis, &analysis.numeric) {
        return true;
    }
    match e.without_parentheses() {
        Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::TemplateLiteral(_) => true,
        Expression::UnaryExpression(u) => matches!(
            u.operator,
            UnaryOperator::UnaryPlus
                | UnaryOperator::UnaryNegation
                | UnaryOperator::BitwiseNot
                | UnaryOperator::LogicalNot
                | UnaryOperator::Typeof
                | UnaryOperator::Void
        ),
        Expression::BinaryExpression(_) => true,
        _ => false,
    }
}

pub(crate) fn plain_object_literal(
    e: &Expression<'_>,
    analysis: &Analysis<'_>,
) -> Option<PlainDataShape> {
    let Expression::ObjectExpression(obj) = e.without_parentheses() else {
        return None;
    };
    let mut props = FxHashMap::default();
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else {
            return None;
        };
        if p.kind != PropertyKind::Init || p.computed {
            return None;
        }
        let name = crate::aggregate::static_key(&p.key)?;
        if name == "__proto__" {
            return None;
        }
        props.insert(name, is_primitive_expr(&p.value, analysis));
    }
    Some(PlainDataShape { props })
}

fn intersect_shapes(a: &PlainDataShape, b: &PlainDataShape) -> PlainDataShape {
    let mut props = FxHashMap::default();
    for (k, &pa) in &a.props {
        if let Some(&pb) = b.props.get(k) {
            props.insert(k.clone(), pa && pb);
        }
    }
    PlainDataShape { props }
}

pub(crate) fn contains(outer: Span, inner: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

fn ambient_object(e: &Expression<'_>, analysis: &Analysis<'_>) -> bool {
    match e.without_parentheses() {
        Expression::Identifier(id) => analysis.symbol(id).is_none(),
        Expression::ThisExpression(_) => true,
        Expression::StaticMemberExpression(m) => ambient_object(&m.object, analysis),
        Expression::ComputedMemberExpression(m) => ambient_object(&m.object, analysis),
        _ => false,
    }
}

fn single_return<'a>(unit: Unit<'a>) -> Option<&'a Expression<'a>> {
    let statements = match unit {
        Unit::Function(f) if !f.r#async && !f.generator => &f.body.as_ref()?.statements,
        Unit::Arrow(f) if !f.r#async => match &f.body {
            ArrowFunctionBody::FunctionBody(body) => &body.statements,
            e => return Some(e.to_expression()),
        },
        _ => return None,
    };
    let [Statement::ReturnStatement(r)] = statements.as_slice() else {
        return None;
    };
    r.argument.as_ref()
}

fn leaf_cost(
    e: &Expression<'_>,
    analysis: &Analysis<'_>,
    params: &FxHashSet<SymbolId>,
    outer_owner: Option<u16>,
    inline_costs: Option<&FxHashMap<SymbolId, usize>>,
) -> Option<usize> {
    Some(match e.without_parentheses() {
        Expression::Identifier(id)
            if id.name != "arguments"
                && analysis.symbol(id).is_some_and(|s| {
                    params.contains(&s)
                        || outer_owner.is_some_and(|owner| {
                            analysis.owners.get(&s) == Some(&owner)
                                && analysis.writes[&s].is_empty()
                                && !analysis.needs_tdz(s)
                        })
                }) =>
        {
            1
        }
        Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::StringLiteral(_) => 1,
        Expression::BinaryExpression(e) if e.operator.as_str() != "**" => {
            1 + leaf_cost(&e.left, analysis, params, outer_owner, inline_costs)?
                + leaf_cost(&e.right, analysis, params, outer_owner, inline_costs)?
        }
        Expression::UnaryExpression(e) if e.operator.as_str() != "delete" => {
            1 + leaf_cost(&e.argument, analysis, params, outer_owner, inline_costs)?
        }
        Expression::StaticMemberExpression(e) => {
            1 + leaf_cost(&e.object, analysis, params, outer_owner, inline_costs)?
        }
        Expression::ComputedMemberExpression(e) => {
            1 + leaf_cost(&e.object, analysis, params, outer_owner, inline_costs)?
                + leaf_cost(&e.expression, analysis, params, outer_owner, inline_costs)?
        }
        Expression::CallExpression(call) if !call.optional && inline_costs.is_some() => {
            let ic = inline_costs.unwrap();
            let Expression::Identifier(callee_id) = call.callee.without_parentheses() else {
                return None;
            };
            let callee_sym = analysis.symbol(callee_id)?;
            let &callee_cost = ic.get(&callee_sym)?;
            let mut total = 1usize.checked_add(callee_cost)?;
            for arg in &call.arguments {
                if matches!(arg, Argument::SpreadElement(_)) {
                    return None;
                }
                let arg_cost =
                    leaf_cost(arg.to_expression(), analysis, params, outer_owner, inline_costs)?;
                total = total.checked_add(arg_cost)?;
            }
            total
        }
        _ => return None,
    })
}

fn inline_stmts_cost(
    stmts: &[Statement<'_>],
    analysis: &Analysis<'_>,
    params: &FxHashSet<SymbolId>,
) -> Option<usize> {
    if stmts.is_empty() || stmts.len() > 6 {
        return None;
    }
    let mut allowed = params.clone();
    let mut total = 0usize;
    for (idx, stmt) in stmts.iter().enumerate() {
        let is_last = idx + 1 == stmts.len();
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let BindingPattern::BindingIdentifier(id) = &d.id else {
                        return None;
                    };
                    let sym = id.symbol_id.get()?;
                    if allowed.contains(&sym)
                        || analysis.captured.contains(&sym)
                        || analysis.needs_tdz(sym)
                        || !analysis.scoping.symbol_redeclarations(sym).is_empty()
                    {
                        return None;
                    }
                    if let Some(init) = d.init.as_ref() {
                        total += 1 + leaf_cost(init, analysis, &allowed, None, None)?;
                    } else {
                        total += 1;
                    }
                    allowed.insert(sym);
                }
            }
            Statement::ExpressionStatement(es) => {
                let Expression::AssignmentExpression(a) = es.expression.without_parentheses() else {
                    return None;
                };
                if a.operator.as_str() == "**=" || a.operator.to_logical_operator().is_some() {
                    return None;
                }
                let lhs_cost = match &a.left {
                    AssignmentTarget::AssignmentTargetIdentifier(id) => {
                        let sym = analysis.symbol(id)?;
                        if !allowed.contains(&sym)
                            || analysis.captured.contains(&sym)
                            || analysis.scoping.symbol_flags(sym).is_const_variable()
                        {
                            return None;
                        }
                        1
                    }
                    AssignmentTarget::ComputedMemberExpression(m) => {
                        1 + leaf_cost(&m.object, analysis, &allowed, None, None)?
                            + leaf_cost(&m.expression, analysis, &allowed, None, None)?
                    }
                    AssignmentTarget::StaticMemberExpression(m) => {
                        1 + leaf_cost(&m.object, analysis, &allowed, None, None)?
                    }
                    _ => return None,
                };
                total += lhs_cost + leaf_cost(&a.right, analysis, &allowed, None, None)?;
            }
            Statement::ReturnStatement(r) if is_last => {
                if let Some(arg) = r.argument.as_ref() {
                    total += 1 + leaf_cost(arg, analysis, &allowed, None, None)?;
                }
            }
            _ => return None,
        }
    }
    Some(total)
}
