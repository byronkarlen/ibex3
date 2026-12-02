//! Whole-module proofs used by the local lowering passes. Unknown aliases stay mutable.
//!
//! @ref LLP 0001#35-typescript-frontend-and-aot-compiler-ibex-compile — array and capture proofs

use std::collections::{HashMap, HashSet};

use oxc_ast::{AstKind, ast::*};
use oxc_semantic::{AstNodes, SymbolId};
use oxc_span::{GetSpan, Span};

use crate::{
    opt,
    scope::{Analysis, Unit},
};

#[derive(Default)]
pub(crate) struct Facts<'a> {
    pub by_value: HashSet<SymbolId>,
    pub arrow_this: Vec<bool>,
    pub inline: HashMap<SymbolId, u16>,
    pub callables: HashMap<SymbolId, u16>,
    pub methods: HashMap<(SymbolId, String), u16>,
    pub returns: Vec<Option<&'a Expression<'a>>>,
    pub arrays: HashSet<SymbolId>,
    escaped_arrays: HashSet<SymbolId>,
    array_mutations: HashMap<SymbolId, Vec<(Span, u16)>>,
    pub dynamic_globals: bool,
}

impl<'a> Facts<'a> {
    pub fn new(analysis: &Analysis<'a>, nodes: &AstNodes<'a>) -> Self {
        let mut facts = Self {
            arrow_this: vec![false; analysis.functions.len()],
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
            if matches!(node.kind(), AstKind::ThisExpression(_)) {
                let mut owner = analysis.owner(node.scope_id());
                while analysis.functions[owner as usize].is_arrow() {
                    if analysis.derived_this_target.contains_key(&owner) {
                        break;
                    }
                    facts.arrow_this[owner as usize] = true;
                    let Unit::Arrow(arrow) = analysis.functions[owner as usize] else {
                        unreachable!()
                    };
                    owner = analysis.owner(
                        analysis
                            .scoping
                            .scope_parent_id(arrow.scope_id.get().unwrap())
                            .unwrap(),
                    );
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
        let mut declarations = HashMap::<SymbolId, usize>::new();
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
        for (&symbol, &id) in &facts.callables {
            if analysis.scoping.symbol_scope_id(symbol) != analysis.scoping.root_scope_id() {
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
            let params = f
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
                .collect::<Option<HashSet<_>>>();
            if let (Some(params), Some(body)) = (params, facts.returns[id as usize])
                && leaf_cost(body, analysis, &params).is_some_and(|cost| cost <= 24)
            {
                facts.inline.insert(symbol, id);
            }
        }
        facts.immutable_captures(analysis, nodes, &declarations);
        facts.array_facts(analysis, nodes, &declarations);
        facts.wrapped_callables(analysis, nodes, &declarations);
        facts
    }

    fn immutable_captures(
        &mut self,
        analysis: &Analysis<'a>,
        nodes: &AstNodes<'a>,
        declarations: &HashMap<SymbolId, usize>,
    ) {
        let mut self_bindings = HashSet::new();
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
        declarations: &HashMap<SymbolId, usize>,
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
        declarations: &HashMap<SymbolId, usize>,
    ) {
        let wrappers = self
            .callables
            .iter()
            .filter_map(|(&symbol, &function)| {
                self.identity_wrapper(function, analysis, nodes)
                    .then_some(symbol)
            })
            .collect::<HashSet<_>>();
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
            let Some(class) = nodes.iter().find_map(|n| match n.kind() {
                AstKind::Class(c)
                    if c.id.as_ref().and_then(|id| id.symbol_id.get()) == Some(class_symbol) =>
                {
                    Some(c)
                }
                _ => None,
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
                        .collect::<HashSet<_>>();
                    if self.returns[*function as usize]
                        .is_some_and(|body| leaf_cost(body, analysis, &params).is_some())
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
    params: &HashSet<SymbolId>,
) -> Option<usize> {
    Some(match e.without_parentheses() {
        Expression::Identifier(id)
            if id.name != "arguments"
                && analysis.symbol(id).is_some_and(|s| params.contains(&s)) =>
        {
            1
        }
        Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::StringLiteral(_) => 1,
        Expression::BinaryExpression(e) if e.operator.as_str() != "**" => {
            1 + leaf_cost(&e.left, analysis, params)? + leaf_cost(&e.right, analysis, params)?
        }
        Expression::UnaryExpression(e) if e.operator.as_str() != "delete" => {
            1 + leaf_cost(&e.argument, analysis, params)?
        }
        Expression::StaticMemberExpression(e) => 1 + leaf_cost(&e.object, analysis, params)?,
        Expression::ComputedMemberExpression(e) => {
            1 + leaf_cost(&e.object, analysis, params)?
                + leaf_cost(&e.expression, analysis, params)?
        }
        _ => return None,
    })
}
