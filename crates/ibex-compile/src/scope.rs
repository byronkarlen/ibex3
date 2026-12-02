//! Resolved binding identities, transitive captures, and whole-function number facts.

use std::collections::{HashMap, HashSet};

use oxc_ast::{AstKind, ast::*};
use oxc_semantic::{ScopeId, Scoping, Semantic, SymbolId};
use oxc_span::{GetSpan, Span};

use crate::{CompileError, Result, facts::Facts, opt};

#[derive(Clone, Copy)]
pub(crate) enum Unit<'a> {
    Script(&'a Program<'a>),
    Function(&'a Function<'a>),
    Arrow(&'a ArrowFunctionExpression<'a>),
    EmptyConstructor(&'a Class<'a>),
}

impl<'a> Unit<'a> {
    pub fn params(self) -> Option<&'a FormalParameters<'a>> {
        match self {
            Self::Function(f) => Some(&f.params),
            Self::Arrow(f) => Some(&f.params),
            _ => None,
        }
    }

    pub fn name(self) -> &'a str {
        match self {
            Self::Script(_) => "<script>",
            Self::Function(f) => f.id.as_ref().map_or("<anonymous>", |id| id.name.as_str()),
            Self::Arrow(_) => "<arrow>",
            Self::EmptyConstructor(c) => c.id.as_ref().map_or("<class>", |id| id.name.as_str()),
        }
    }

    pub fn is_arrow(self) -> bool {
        matches!(self, Self::Arrow(_))
    }
}

pub(crate) struct Analysis<'a> {
    pub scoping: Scoping,
    pub functions: Vec<Unit<'a>>,
    pub function_ids: HashMap<ScopeId, u16>,
    pub constructors: HashMap<u32, u16>,
    pub owners: HashMap<SymbolId, u16>,
    pub captured: HashSet<SymbolId>,
    pub upvalues: Vec<Vec<SymbolId>>,
    pub numeric: HashSet<SymbolId>,
    pub rest_arity: HashMap<u16, usize>,
    pub writes: HashMap<SymbolId, Vec<Span>>,
    pub all_refs: HashMap<SymbolId, Vec<Span>>,
    pub tdz: HashSet<SymbolId>,
    pub facts: Facts<'a>,
    atoms: Vec<String>,
    pub effectful_properties: bool,
}

impl<'a> Analysis<'a> {
    pub fn new(program: &'a Program<'a>, semantic: Semantic<'a>) -> Result<Self> {
        let (scoping, nodes) = semantic.into_scoping_and_nodes();
        let root = scoping.root_scope_id();
        let mut functions = vec![Unit::Script(program)];
        let mut function_ids = HashMap::from([(root, 0)]);
        for node in nodes.iter() {
            let (scope, unit) = match node.kind() {
                AstKind::Function(f) if f.body.is_some() => (f.scope_id.get(), Unit::Function(f)),
                AstKind::ArrowFunctionExpression(f) => (f.scope_id.get(), Unit::Arrow(f)),
                _ => continue,
            };
            if functions.len() > u16::MAX as usize {
                return Err(CompileError::new("more than 65536 functions"));
            }
            if let Some(scope) = scope {
                function_ids.insert(scope, functions.len() as u16);
                functions.push(unit);
            }
        }
        let mut result = Self {
            upvalues: vec![Vec::new(); functions.len()],
            functions,
            function_ids,
            scoping,
            constructors: HashMap::new(),
            owners: HashMap::new(),
            captured: HashSet::new(),
            numeric: HashSet::new(),
            rest_arity: HashMap::new(),
            writes: HashMap::new(),
            all_refs: HashMap::new(),
            tdz: HashSet::new(),
            facts: Facts::default(),
            atoms: Vec::new(),
            effectful_properties: nodes.iter().any(|n| match n.kind() {
                AstKind::IdentifierName(id) => matches!(
                    id.name.as_str(),
                    "defineProperty" | "defineProperties" | "__defineGetter__" | "__defineSetter__"
                ),
                AstKind::IdentifierReference(id) => id.name == "Proxy",
                AstKind::ObjectMethodProperty(p) => p.kind != ObjectMethodKind::Method,
                _ => false,
            }),
        };
        for symbol in result.scoping.symbol_ids() {
            let scope = result.scoping.symbol_scope_id(symbol);
            if scope != root {
                result.owners.insert(symbol, result.owner(scope));
            }
        }
        // A named expression needs its own cell, filled after NewClosure. That cell is
        // created in the enclosing frame because the ISA has no LoadCurrentClosure.
        for node in nodes.iter() {
            if let AstKind::Function(f) = node.kind()
                && f.r#type == FunctionType::FunctionExpression
                && f.body.is_some()
                && let Some(symbol) = f.id.as_ref().and_then(|id| id.symbol_id.get())
            {
                let parent = result.owner(node.scope_id());
                result.owners.insert(symbol, parent);
                result.captured.insert(symbol);
                result.capture(result.function_ids[&f.scope_id.get().unwrap()], symbol);
            }
        }
        for symbol in result.scoping.symbol_ids().collect::<Vec<_>>() {
            if !result.owners.contains_key(&symbol) {
                continue;
            }
            let references = result
                .scoping
                .get_resolved_references(symbol)
                .map(|r| r.scope_id())
                .collect::<Vec<_>>();
            for scope in references {
                let function = result.owner(scope);
                if function != result.owners[&symbol] {
                    result.captured.insert(symbol);
                    result.capture(function, symbol);
                }
            }
        }
        for unit in &result.functions {
            if let Unit::Function(f) = unit
                && (f.r#async || f.generator)
            {
                return Err(CompileError::new(
                    "async functions or unlowered generators are unsupported",
                ));
            }
            if let Unit::Arrow(f) = unit
                && f.r#async
            {
                return Err(CompileError::new("async arrows are unsupported"));
            }
        }
        for node in nodes.iter() {
            match node.kind() {
                AstKind::Class(c) => {
                    result
                        .atoms
                        .extend(["prototype", "constructor"].map(str::to_string));
                    if c.heritage.is_some() {
                        result
                            .atoms
                            .extend(["Object", "setPrototypeOf"].map(str::to_string));
                    }
                    let constructor = c.body.body.iter().find_map(|e| match e {
                        ClassElement::MethodDefinition(m)
                            if m.kind == MethodDefinitionKind::Constructor =>
                        {
                            m.value.scope_id.get().map(|s| result.function_ids[&s])
                        }
                        _ => None,
                    });
                    let id = constructor.unwrap_or_else(|| {
                        let id = result.functions.len() as u16;
                        result.functions.push(Unit::EmptyConstructor(c));
                        result.upvalues.push(Vec::new());
                        id
                    });
                    result.constructors.insert(c.span.start, id);
                }
                AstKind::IdentifierName(id) => result.atoms.push(id.name.to_string()),
                AstKind::IdentifierReference(id)
                    if result
                        .symbol(id)
                        .is_none_or(|s| !result.owners.contains_key(&s)) =>
                {
                    result.atoms.push(id.name.to_string())
                }
                AstKind::BindingIdentifier(id)
                    if id
                        .symbol_id
                        .get()
                        .is_none_or(|s| !result.owners.contains_key(&s)) =>
                {
                    result.atoms.push(id.name.to_string())
                }
                AstKind::ObjectProperty(p) => {
                    if let Some(key) = crate::aggregate::static_key(&p.key) {
                        if key == "__proto__" && !p.shorthand {
                            result
                                .atoms
                                .extend(["Object", "setPrototypeOf"].map(str::to_string));
                        }
                        result.atoms.push(key);
                    }
                }
                AstKind::ObjectMethodProperty(p) => {
                    if p.kind != ObjectMethodKind::Method {
                        result.atoms.extend(
                            [
                                "Object",
                                "defineProperty",
                                "get",
                                "set",
                                "enumerable",
                                "configurable",
                            ]
                            .map(str::to_string),
                        );
                    }
                    if let Some(key) = crate::aggregate::static_key(&p.key) {
                        result.atoms.push(key);
                    }
                }
                AstKind::BindingProperty(p) => {
                    if let Some(key) = crate::aggregate::static_key(&p.key) {
                        result.atoms.push(key);
                    }
                }
                AstKind::MethodDefinition(p) => {
                    if let Some(key) = crate::aggregate::static_key(&p.key) {
                        result.atoms.push(key);
                    }
                }
                AstKind::PropertyDefinition(p) => {
                    if let Some(key) = crate::aggregate::static_key(&p.key) {
                        result.atoms.push(key);
                    }
                }
                AstKind::AssignmentTargetPropertyProperty(p) => {
                    if let Some(key) = crate::aggregate::static_key(&p.name) {
                        result.atoms.push(key);
                    }
                }
                AstKind::ObjectExpression(object)
                    if object
                        .properties
                        .iter()
                        .any(|p| matches!(p, ObjectPropertyKind::SpreadProperty(_))) =>
                {
                    result
                        .atoms
                        .extend(["Object", "assign"].map(str::to_string));
                }
                AstKind::ForInStatement(_) => result.atoms.extend(
                    [
                        "Object",
                        "getOwnPropertyNames",
                        "getOwnPropertyDescriptor",
                        "getPrototypeOf",
                        "enumerable",
                    ]
                    .map(str::to_string),
                ),
                AstKind::ArrayPattern(_) | AstKind::ArrayAssignmentTarget(_) => result.atoms.extend(
                    [
                        "Symbol",
                        "iterator",
                        "next",
                        "done",
                        "value",
                        "return",
                        "TypeError",
                    ]
                    .map(str::to_string),
                ),
                AstKind::BindingRestElement(_) | AstKind::AssignmentTargetRest(_) => {
                    result.atoms.extend(
                        [
                            "slice",
                            "Reflect",
                            "ownKeys",
                            "Object",
                            "getOwnPropertyDescriptor",
                            "defineProperty",
                            "value",
                            "enumerable",
                            "configurable",
                            "writable",
                        ]
                        .map(str::to_string),
                    )
                }
                AstKind::BigIntLiteral(_) => result.atoms.push("BigInt".into()),
                AstKind::RegExpLiteral(_) => result.atoms.push("RegExp".into()),
                AstKind::SpreadElement(_) => result.atoms.extend(
                    [
                        "Symbol",
                        "iterator",
                        "next",
                        "done",
                        "value",
                        "TypeError",
                        "apply",
                        "Reflect",
                        "construct",
                    ]
                    .map(str::to_string),
                ),
                AstKind::BinaryExpression(e) if e.operator.as_str() == "**" => result.atoms.extend(
                    ["Math", "pow", "BigInt", "TypeError", "RangeError"].map(str::to_string),
                ),
                AstKind::AssignmentExpression(e) if e.operator.as_str() == "**=" => {
                    result.atoms.extend(
                        ["Math", "pow", "BigInt", "TypeError", "RangeError"].map(str::to_string),
                    )
                }
                _ => {}
            }
        }
        if result.functions.len() > u16::MAX as usize + 1 {
            return Err(CompileError::new("more than 65536 functions"));
        }
        for symbol in result.scoping.symbol_ids() {
            let mut writes = Vec::new();
            let mut all_refs = Vec::new();
            for r in result.scoping.get_resolved_references(symbol) {
                let span = nodes.kind(r.node_id()).span();
                all_refs.push(span);
                if r.is_write() {
                    writes.push(span);
                }
            }
            if !writes.is_empty() && result.scoping.symbol_flags(symbol).is_const_variable() {
                result.atoms.push("TypeError".into());
            }
            result.writes.insert(symbol, writes);
            result.all_refs.insert(symbol, all_refs);
        }
        result.compute_tdz(&nodes, root);
        if !result.tdz.is_empty() {
            result.atoms.push("ReferenceError".into());
        }
        result.atoms.sort();
        result.atoms.dedup();
        // Seed index types before proving array accesses, then propagate the richer
        // call-result and length facts through accumulators.
        result.numeric = opt::number_locals(&result, &nodes);
        result.facts = Facts::new(&result, &nodes);
        result.numeric = opt::number_locals(&result, &nodes);
        for (index, unit) in result.functions.iter().enumerate() {
            let Some(params) = unit.params().filter(|p| p.rest.is_some()) else {
                continue;
            };
            let mut symbol = None;
            let span = match unit {
                Unit::Function(f) => {
                    symbol = f.id.as_ref().and_then(|id| id.symbol_id.get());
                    f.span
                }
                Unit::Arrow(f) => f.span,
                _ => unreachable!(),
            };
            for node in nodes.iter() {
                if let AstKind::VariableDeclarator(d) = node.kind()
                    && d.init.as_ref().is_some_and(|e| e.span() == span)
                    && let BindingPattern::BindingIdentifier(id) = &d.id
                {
                    symbol = id.symbol_id.get();
                }
            }
            let mut arity = None;
            if let Some(symbol) = symbol {
                for reference in result.scoping.get_resolved_references(symbol) {
                    let AstKind::CallExpression(call) = nodes.parent_kind(reference.node_id())
                    else {
                        return Err(CompileError::new(
                            "rest parameters require nonescaping direct calls",
                        ));
                    };
                    if call.callee.span() != nodes.kind(reference.node_id()).span()
                        || reference.is_write()
                    {
                        return Err(CompileError::new(
                            "rest parameters require nonescaping direct calls",
                        ));
                    }
                    let count = call.arguments.len();
                    if arity.is_some_and(|n| n != count) {
                        return Err(CompileError::new(
                            "rest parameters require a single known call arity",
                        ));
                    }
                    arity = Some(count);
                }
            }
            let arity = arity.ok_or_else(|| {
                CompileError::new("rest parameters need a direct call with known arity")
            })?;
            result
                .rest_arity
                .insert(index as u16, arity.max(params.items.len()));
        }
        Ok(result)
    }

    pub fn owner(&self, scope: ScopeId) -> u16 {
        self.scoping
            .scope_ancestors(scope)
            .find_map(|s| self.function_ids.get(&s).copied())
            .unwrap_or(0)
    }

    fn capture(&mut self, mut function: u16, symbol: SymbolId) {
        let owner = self.owners[&symbol];
        while function != owner {
            let captures = &mut self.upvalues[function as usize];
            if !captures.contains(&symbol) {
                captures.push(symbol);
            }
            let scope = match self.functions[function as usize] {
                Unit::Function(f) => f.scope_id.get().unwrap(),
                Unit::Arrow(f) => f.scope_id.get().unwrap(),
                _ => break,
            };
            function = self.owner(self.scoping.scope_parent_id(scope).unwrap());
        }
    }

    pub fn symbol(&self, id: &IdentifierReference<'_>) -> Option<SymbolId> {
        id.reference_id
            .get()
            .and_then(|r| self.scoping.get_reference(r).symbol_id())
    }

    pub fn is_cell(&self, symbol: SymbolId) -> bool {
        self.captured.contains(&symbol) && !self.facts.by_value.contains(&symbol)
    }

    pub fn needs_tdz(&self, symbol: SymbolId) -> bool {
        self.tdz.contains(&symbol)
    }

    fn compute_tdz(&mut self, nodes: &oxc_semantic::AstNodes<'a>, root: ScopeId) {
        let mut decl_info = HashMap::<SymbolId, (u32, bool)>::new();
        for node in nodes.iter() {
            match node.kind() {
                AstKind::VariableDeclarator(d) => {
                    let parent = nodes.parent_node(node.id());
                    let AstKind::VariableDeclaration(decl) = parent.kind() else {
                        continue;
                    };
                    if decl.kind == VariableDeclarationKind::Var {
                        continue;
                    }
                    let grandparent = nodes.parent_kind(parent.id());
                    let (init_done_pos, in_switch) = match grandparent {
                        AstKind::ForInStatement(fi) => (fi.right.span().end, false),
                        AstKind::SwitchCase(_) => (d.span.end, true),
                        _ => (d.span.end, false),
                    };
                    let id_span = d.id.span();
                    for symbol in self.scoping.symbol_ids() {
                        let s_span = self.scoping.symbol_span(symbol);
                        if s_span.start >= id_span.start && s_span.end <= id_span.end {
                            decl_info.insert(symbol, (init_done_pos, in_switch));
                        }
                    }
                }
                AstKind::Class(c) if c.r#type == ClassType::ClassDeclaration => {
                    if let Some(symbol) = c.id.as_ref().and_then(|id| id.symbol_id.get()) {
                        let in_switch =
                            matches!(nodes.parent_kind(node.id()), AstKind::SwitchCase(_));
                        decl_info.insert(symbol, (c.span.end, in_switch));
                    }
                }
                AstKind::FormalParameter(p) => {
                    let p_span = p.pattern.span();
                    for symbol in self.scoping.symbol_ids() {
                        let s_span = self.scoping.symbol_span(symbol);
                        if s_span.start >= p_span.start && s_span.end <= p_span.end {
                            decl_info.insert(symbol, (p.span.end, false));
                        }
                    }
                }
                _ => {}
            }
        }
        let mut root_promotions = Vec::new();
        for (symbol, (init_done_pos, in_switch)) in decl_info {
            let scope = self.scoping.symbol_scope_id(symbol);
            if scope == root {
                let mut needs = false;
                for r in self.scoping.get_resolved_references(symbol) {
                    let r_span = nodes.kind(r.node_id()).span();
                    let r_fn = self.owner(r.scope_id());
                    if r_fn == 0 {
                        if r_span.start < init_done_pos {
                            needs = true;
                            break;
                        }
                    } else if let Unit::Function(f) = self.functions[r_fn as usize]
                        && let Some(fn_sym) = f.id.as_ref().and_then(|id| id.symbol_id.get())
                        && self.all_refs.get(&fn_sym).is_some_and(|refs| {
                            refs.iter().any(|s| s.start < init_done_pos)
                        })
                    {
                        needs = true;
                        break;
                    } else if match self.functions[r_fn as usize] {
                        Unit::Arrow(f) => f.span.start < init_done_pos,
                        Unit::Function(f) => f.span.start < init_done_pos,
                        _ => false,
                    } {
                        needs = true;
                        break;
                    }
                }
                if needs {
                    root_promotions.push(symbol);
                    self.tdz.insert(symbol);
                }
                continue;
            }
            let Some(&owner) = self.owners.get(&symbol) else {
                continue;
            };
            let mut needs = false;
            for r in self.scoping.get_resolved_references(symbol) {
                if in_switch {
                    needs = true;
                    break;
                }
                let r_span = nodes.kind(r.node_id()).span();
                let r_fn = self.owner(r.scope_id());
                if r_fn == owner {
                    if r_span.start < init_done_pos {
                        needs = true;
                        break;
                    }
                } else {
                    let mut cur = r_fn;
                    while cur != owner {
                        let before_or_hoisted = match self.functions[cur as usize] {
                            Unit::Function(f) => {
                                f.r#type == FunctionType::FunctionDeclaration
                                    || f.span.start < init_done_pos
                            }
                            Unit::Arrow(f) => f.span.start < init_done_pos,
                            _ => true,
                        };
                        if before_or_hoisted {
                            needs = true;
                            break;
                        }
                        let fn_scope = match self.functions[cur as usize] {
                            Unit::Function(f) => f.scope_id.get().unwrap(),
                            Unit::Arrow(f) => f.scope_id.get().unwrap(),
                            _ => break,
                        };
                        cur = self.owner(self.scoping.scope_parent_id(fn_scope).unwrap());
                    }
                    if needs {
                        break;
                    }
                }
            }
            if needs {
                self.tdz.insert(symbol);
            }
        }
        for symbol in root_promotions {
            self.owners.insert(symbol, 0);
            let ref_scopes = self
                .scoping
                .get_resolved_references(symbol)
                .map(|r| r.scope_id())
                .collect::<Vec<_>>();
            for s in ref_scopes {
                let func = self.owner(s);
                if func != 0 {
                    self.captured.insert(symbol);
                    self.capture(func, symbol);
                }
            }
        }
    }

    pub fn atom_names(&self) -> impl Iterator<Item = String> + '_ {
        self.atoms.iter().cloned()
    }
}
