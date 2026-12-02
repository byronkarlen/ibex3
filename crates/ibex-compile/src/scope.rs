//! Resolved binding identities, transitive captures, and whole-function number facts.

use std::collections::{HashMap, HashSet};

use oxc_ast::{AstKind, ast::*};
use oxc_semantic::{ScopeId, Scoping, Semantic, SymbolId};
use oxc_span::{GetSpan, Span};

use crate::{CompileError, Result, facts::Facts, opt};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ResumableKind {
    Generator,
    Async,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ResumableInfo {
    pub kind: ResumableKind,
    pub driver_id: u16,
    pub uses_this: bool,
    pub needs_spill: bool,
    pub defer_params: bool,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct GenHelpers {
    pub iter_self: u16,
    pub gen_return: u16,
    pub gen_throw: u16,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct AsyncHelpers {
    pub run: u16,
    pub executor: u16,
    pub step: u16,
    pub fulfilled: u16,
    pub rejected: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PrivateKind {
    Field,
    Method,
    Getter,
    Setter,
    Accessor,
}

#[derive(Clone, Debug)]
pub(crate) struct PrivateMember {
    pub name: String,
    pub is_static: bool,
    pub kind: PrivateKind,
    pub getter_slot: Option<u16>,
    pub setter_slot: Option<u16>,
}

pub(crate) struct ClassInfo<'a> {
    pub class: &'a Class<'a>,
    pub owner_fn: u16,
    pub ctor_fn: u16,
    pub has_heritage: bool,
    pub init_fn: Option<u16>,
    pub static_field_fns: HashMap<usize, u16>,
    pub static_blocks: Vec<u16>,
    pub privates: Vec<PrivateMember>,
    pub has_instance_privates: bool,
    pub has_static_privates: bool,
    pub computed_key_slots: HashMap<usize, u16>,
    pub is_simple: bool,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct MethodClassCtx {
    pub class_id: u16,
    pub is_static: bool,
}

#[derive(Clone, Debug)]
pub(crate) enum ImportTarget {
    Named { dep_mod: usize, remote_name: String },
    Namespace { dep_mod: usize },
}

#[derive(Clone, Debug)]
pub(crate) enum ModuleExport {
    Local { exported_name: String, symbol: SymbolId },
    DefaultExpr,
    Indirect { exported_name: String, dep_mod: usize, remote_name: String },
    Namespace { exported_name: String, dep_mod: usize },
}

#[derive(Default)]
pub(crate) struct ModulePlan {
    pub mod_id: usize,
    pub imports: HashMap<SymbolId, ImportTarget>,
    pub exports: Vec<ModuleExport>,
    pub shared_args_state: bool,
}

#[derive(Clone, Copy)]
pub(crate) enum Unit<'a> {
    Script(&'a Program<'a>),
    Function(&'a Function<'a>),
    Arrow(&'a ArrowFunctionExpression<'a>),
    EmptyConstructor(&'a Class<'a>),
    DerivedEmptyConstructor(u16),
    ClassFieldInit(u16),
    ClassStaticField(u16, u16),
    ClassStaticBlock(u16, u16),
    ArgsPrepare,
    ResumableDriver(u16),
    IterSelf,
    GenReturn,
    GenThrow,
    AsyncRun,
    AsyncExecutor,
    AsyncStep,
    AsyncFulfilled,
    AsyncRejected,
    ModuleExportGetter(u16),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) enum SynthId {
    /// Module-wide `[callee, args_arr, prepare_fn]` side-channel for `arguments`.
    ArgsState,
    /// Self-closure identity cell for a function that inspects `arguments`.
    SelfClosure(u16),
    /// Implicit `arguments` binding owned by non-arrow function `u16`.
    FnArguments(u16),
    /// State-machine state cell for resumable function `u16`.
    ResumableState(u16),
    /// Generator re-entrancy guard cell for generator `u16`.
    ResumableRunning(u16),
    /// Persistent expression/finally spill array for resumable function `u16`.
    ResumableSpill(u16),
    /// Captured `this` value for non-arrow resumable function `u16`.
    ResumableThis(u16),
    /// Deferred raw incoming parameter `param_idx` for async function `outer_id`.
    AsyncRawParam(u16, u16),
    /// Deferred raw rest array for async function `outer_id`.
    AsyncRawRest(u16),
    /// Superclass constructor cell for class `class_id`.
    ClassBase(u16),
    /// Class constructor cell for static private brand check of `class_id`.
    ClassCtor(u16),
    /// Instance field initializer closure cell for `class_id`.
    ClassInit(u16),
    /// Non-reflectable `WeakMap` brand/record storage cell for instance `#private` members.
    ClassBrand(u16),
    /// Private method / accessor / static private field cell `(class_id, slot)`.
    ClassPrivate(u16, u16),
    /// Pre-evaluated `ToPropertyKey` computed key cell `(class_id, key_slot)`.
    ClassComputedKey(u16, u16),
    /// Checked `this` cell for derived constructor `ctor_fn_id`.
    DerivedThis(u16),
    /// Multi-file module namespace array `[ns_0, ..., ns_{M-1}]` passed to `mod_init_m`.
    ModulesArray,
    /// Cell holding anonymous `export default <expr>` value in a multi-file module.
    ModuleDefault,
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
            Self::DerivedEmptyConstructor(_) => "<class>",
            Self::ClassFieldInit(_) => "<fields>",
            Self::ClassStaticField(_, _) => "<static_field>",
            Self::ClassStaticBlock(_, _) => "<static_block>",
            Self::ArgsPrepare => "<args_prepare>",
            Self::ResumableDriver(_) => "<driver>",
            Self::IterSelf => "[Symbol.iterator]",
            Self::GenReturn => "return",
            Self::GenThrow => "throw",
            Self::AsyncRun => "<async_run>",
            Self::AsyncExecutor => "<async_executor>",
            Self::AsyncStep => "<async_step>",
            Self::AsyncFulfilled => "<async_fulfilled>",
            Self::AsyncRejected => "<async_rejected>",
            Self::ModuleExportGetter(_) => "<export_get>",
        }
    }

    pub fn is_arrow(self) -> bool {
        matches!(self, Self::Arrow(_))
    }

    pub fn fixed_signature(self) -> Option<(u16, u16)> {
        match self {
            Self::ArgsPrepare => Some((4, 0)),
            Self::IterSelf => Some((0, 0)),
            Self::GenReturn | Self::GenThrow => Some((1, 1)),
            Self::AsyncRun => Some((1, 0)),
            Self::AsyncExecutor => Some((2, 1)),
            Self::AsyncStep => Some((2, 5)),
            Self::AsyncFulfilled | Self::AsyncRejected => Some((1, 1)),
            _ => None,
        }
    }
}

pub(crate) struct Analysis<'a> {
    pub scoping: Scoping,
    pub functions: Vec<Unit<'a>>,
    pub function_ids: HashMap<ScopeId, u16>,
    pub fn_names: HashMap<u16, String>,
    pub classes: Vec<ClassInfo<'a>>,
    pub class_ids: HashMap<u32, u16>,
    pub ctor_class: HashMap<u16, u16>,
    pub fn_class_ctx: HashMap<u16, MethodClassCtx>,
    pub derived_this_target: HashMap<u16, u16>,
    pub private_refs: HashMap<u32, (u16, u16)>,
    pub max_ctor_arity: usize,
    pub is_module: bool,
    pub module_id: usize,
    pub module_imports: HashMap<SymbolId, ImportTarget>,
    pub module_exports: Vec<(ModuleExport, u16)>,
    pub has_module_default_synth: bool,
    pub shared_args_state: bool,
    pub owners: HashMap<SymbolId, u16>,
    pub captured: HashSet<SymbolId>,
    pub upvalues: Vec<Vec<SymbolId>>,
    pub synth_owners: HashMap<SynthId, u16>,
    pub synth_cells: HashSet<SynthId>,
    pub synth_upvalues: Vec<Vec<SynthId>>,
    pub fns_using_arguments: HashSet<u16>,
    pub fn_arguments_target: HashMap<u16, u16>,
    pub uses_arguments: bool,
    pub args_prepare_fn: Option<u16>,
    pub resumable: HashMap<u16, ResumableInfo>,
    pub gen_helpers: Option<GenHelpers>,
    pub async_helpers: Option<AsyncHelpers>,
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
        Self::new_with_module(program, semantic, None)
    }

    pub fn new_with_module(
        program: &'a Program<'a>,
        semantic: Semantic<'a>,
        module_plan: Option<ModulePlan>,
    ) -> Result<Self> {
        let is_module = module_plan.is_some();
        let (module_id, module_imports, raw_exports, shared_args_state) = match module_plan {
            Some(p) => (p.mod_id, p.imports, p.exports, p.shared_args_state),
            None => (0, HashMap::new(), Vec::new(), false),
        };
        let (scoping, nodes) = semantic.into_scoping_and_nodes();
        let root = scoping.root_scope_id();
        let mut functions = vec![Unit::Script(program)];
        let mut function_ids = HashMap::from([(root, 0)]);
        let mut fn_names = HashMap::new();
        for node in nodes.iter() {
            match node.kind() {
                AstKind::Function(f) if f.body.is_some() => {
                    if functions.len() > u16::MAX as usize {
                        return Err(CompileError::new("more than 65536 functions"));
                    }
                    if let Some(scope) = f.scope_id.get() {
                        let id = functions.len() as u16;
                        function_ids.insert(scope, id);
                        functions.push(Unit::Function(f));
                        match nodes.parent_kind(node.id()) {
                            AstKind::MethodDefinition(m) => {
                                if m.kind == MethodDefinitionKind::Constructor {
                                    // Will be named after class in analyze_classes if available.
                                    fn_names.insert(id, "constructor".to_string());
                                } else if let Some(k) = crate::aggregate::static_key(&m.key) {
                                    let prefix = match m.kind {
                                        MethodDefinitionKind::Get => "get ",
                                        MethodDefinitionKind::Set => "set ",
                                        _ => "",
                                    };
                                    fn_names.insert(id, format!("{prefix}{k}"));
                                } else if let PropertyKey::PrivateIdentifier(p) = &m.key {
                                    fn_names.insert(id, format!("#{}", p.name));
                                }
                            }
                            AstKind::ObjectMethodProperty(m) => {
                                if let Some(k) = crate::aggregate::static_key(&m.key) {
                                    fn_names.insert(id, k);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                AstKind::ArrowFunctionExpression(f) => {
                    if functions.len() > u16::MAX as usize {
                        return Err(CompileError::new("more than 65536 functions"));
                    }
                    if let Some(scope) = f.scope_id.get() {
                        function_ids.insert(scope, functions.len() as u16);
                        functions.push(Unit::Arrow(f));
                    }
                }
                _ => continue,
            }
        }
        let mut result = Self {
            upvalues: vec![Vec::new(); functions.len()],
            synth_owners: HashMap::new(),
            synth_cells: HashSet::new(),
            synth_upvalues: vec![Vec::new(); functions.len()],
            fns_using_arguments: HashSet::new(),
            fn_arguments_target: HashMap::new(),
            uses_arguments: false,
            args_prepare_fn: None,
            resumable: HashMap::new(),
            gen_helpers: None,
            async_helpers: None,
            functions,
            function_ids,
            fn_names,
            classes: Vec::new(),
            class_ids: HashMap::new(),
            ctor_class: HashMap::new(),
            fn_class_ctx: HashMap::new(),
            derived_this_target: HashMap::new(),
            private_refs: HashMap::new(),
            max_ctor_arity: nodes
                .iter()
                .filter_map(|n| match n.kind() {
                    AstKind::NewExpression(n) => Some(n.arguments.len()),
                    AstKind::Function(f) => Some(f.params.items.len()),
                    _ => None,
                })
                .max()
                .unwrap_or(0),
            scoping,
            is_module,
            module_id,
            module_imports,
            module_exports: Vec::new(),
            has_module_default_synth: false,
            shared_args_state,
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
                AstKind::MethodDefinition(m) => {
                    matches!(m.kind, MethodDefinitionKind::Get | MethodDefinitionKind::Set)
                }
                _ => false,
            }),
        };
        result.register_static_blocks(&nodes)?;
        for symbol in result.scoping.symbol_ids() {
            if result.module_imports.contains_key(&symbol) {
                continue;
            }
            let scope = result.scoping.symbol_scope_id(symbol);
            if is_module || scope != root {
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
        result.register_resumables(&nodes)?;
        for node in nodes.iter() {
            match node.kind() {
                AstKind::Class(_) => {}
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
                AstKind::ArrayPattern(_)
                | AstKind::ArrayAssignmentTarget(_)
                | AstKind::ForOfStatement(_) => result.atoms.extend(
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
                AstKind::TSEnumDeclaration(e) if !e.declare => {
                    result.atoms.push(e.id.name.to_string());
                    for m in &e.body.members {
                        match &m.id {
                            TSEnumMemberName::Identifier(id) => {
                                result.atoms.push(id.name.to_string());
                            }
                            TSEnumMemberName::String(s) | TSEnumMemberName::ComputedString(s) => {
                                result.atoms.push(s.value.display().to_string());
                            }
                            _ => {}
                        }
                    }
                }
                AstKind::TSNamespaceDeclaration(m) if !m.declare => {
                    result.atoms.push(m.id.name.to_string());
                }
                AstKind::JSXElement(el) => {
                    result
                        .atoms
                        .extend(["React", "createElement", "Object", "assign"].map(str::to_string));
                    for attr in &el.opening_element.attributes {
                        if let JSXAttributeItem::Attribute(a) = attr {
                            match &a.name {
                                JSXAttributeName::Identifier(id) => {
                                    result.atoms.push(id.name.to_string());
                                }
                                JSXAttributeName::NamespacedName(n) => {
                                    result
                                        .atoms
                                        .push(format!("{}:{}", n.namespace.name, n.name.name));
                                }
                            }
                        }
                    }
                }
                AstKind::JSXFragment(_) => {
                    result
                        .atoms
                        .extend(["React", "createElement", "Fragment"].map(str::to_string));
                }
                _ => {}
            }
        }
        result.analyze_module_bindings(&nodes, raw_exports);
        result.analyze_classes(&nodes)?;
        result.analyze_arguments(&nodes)?;
        result.finalize_class_field_captures(&nodes)?;
        if result.functions.len() > u16::MAX as usize + 1 {
            return Err(CompileError::new("more than 65536 functions"));
        }
        result.register_static_blocks(&nodes)?;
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
        result.finalize_resumables();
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

    pub fn parent_function(&self, function: u16) -> Option<u16> {
        match self.functions[function as usize] {
            Unit::Function(f) => {
                let scope = f.scope_id.get()?;
                Some(self.owner(self.scoping.scope_parent_id(scope)?))
            }
            Unit::Arrow(f) => {
                let scope = f.scope_id.get()?;
                Some(self.owner(self.scoping.scope_parent_id(scope)?))
            }
            Unit::ClassFieldInit(cid)
            | Unit::DerivedEmptyConstructor(cid)
            | Unit::ClassStaticField(cid, _)
            | Unit::ClassStaticBlock(cid, _) => Some(self.classes[cid as usize].owner_fn),
            Unit::EmptyConstructor(c) => self
                .class_ids
                .get(&c.span.start)
                .map(|&cid| self.classes[cid as usize].owner_fn),
            Unit::ModuleExportGetter(_) => Some(0),
            _ => None,
        }
    }

    pub(crate) fn add_atom(&mut self, name: impl Into<String>) {
        self.atoms.push(name.into());
    }

    pub(crate) fn add_atoms(&mut self, names: impl IntoIterator<Item = &'static str>) {
        self.atoms.extend(names.into_iter().map(str::to_string));
    }

    pub(crate) fn push_helper_unit(&mut self, unit: Unit<'a>) -> u16 {
        let id = self.functions.len() as u16;
        self.functions.push(unit);
        self.upvalues.push(Vec::new());
        self.synth_upvalues.push(Vec::new());
        id
    }

    pub(crate) fn capture_pub(&mut self, function: u16, symbol: SymbolId) {
        self.capture(function, symbol);
    }

    pub fn add_synth(&mut self, synth: SynthId, owner: u16, is_cell: bool) {
        self.synth_owners.insert(synth, owner);
        if is_cell {
            self.synth_cells.insert(synth);
        }
    }

    pub fn capture_synth(&mut self, mut function: u16, synth: SynthId) {
        let owner = self.synth_owners[&synth];
        while function != owner {
            let captures = &mut self.synth_upvalues[function as usize];
            if !captures.contains(&synth) {
                captures.push(synth);
            }
            let Some(parent) = self.parent_function(function) else {
                break;
            };
            function = parent;
        }
    }

    pub fn is_synth_cell(&self, synth: SynthId) -> bool {
        self.synth_cells.contains(&synth)
    }

    fn analyze_arguments(&mut self, nodes: &oxc_semantic::AstNodes<'a>) -> Result<()> {
        let mut arg_refs = Vec::<(u16, u16)>::new(); // (ref_fn, target_non_arrow_fn)
        for node in nodes.iter() {
            let AstKind::IdentifierReference(id) = node.kind() else {
                continue;
            };
            if id.name != "arguments" || self.symbol(id).is_some() {
                continue;
            }
            let Some(fn_scope) = self.scoping.scope_ancestors(node.scope_id()).find(|&s| {
                self.scoping.scope_flags(s).is_function() && !self.scoping.scope_flags(s).is_arrow()
            }) else {
                continue;
            };
            let Some(&target_fn) = self.function_ids.get(&fn_scope) else {
                continue;
            };
            let ref_fn = self.owner(node.scope_id());
            arg_refs.push((ref_fn, target_fn));
        }
        if arg_refs.is_empty() && !self.shared_args_state {
            return Ok(());
        }
        self.uses_arguments = true;
        if !self.shared_args_state {
            let prep_id = self.push_helper_unit(Unit::ArgsPrepare);
            self.args_prepare_fn = Some(prep_id);
        }
        self.add_synth(SynthId::ArgsState, 0, false);
        self.atoms
            .extend(["Function", "prototype", "call", "apply", "Reflect"].map(str::to_string));

        for (ref_fn, target_fn) in arg_refs {
            self.fns_using_arguments.insert(target_fn);
            self.fn_arguments_target.insert(ref_fn, target_fn);
            let synth = SynthId::FnArguments(target_fn);
            if !self.synth_owners.contains_key(&synth) {
                self.add_synth(synth, target_fn, false);
            }
            if ref_fn != target_fn {
                self.synth_cells.insert(synth);
                self.capture_synth(ref_fn, synth);
            }
        }
        let mut targets: Vec<u16> = self.fns_using_arguments.iter().copied().collect();
        targets.sort_unstable();
        for fn_id in targets {
            let mut parent = self.parent_function(fn_id).unwrap_or(0);
            if let Some(info) = self.resumable.get(&parent) {
                parent = info.driver_id;
            }
            let self_synth = SynthId::SelfClosure(fn_id);
            self.add_synth(self_synth, parent, true);
            let uvs = &mut self.synth_upvalues[fn_id as usize];
            if !uvs.contains(&self_synth) {
                uvs.push(self_synth);
            }
            self.capture_synth(fn_id, SynthId::ArgsState);
        }
        // Any function containing a CallExpression or NewExpression needs ArgsState.
        let mut callers = HashSet::new();
        for node in nodes.iter() {
            if matches!(
                node.kind(),
                AstKind::CallExpression(_) | AstKind::NewExpression(_)
            ) {
                callers.insert(self.owner(node.scope_id()));
            }
        }
        let mut callers: Vec<u16> = callers.into_iter().collect();
        callers.sort_unstable();
        for caller in callers {
            if caller != 0 {
                self.capture_synth(caller, SynthId::ArgsState);
            }
        }
        // Implicit derived constructors forward arguments when uses_arguments is active.
        let derived_empty_ctors: Vec<(u16, u16)> = self
            .functions
            .iter()
            .enumerate()
            .filter_map(|(id, unit)| match unit {
                Unit::DerivedEmptyConstructor(cid) => Some((id as u16, *cid)),
                _ => None,
            })
            .collect();
        for (fn_id, cid) in derived_empty_ctors {
            self.fns_using_arguments.insert(fn_id);
            self.fn_arguments_target.insert(fn_id, fn_id);
            let arg_synth = SynthId::FnArguments(fn_id);
            self.add_synth(arg_synth, fn_id, false);
            let mut parent = self.classes[cid as usize].owner_fn;
            if let Some(info) = self.resumable.get(&parent) {
                parent = info.driver_id;
            }
            let self_synth = SynthId::SelfClosure(fn_id);
            self.add_synth(self_synth, parent, true);
            self.synth_upvalues[fn_id as usize].push(self_synth);
            self.capture_synth(fn_id, SynthId::ArgsState);
        }
        Ok(())
    }

    fn register_resumables(&mut self, nodes: &oxc_semantic::AstNodes<'a>) -> Result<()> {
        let mut found = Vec::<(u16, ResumableKind, bool)>::new();
        for (id, &unit) in self.functions.iter().enumerate() {
            match unit {
                Unit::Function(f) if f.r#async && f.generator => {
                    return Err(CompileError::new("async generators are unsupported"));
                }
                Unit::Function(f) if f.generator => {
                    found.push((id as u16, ResumableKind::Generator, false));
                }
                Unit::Function(f) if f.r#async => {
                    let defer = f.params.items.iter().any(|p| {
                        p.initializer.is_some()
                            || !matches!(p.pattern, BindingPattern::BindingIdentifier(_))
                    }) || f.params.rest.is_some();
                    found.push((id as u16, ResumableKind::Async, defer));
                }
                Unit::Arrow(f) if f.r#async => {
                    let defer = f.params.items.iter().any(|p| {
                        p.initializer.is_some()
                            || !matches!(p.pattern, BindingPattern::BindingIdentifier(_))
                    }) || f.params.rest.is_some();
                    found.push((id as u16, ResumableKind::Async, defer));
                }
                _ => {}
            }
        }
        if found.is_empty() {
            return Ok(());
        }

        let mut uses_this_set = HashSet::<u16>::new();
        let mut needs_spill_set = HashSet::<u16>::new();
        let resumable_ids: HashSet<u16> = found.iter().map(|&(id, _, _)| id).collect();
        for node in nodes.iter() {
            let owner = self.owner(node.scope_id());
            if matches!(node.kind(), AstKind::ThisExpression(_)) {
                let mut cur = owner;
                loop {
                    if resumable_ids.contains(&cur) {
                        uses_this_set.insert(cur);
                        break;
                    }
                    if !self.functions[cur as usize].is_arrow() {
                        break;
                    }
                    let Some(p) = self.parent_function(cur) else {
                        break;
                    };
                    cur = p;
                }
            }
            if !resumable_ids.contains(&owner) {
                continue;
            }
            match node.kind() {
                AstKind::TryStatement(t) if t.finalizer.is_some() => {
                    needs_spill_set.insert(owner);
                }
                AstKind::ForInStatement(_)
                | AstKind::ForOfStatement(_)
                | AstKind::SwitchStatement(_) => {
                    needs_spill_set.insert(owner);
                }
                AstKind::YieldExpression(_) | AstKind::AwaitExpression(_) => {
                    let parent = nodes.parent_node(node.id());
                    let simple_parent = match parent.kind() {
                        AstKind::ExpressionStatement(_) | AstKind::ReturnStatement(_) => true,
                        AstKind::VariableDeclarator(d) => {
                            matches!(d.id, BindingPattern::BindingIdentifier(_))
                        }
                        AstKind::AssignmentExpression(a) => {
                            a.operator.as_str() == "="
                                && matches!(a.left, AssignmentTarget::AssignmentTargetIdentifier(_))
                                && matches!(
                                    nodes.parent_kind(parent.id()),
                                    AstKind::ExpressionStatement(_)
                                )
                        }
                        _ => false,
                    };
                    if !simple_parent {
                        needs_spill_set.insert(owner);
                    }
                }
                _ => {}
            }
        }

        let mut has_gen = false;
        let mut has_async = false;
        for (outer_id, kind, defer_params) in found {
            match kind {
                ResumableKind::Generator => has_gen = true,
                ResumableKind::Async => has_async = true,
            }
            let driver_id = self.push_helper_unit(Unit::ResumableDriver(outer_id));
            let uses_this = uses_this_set.contains(&outer_id);
            let needs_spill = needs_spill_set.contains(&outer_id);
            self.resumable.insert(
                outer_id,
                ResumableInfo {
                    kind,
                    driver_id,
                    uses_this,
                    needs_spill,
                    defer_params,
                },
            );
            // Every local symbol owned by a resumable function must be cell-backed so
            // it persists across suspensions and is shared with the driver closure.
            let owned_syms: Vec<SymbolId> = self
                .owners
                .iter()
                .filter_map(|(&sym, &owner)| (owner == outer_id).then_some(sym))
                .collect();
            for sym in owned_syms {
                self.captured.insert(sym);
            }
            self.add_synth(SynthId::ResumableState(outer_id), outer_id, true);
            if kind == ResumableKind::Generator {
                self.add_synth(SynthId::ResumableRunning(outer_id), outer_id, true);
            }
            if needs_spill {
                self.add_synth(SynthId::ResumableSpill(outer_id), outer_id, false);
            }
            if uses_this && !self.functions[outer_id as usize].is_arrow() {
                self.add_synth(SynthId::ResumableThis(outer_id), outer_id, false);
            }
            if kind == ResumableKind::Async
                && defer_params
                && let Some(params) = self.functions[outer_id as usize].params()
            {
                for i in 0..params.items.len() {
                    self.add_synth(SynthId::AsyncRawParam(outer_id, i as u16), outer_id, false);
                }
                if params.rest.is_some() {
                    self.add_synth(SynthId::AsyncRawRest(outer_id), outer_id, false);
                }
            }
        }

        if has_gen {
            let iter_self = self.push_helper_unit(Unit::IterSelf);
            let gen_return = self.push_helper_unit(Unit::GenReturn);
            let gen_throw = self.push_helper_unit(Unit::GenThrow);
            self.gen_helpers = Some(GenHelpers {
                iter_self,
                gen_return,
                gen_throw,
            });
            self.atoms.extend(
                [
                    "next",
                    "return",
                    "throw",
                    "value",
                    "done",
                    "Symbol",
                    "iterator",
                    "TypeError",
                ]
                .map(str::to_string),
            );
        }
        if has_async {
            let run = self.push_helper_unit(Unit::AsyncRun);
            let executor = self.push_helper_unit(Unit::AsyncExecutor);
            let step = self.push_helper_unit(Unit::AsyncStep);
            let fulfilled = self.push_helper_unit(Unit::AsyncFulfilled);
            let rejected = self.push_helper_unit(Unit::AsyncRejected);
            self.async_helpers = Some(AsyncHelpers {
                run,
                executor,
                step,
                fulfilled,
                rejected,
            });
            self.atoms
                .extend(["Promise", "resolve", "then", "value", "done"].map(str::to_string));
        }
        if has_gen || has_async {
            self.atoms.extend(
                ["Reflect", "ownKeys", "Object", "assign", "setPrototypeOf"].map(str::to_string),
            );
        }
        Ok(())
    }

    fn finalize_resumables(&mut self) {
        let mut pairs: Vec<(u16, ResumableInfo)> =
            self.resumable.iter().map(|(&k, &v)| (k, v)).collect();
        pairs.sort_by_key(|(k, _)| *k);
        for (outer_id, info) in pairs {
            let driver_id = info.driver_id;
            // Forward outer's symbol upvalues + all symbols owned by outer.
            let mut driver_uvs = self.upvalues[outer_id as usize].clone();
            let mut owned_syms: Vec<SymbolId> = self
                .owners
                .iter()
                .filter_map(|(&sym, &owner)| (owner == outer_id).then_some(sym))
                .collect();
            owned_syms.sort_unstable();
            for sym in owned_syms {
                if !driver_uvs.contains(&sym) {
                    driver_uvs.push(sym);
                }
            }
            self.upvalues[driver_id as usize] = driver_uvs;

            // Forward arrow_this if outer is an async arrow.
            if self.facts.arrow_this[outer_id as usize] {
                self.facts.arrow_this[driver_id as usize] = true;
            }

            // Forward outer's synthetic upvalues (except SelfClosure(outer_id)).
            let mut driver_synths: Vec<SynthId> = self.synth_upvalues[outer_id as usize]
                .iter()
                .copied()
                .filter(|&s| s != SynthId::SelfClosure(outer_id))
                .collect();

            // Capture outer's own synthetic slots needed by driver.
            let mut push_synth = |s: SynthId| {
                if !driver_synths.contains(&s) {
                    driver_synths.push(s);
                }
            };
            push_synth(SynthId::ResumableState(outer_id));
            if info.kind == ResumableKind::Generator {
                push_synth(SynthId::ResumableRunning(outer_id));
            }
            if info.needs_spill {
                push_synth(SynthId::ResumableSpill(outer_id));
            }
            if info.uses_this && !self.functions[outer_id as usize].is_arrow() {
                push_synth(SynthId::ResumableThis(outer_id));
            }
            if info.kind == ResumableKind::Async
                && info.defer_params
                && let Some(params) = self.functions[outer_id as usize].params()
            {
                for i in 0..params.items.len() {
                    push_synth(SynthId::AsyncRawParam(outer_id, i as u16));
                }
                if params.rest.is_some() {
                    push_synth(SynthId::AsyncRawRest(outer_id));
                }
            }
            if let Some(&arg_target) = self.fn_arguments_target.get(&outer_id) {
                self.fn_arguments_target.insert(driver_id, arg_target);
                let arg_synth = SynthId::FnArguments(arg_target);
                if self.synth_owners.get(&arg_synth) == Some(&outer_id) {
                    self.synth_cells.insert(arg_synth);
                    push_synth(arg_synth);
                }
            }
            if let Some(&ctx) = self.fn_class_ctx.get(&outer_id) {
                self.fn_class_ctx.insert(driver_id, ctx);
            }
            if let Some(&ctor_target) = self.derived_this_target.get(&outer_id) {
                self.derived_this_target.insert(driver_id, ctor_target);
            }
            // Forward any SynthIds owned by outer_id that represent class metadata (class defined inside async/gen).
            let mut outer_class_synths: Vec<SynthId> = self
                .synth_owners
                .iter()
                .filter_map(|(&s, &o)| {
                    (o == outer_id
                        && matches!(
                            s,
                            SynthId::ClassBase(_)
                                | SynthId::ClassCtor(_)
                                | SynthId::ClassInit(_)
                                | SynthId::ClassBrand(_)
                                | SynthId::ClassPrivate(_, _)
                                | SynthId::ClassComputedKey(_, _)
                        ))
                    .then_some(s)
                })
                .collect();
            outer_class_synths.sort();
            for s in outer_class_synths {
                push_synth(s);
            }
            self.synth_upvalues[driver_id as usize] = driver_synths;
        }
    }

    fn analyze_module_bindings(
        &mut self,
        nodes: &oxc_semantic::AstNodes<'a>,
        raw_exports: Vec<ModuleExport>,
    ) {
        if !self.is_module {
            return;
        }
        self.add_synth(SynthId::ModulesArray, 0, false);
        self.add_atoms(["Object", "defineProperty", "enumerable", "get", "TypeError"]);
        let remote_atoms: Vec<String> = self
            .module_imports
            .values()
            .filter_map(|t| match t {
                ImportTarget::Named { remote_name, .. } => Some(remote_name.clone()),
                ImportTarget::Namespace { .. } => None,
            })
            .collect();
        for name in remote_atoms {
            self.add_atom(name);
        }
        // Any function referencing an imported binding needs `SynthId::ModulesArray`.
        let mut import_users = HashSet::<u16>::new();
        for node in nodes.iter() {
            if let AstKind::IdentifierReference(id) = node.kind()
                && let Some(sym) = self.symbol(id)
                && self.module_imports.contains_key(&sym)
            {
                let f = self.owner(node.scope_id());
                if f != 0 {
                    import_users.insert(f);
                }
            }
        }
        let mut import_users: Vec<u16> = import_users.into_iter().collect();
        import_users.sort_unstable();
        for f in import_users {
            self.capture_synth(f, SynthId::ModulesArray);
        }
        // Register getter functions for every module export.
        for (idx, exp) in raw_exports.into_iter().enumerate() {
            let getter_fn = self.push_helper_unit(Unit::ModuleExportGetter(idx as u16));
            match &exp {
                ModuleExport::Local { exported_name, symbol } => {
                    self.add_atom(exported_name.clone());
                    self.captured.insert(*symbol);
                    self.upvalues[getter_fn as usize].push(*symbol);
                }
                ModuleExport::DefaultExpr => {
                    self.add_atom("default");
                    if !self.has_module_default_synth {
                        self.has_module_default_synth = true;
                        self.add_synth(SynthId::ModuleDefault, 0, true);
                    }
                    self.synth_upvalues[getter_fn as usize].push(SynthId::ModuleDefault);
                }
                ModuleExport::Indirect {
                    exported_name,
                    remote_name,
                    ..
                } => {
                    self.add_atom(exported_name.clone());
                    self.add_atom(remote_name.clone());
                    self.synth_upvalues[getter_fn as usize].push(SynthId::ModulesArray);
                }
                ModuleExport::Namespace { exported_name, .. } => {
                    self.add_atom(exported_name.clone());
                    self.synth_upvalues[getter_fn as usize].push(SynthId::ModulesArray);
                }
            }
            self.module_exports.push((exp, getter_fn));
        }
    }

    pub fn symbol(&self, id: &IdentifierReference<'_>) -> Option<SymbolId> {
        id.reference_id
            .get()
            .and_then(|r| self.scoping.get_reference(r).symbol_id())
    }

    pub fn is_cell(&self, symbol: SymbolId) -> bool {
        if self
            .owners
            .get(&symbol)
            .is_some_and(|owner| self.resumable.contains_key(owner))
        {
            return true;
        }
        if self.module_exports.iter().any(|(e, _)| matches!(e, ModuleExport::Local { symbol: s, .. } if *s == symbol)) {
            return true;
        }
        self.captured.contains(&symbol) && !self.facts.by_value.contains(&symbol)
    }

    pub fn unit_name(&self, id: u16) -> &str {
        if let Unit::ResumableDriver(outer) = self.functions[id as usize] {
            return self.unit_name(outer);
        }
        if let Some(name) = self.fn_names.get(&id) {
            return name.as_str();
        }
        match self.functions[id as usize] {
            Unit::DerivedEmptyConstructor(cid) => self.classes[cid as usize]
                .class
                .id
                .as_ref()
                .map_or("<class>", |id| id.name.as_str()),
            other => other.name(),
        }
    }

    pub fn is_derived_ctor(&self, id: u16) -> bool {
        self.ctor_class
            .get(&id)
            .is_some_and(|&cid| self.classes[cid as usize].has_heritage)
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
                        AstKind::ForOfStatement(fo) => (fo.right.span().end, false),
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
