//! Whole-module class analysis: private member resolution, heritage/super context,
//! static blocks, and field initializer capture propagation.

use std::collections::{HashMap, HashSet};

use oxc_ast::{AstKind, ast::*};
use oxc_span::GetSpan;

use crate::{
    CompileError, Result,
    aggregate::static_key,
    scope::{Analysis, ClassInfo, MethodClassCtx, PrivateKind, PrivateMember, SynthId, Unit},
};

impl<'a> Analysis<'a> {
    /// Register class IDs and `StaticBlock` scopes before `owners` computation so variables
    /// inside `static { ... }` are owned by their `Unit::ClassStaticBlock` function.
    pub(crate) fn register_static_blocks(
        &mut self,
        nodes: &oxc_semantic::AstNodes<'a>,
    ) -> Result<()> {
        let mut class_count = 0u16;
        for node in nodes.iter() {
            let AstKind::Class(c) = node.kind() else {
                continue;
            };
            let class_id = class_count;
            class_count += 1;
            let owner_fn = self.effective_owner_for_span(node.scope_id(), c.span);
            if let Some(slot) = self.class_owner_fns.get_mut(class_id as usize) {
                *slot = owner_fn;
            }
            self.class_owner_fns.push(owner_fn);
            self.class_ids.insert(c.span.start, class_id);
            let mut block_idx = 0u16;
            for element in &c.body.body {
                if let ClassElement::StaticBlock(b) = element {
                    let fn_id = self.push_helper_unit(Unit::ClassStaticBlock(class_id, block_idx));
                    if let Some(scope) = b.scope_id.get() {
                        self.function_ids.insert(scope, fn_id);
                    }
                    block_idx += 1;
                }
            }
        }
        Ok(())
    }

    /// Analyze every `Class` in the AST: build `ClassInfo`, allocate synthetic cells,
    /// propagate `super` & derived-`this` context, and resolve all `#private` references.
    pub(crate) fn analyze_classes(&mut self, nodes: &oxc_semantic::AstNodes<'a>) -> Result<()> {
        let mut has_any_class = false;
        let mut has_non_simple = false;
        let mut has_any_heritage = false;
        let mut pending_inner_name_refs =
            Vec::<(u16, oxc_semantic::ScopeId, oxc_span::Span)>::new();
        let mut super_spans = Vec::<u32>::new();
        for node in nodes.iter() {
            if let AstKind::Super(s) = node.kind() {
                super_spans.push(s.span.start);
            }
        }

        for node in nodes.iter() {
            let AstKind::Class(c) = node.kind() else {
                continue;
            };
            has_any_class = true;
            let class_id = self.class_ids[&c.span.start];
            debug_assert_eq!(self.classes.len() as u16, class_id);
            let owner_fn = self.effective_owner_for_span(node.scope_id(), c.span);
            if let Some(slot) = self.class_owner_fns.get_mut(class_id as usize) {
                *slot = owner_fn;
            }
            let has_heritage = c.heritage.is_some();
            if has_heritage {
                has_any_heritage = true;
            }

            // 1. Collect private members (merging get/set pairs).
            let mut privates = Vec::<PrivateMember>::new();
            let mut priv_index = HashMap::<String, usize>::new();
            let mut next_priv_slot = 0u16;
            let mut has_instance_privates = false;
            let mut has_static_privates = false;
            for element in &c.body.body {
                match element {
                    ClassElement::PropertyDefinition(p)
                        if !p.declare && !p.r#type.is_abstract() =>
                    {
                        if let PropertyKey::PrivateIdentifier(id) = &p.key {
                            let name = id.name.to_string();
                            self.add_atom(name.clone());
                            let slot = if p.r#static {
                                has_static_privates = true;
                                let s = next_priv_slot;
                                next_priv_slot += 1;
                                Some(s)
                            } else {
                                has_instance_privates = true;
                                None
                            };
                            let idx = privates.len();
                            priv_index.insert(name.clone(), idx);
                            privates.push(PrivateMember {
                                name,
                                is_static: p.r#static,
                                kind: PrivateKind::Field,
                                getter_slot: slot,
                                setter_slot: None,
                            });
                        }
                    }
                    ClassElement::MethodDefinition(m) if m.value.body.is_some() => {
                        if let PropertyKey::PrivateIdentifier(id) = &m.key {
                            let name = id.name.to_string();
                            if m.r#static {
                                has_static_privates = true;
                            } else {
                                has_instance_privates = true;
                            }
                            let slot = next_priv_slot;
                            next_priv_slot += 1;
                            if let Some(&idx) = priv_index.get(&name) {
                                let existing = &mut privates[idx];
                                match m.kind {
                                    MethodDefinitionKind::Get => {
                                        existing.getter_slot = Some(slot);
                                        existing.kind = PrivateKind::Accessor;
                                    }
                                    MethodDefinitionKind::Set => {
                                        existing.setter_slot = Some(slot);
                                        existing.kind = PrivateKind::Accessor;
                                    }
                                    _ => {}
                                }
                            } else {
                                let idx = privates.len();
                                priv_index.insert(name.clone(), idx);
                                let (kind, getter_slot, setter_slot) = match m.kind {
                                    MethodDefinitionKind::Get => {
                                        (PrivateKind::Getter, Some(slot), None)
                                    }
                                    MethodDefinitionKind::Set => {
                                        (PrivateKind::Setter, None, Some(slot))
                                    }
                                    _ => (PrivateKind::Method, Some(slot), None),
                                };
                                privates.push(PrivateMember {
                                    name,
                                    is_static: m.r#static,
                                    kind,
                                    getter_slot,
                                    setter_slot,
                                });
                            }
                        }
                    }
                    _ => {}
                }
            }
            // Private members use internal CallBuiltin(400..=404); no global WeakMap/Object/TypeError atoms needed.

            // 2. Determine whether class qualifies for compact Phase 1 fast path.
            let has_param_props = c.body.body.iter().any(|e| match e {
                ClassElement::MethodDefinition(m)
                    if m.kind == MethodDefinitionKind::Constructor =>
                {
                    m.value
                        .params
                        .items
                        .iter()
                        .any(|p| p.accessibility.is_some() || p.readonly || p.r#override)
                }
                _ => false,
            });
            let uses_super = super_spans
                .iter()
                .any(|&pos| c.span.start <= pos && pos < c.span.end);
            let mut has_inner_name_refs = false;
            if c.r#type == ClassType::ClassDeclaration
                && let Some(sym) = c.id.as_ref().and_then(|id| id.symbol_id.get())
            {
                for r in self.scoping.get_resolved_references(sym) {
                    let r_span = nodes.kind(r.node_id()).span();
                    if c.span.start <= r_span.start && r_span.end <= c.span.end {
                        has_inner_name_refs = true;
                        self.class_inner_refs.insert(r_span.start, class_id);
                        pending_inner_name_refs.push((class_id, r.scope_id(), r_span));
                    }
                }
            }
            let is_simple = !has_heritage
                && !has_param_props
                && !uses_super
                && !has_inner_name_refs
                && c.body.body.iter().all(|e| match e {
                    ClassElement::MethodDefinition(m) => {
                        matches!(
                            m.kind,
                            MethodDefinitionKind::Method | MethodDefinitionKind::Constructor
                        ) && static_key(&m.key).is_some()
                    }
                    ClassElement::TSIndexSignature(_) => true,
                    _ => false,
                });
            if !is_simple {
                has_non_simple = true;
            }

            // 3. Collect pre-registered static blocks.
            let mut static_blocks = Vec::new();
            for element in &c.body.body {
                if let ClassElement::StaticBlock(b) = element
                    && let Some(scope) = b.scope_id.get()
                {
                    static_blocks.push(self.function_ids[&scope]);
                }
            }

            // 4. Find or synthesize constructor.
            let explicit_ctor = c.body.body.iter().find_map(|e| match e {
                ClassElement::MethodDefinition(m)
                    if m.kind == MethodDefinitionKind::Constructor && m.value.body.is_some() =>
                {
                    m.value.scope_id.get().map(|s| self.function_ids[&s])
                }
                _ => None,
            });
            let inferred_cls_name = if c.id.is_none() {
                inferred_binding_name(nodes, node.id())
            } else {
                None
            };
            let (ctor_fn, has_explicit_ctor) = if let Some(id) = explicit_ctor {
                if let Some(name) = &c.id {
                    self.fn_names.insert(id, name.name.to_string());
                } else if let Some(name) = inferred_cls_name {
                    self.fn_names.insert(id, name);
                }
                (id, true)
            } else if has_heritage {
                let id = self.push_helper_unit(Unit::DerivedEmptyConstructor(class_id));
                if let Some(name) = inferred_cls_name {
                    self.fn_names.insert(id, name);
                }
                (id, false)
            } else {
                let id = self.push_helper_unit(Unit::EmptyConstructor(c));
                if let Some(name) = inferred_cls_name {
                    self.fn_names.insert(id, name);
                }
                (id, false)
            };
            self.ctor_class.insert(ctor_fn, class_id);

            // 5. Computed key slots for non-simple classes.
            let mut computed_key_slots = HashMap::new();
            if !is_simple {
                let mut next_k = 0u16;
                for (elem_idx, element) in c.body.body.iter().enumerate() {
                    let key = match element {
                        ClassElement::MethodDefinition(m)
                            if m.kind != MethodDefinitionKind::Constructor
                                && m.value.body.is_some() =>
                        {
                            &m.key
                        }
                        ClassElement::PropertyDefinition(p)
                            if !p.declare && !p.r#type.is_abstract() =>
                        {
                            &p.key
                        }
                        _ => continue,
                    };
                    if !matches!(key, PropertyKey::PrivateIdentifier(_))
                        && static_key(key).is_none()
                    {
                        computed_key_slots.insert(elem_idx, next_k);
                        self.add_synth(SynthId::ClassComputedKey(class_id, next_k), owner_fn, true);
                        next_k += 1;
                    }
                }
            }

            // 6. Instance field initializer & static field initializer functions.
            let has_instance_fields = c.body.body.iter().any(|e| {
                matches!(e, ClassElement::PropertyDefinition(p) if !p.r#static && !p.declare && !p.r#type.is_abstract())
            });
            let init_fn = if has_instance_fields || has_instance_privates {
                let id = self.push_helper_unit(Unit::ClassFieldInit(class_id));
                self.add_synth(SynthId::ClassInit(class_id), owner_fn, true);
                Some(id)
            } else {
                None
            };

            let mut static_field_fns = HashMap::new();
            for (elem_idx, element) in c.body.body.iter().enumerate() {
                if let ClassElement::PropertyDefinition(p) = element
                    && p.r#static
                    && !p.declare
                    && !p.r#type.is_abstract()
                    && p.value.is_some()
                {
                    let sf_id =
                        self.push_helper_unit(Unit::ClassStaticField(class_id, elem_idx as u16));
                    static_field_fns.insert(elem_idx, sf_id);
                }
            }

            // 7. Register class-level synthetic cells.
            if has_heritage && has_explicit_ctor {
                self.add_synth(SynthId::DerivedThis(ctor_fn), ctor_fn, true);
                self.add_synth(SynthId::DerivedRawThis(ctor_fn), ctor_fn, false);
                self.derived_this_target.insert(ctor_fn, ctor_fn);
            }
            if has_instance_privates {
                self.add_synth(SynthId::ClassBrand(class_id), owner_fn, true);
            }
            if has_static_privates || has_heritage || uses_super || has_inner_name_refs {
                self.add_synth(SynthId::ClassCtor(class_id), owner_fn, true);
            }
            for slot in 0..next_priv_slot {
                self.add_synth(SynthId::ClassPrivate(class_id, slot), owner_fn, true);
            }

            self.classes.push(ClassInfo {
                class: c,
                owner_fn,
                ctor_fn,
                has_heritage,
                init_fn,
                static_field_fns,
                static_blocks,
                privates,
                has_instance_privates,
                computed_key_slots,
                is_simple,
            });
        }

        for (cid, r_scope, r_span) in pending_inner_name_refs {
            let ref_fn = self.effective_owner_for_span(r_scope, r_span);
            self.capture_synth(ref_fn, SynthId::ClassCtor(cid));
        }

        // 8. Wire captures for ClassCtor, init_fn, computed keys, methods, static blocks, static fields.
        for class_id in 0..self.classes.len() as u16 {
            let has_ctor_cell = self
                .synth_owners
                .contains_key(&SynthId::ClassCtor(class_id));
            let ctor_fn = self.classes[class_id as usize].ctor_fn;
            let init_fn = self.classes[class_id as usize].init_fn;
            let has_inst_priv = self.classes[class_id as usize].has_instance_privates;
            let static_blocks = self.classes[class_id as usize].static_blocks.clone();
            let static_field_fns: Vec<u16> = self.classes[class_id as usize]
                .static_field_fns
                .values()
                .copied()
                .collect();
            let computed_slots = self.classes[class_id as usize].computed_key_slots.clone();
            let class = self.classes[class_id as usize].class;

            self.fn_class_ctx.insert(
                ctor_fn,
                MethodClassCtx {
                    class_id,
                    is_static: false,
                },
            );
            if has_ctor_cell {
                self.capture_synth(ctor_fn, SynthId::ClassCtor(class_id));
            }
            if let Some(init_id) = init_fn {
                self.capture_synth(ctor_fn, SynthId::ClassInit(class_id));
                if has_inst_priv {
                    self.capture_synth(init_id, SynthId::ClassBrand(class_id));
                }
                self.fn_class_ctx.insert(
                    init_id,
                    MethodClassCtx {
                        class_id,
                        is_static: false,
                    },
                );
                if has_ctor_cell {
                    self.capture_synth(init_id, SynthId::ClassCtor(class_id));
                }
                for (elem_idx, element) in class.body.body.iter().enumerate() {
                    if matches!(element, ClassElement::PropertyDefinition(p) if !p.r#static && !p.declare && !p.r#type.is_abstract())
                        && let Some(&kslot) = computed_slots.get(&elem_idx)
                    {
                        self.capture_synth(init_id, SynthId::ClassComputedKey(class_id, kslot));
                    }
                }
            }
            for element in &class.body.body {
                if let ClassElement::MethodDefinition(m) = element
                    && m.kind != MethodDefinitionKind::Constructor
                    && m.value.body.is_some()
                    && let Some(scope) = m.value.scope_id.get()
                {
                    let m_fn = self.function_ids[&scope];
                    self.fn_class_ctx.insert(
                        m_fn,
                        MethodClassCtx {
                            class_id,
                            is_static: m.r#static,
                        },
                    );
                    if has_ctor_cell {
                        self.capture_synth(m_fn, SynthId::ClassCtor(class_id));
                    }
                }
            }
            for sb_fn in static_blocks {
                self.fn_class_ctx.insert(
                    sb_fn,
                    MethodClassCtx {
                        class_id,
                        is_static: true,
                    },
                );
                if has_ctor_cell {
                    self.capture_synth(sb_fn, SynthId::ClassCtor(class_id));
                }
            }
            for sf_fn in static_field_fns {
                self.fn_class_ctx.insert(
                    sf_fn,
                    MethodClassCtx {
                        class_id,
                        is_static: true,
                    },
                );
                if has_ctor_cell {
                    self.capture_synth(sf_fn, SynthId::ClassCtor(class_id));
                }
            }
        }

        // 8b. Record immutable self-bindings for named FunctionExpressions & ClassExpressions,
        // and wire `[[HomeObject]]` for object literal methods/accessors using `super`.
        for node in nodes.iter() {
            match node.kind() {
                AstKind::Function(f)
                    if f.r#type == FunctionType::FunctionExpression && f.body.is_some() =>
                {
                    if let Some(id) = &f.id
                        && let Some(sym) = id.symbol_id.get()
                    {
                        self.immutable_fn_names.insert(sym);
                    }
                }
                AstKind::Class(c) if c.r#type == ClassType::ClassExpression => {
                    if let Some(id) = &c.id
                        && let Some(sym) = id.symbol_id.get()
                    {
                        self.immutable_fn_names.insert(sym);
                    }
                }
                _ => {}
            }
        }
        if !super_spans.is_empty() {
            for node in nodes.iter() {
                let AstKind::ObjectExpression(obj) = node.kind() else {
                    continue;
                };
                if !super_spans
                    .iter()
                    .any(|&pos| obj.span.start <= pos && pos < obj.span.end)
                {
                    continue;
                }
                let mut method_fns = Vec::new();
                for prop in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(p) = prop
                        && (p.method || p.kind != PropertyKind::Init)
                        && let Expression::FunctionExpression(f) = &p.value
                        && let Some(scope) = f.scope_id.get()
                        && let Some(&m_fn) = self.function_ids.get(&scope)
                    {
                        method_fns.push(m_fn);
                    }
                }
                if !method_fns.is_empty() {
                    let owner = self.effective_owner_for_span(node.scope_id(), obj.span);
                    self.obj_home_spans.insert(obj.span.start);
                    self.add_synth(SynthId::HomeObject(obj.span.start), owner, true);
                    for m_fn in method_fns {
                        self.fn_home_obj.insert(m_fn, obj.span.start);
                        self.capture_synth(m_fn, SynthId::HomeObject(obj.span.start));
                    }
                }
            }
        }

        // 9. Propagate `fn_class_ctx`, `fn_home_obj`, and `derived_this_target` into nested arrows
        // (including arrows inside instance/static field initializers).
        for id in 0..self.functions.len() as u16 {
            if !self.functions[id as usize].is_arrow() {
                continue;
            }
            let mut cur = id;
            while let Some(parent) = self.effective_parent_function(cur) {
                if let Some(&ctor_fn) = self.derived_this_target.get(&parent) {
                    self.derived_this_target.insert(id, ctor_fn);
                    self.capture_synth(id, SynthId::DerivedThis(ctor_fn));
                    self.capture_synth(id, SynthId::DerivedRawThis(ctor_fn));
                    if let Some(&cid) = self.ctor_class.get(&ctor_fn) {
                        if self.synth_owners.contains_key(&SynthId::ClassCtor(cid)) {
                            self.capture_synth(id, SynthId::ClassCtor(cid));
                        }
                        if self.classes[cid as usize].init_fn.is_some() {
                            self.capture_synth(id, SynthId::ClassInit(cid));
                        }
                    }
                }
                if let Some(&ctx) = self.fn_class_ctx.get(&parent) {
                    self.fn_class_ctx.insert(id, ctx);
                    if self
                        .synth_owners
                        .contains_key(&SynthId::ClassCtor(ctx.class_id))
                    {
                        self.capture_synth(id, SynthId::ClassCtor(ctx.class_id));
                    }
                }
                if let Some(&home_span) = self.fn_home_obj.get(&parent) {
                    self.fn_home_obj.insert(id, home_span);
                    self.capture_synth(id, SynthId::HomeObject(home_span));
                }
                if !self.functions[parent as usize].is_arrow() {
                    break;
                }
                cur = parent;
            }
        }

        // 9b. Wire lexical `new.target` capture for arrow functions referencing `new.target`.
        for node in nodes.iter() {
            if let AstKind::NewTarget(nt) = node.kind() {
                let f_id = self.effective_owner_for_span(node.scope_id(), nt.span);
                if !self.functions[f_id as usize].is_arrow() {
                    continue;
                }
                let mut cur = f_id;
                while let Some(parent) = self.effective_parent_function(cur) {
                    if !self.functions[parent as usize].is_arrow() {
                        self.add_synth(SynthId::ArrowNewTarget(parent), parent, false);
                        self.capture_synth(f_id, SynthId::ArrowNewTarget(parent));
                        self.fn_new_target.insert(f_id, parent);
                        break;
                    }
                    cur = parent;
                }
            }
        }

        // 10. Resolve every `PrivateFieldExpression` and `PrivateInExpression`.
        for node in nodes.iter() {
            let (span, name) = match node.kind() {
                AstKind::PrivateFieldExpression(e) => (e.span, e.field.name.as_str()),
                AstKind::PrivateInExpression(e) => (e.span, e.left.name.as_str()),
                _ => continue,
            };
            let (owner_cid, priv_idx) = self
                .classes
                .iter()
                .enumerate()
                .filter_map(|(cid, info)| {
                    if info.class.span.start <= span.start && info.class.span.end >= span.end {
                        info.privates
                            .iter()
                            .position(|p| p.name == name)
                            .map(|pidx| {
                                (
                                    cid as u16,
                                    pidx as u16,
                                    info.class.span.end - info.class.span.start,
                                )
                            })
                    } else {
                        None
                    }
                })
                .min_by_key(|&(_, _, len)| len)
                .map(|(cid, pidx, _)| (cid, pidx))
                .ok_or_else(|| CompileError::new(format!("unresolved private member #{name}")))?;

            self.private_refs.insert(span.start, (owner_cid, priv_idx));
            let ref_fn = self.effective_owner_for_span(node.scope_id(), span);
            let member = &self.classes[owner_cid as usize].privates[priv_idx as usize];
            let is_static = member.is_static;
            let getter_slot = member.getter_slot;
            let setter_slot = member.setter_slot;
            if is_static {
                self.capture_synth(ref_fn, SynthId::ClassCtor(owner_cid));
            } else {
                self.capture_synth(ref_fn, SynthId::ClassBrand(owner_cid));
            }
            if let Some(s) = getter_slot {
                self.capture_synth(ref_fn, SynthId::ClassPrivate(owner_cid, s));
            }
            if let Some(s) = setter_slot {
                self.capture_synth(ref_fn, SynthId::ClassPrivate(owner_cid, s));
            }
        }

        // 11. Reserve atoms for class runtime helpers.
        if has_any_class {
            self.add_atoms(["prototype", "constructor"]);
        }
        let _ = has_non_simple;
        if has_any_heritage
            || !self.fn_home_obj.is_empty()
            || nodes.iter().any(|n| matches!(n.kind(), AstKind::Super(_)))
        {
            self.add_atoms([
                "Object",
                "Function",
                "prototype",
                "getPrototypeOf",
                "Reflect",
                "get",
                "set",
                "apply",
            ]);
        }
        Ok(())
    }

    /// Returns the effective lowering function for an AST node: if the node lies directly
    /// inside an instance/static `PropertyDefinition.value` (not inside a deeper function),
    /// returns `ClassFieldInit` or `ClassStaticField` instead of `class.owner_fn`.
    pub(crate) fn effective_owner_for_span(
        &self,
        scope_id: oxc_semantic::ScopeId,
        span: oxc_span::Span,
    ) -> u16 {
        let base_owner = self.owner(scope_id);
        let base_fn_span = match self.functions.get(base_owner as usize) {
            Some(Unit::Function(f)) => Some(f.span),
            Some(Unit::Arrow(f)) => Some(f.span),
            Some(Unit::ClassStaticBlock(ci, ei)) => self.classes.get(*ci as usize).and_then(|c| {
                c.class
                    .body
                    .body
                    .iter()
                    .filter_map(|e| match e {
                        ClassElement::StaticBlock(b) => Some(b.span),
                        _ => None,
                    })
                    .nth(*ei as usize)
            }),
            _ => None,
        };
        // Find the innermost PropertyDefinition whose value contains `span` and does not
        // strictly enclose a deeper user function `base_owner`.
        let mut best: Option<(u32, u16)> = None;
        for info in &self.classes {
            for (elem_idx, element) in info.class.body.body.iter().enumerate() {
                let ClassElement::PropertyDefinition(p) = element else {
                    continue;
                };
                let Some(init) = &p.value else { continue };
                let init_span = init.span();
                if init_span.start <= span.start && span.end <= init_span.end {
                    if let Some(fs) = base_fn_span
                        && init_span.start <= fs.start
                        && fs.end <= init_span.end
                    {
                        continue;
                    }
                    let field_fn = if p.r#static {
                        info.static_field_fns.get(&elem_idx).copied()
                    } else {
                        info.init_fn
                    };
                    if let Some(fn_id) = field_fn {
                        let len = init_span.end - init_span.start;
                        if best.is_none_or(|(b_len, _)| len < b_len) {
                            best = Some((len, fn_id));
                        }
                    }
                }
            }
        }
        best.map_or(base_owner, |(_, fn_id)| fn_id)
    }

    /// Ensure `ClassFieldInit` and `ClassStaticField` capture all user symbols
    /// and nested closure upvalues referenced inside `PropertyDefinition.value` initializers.
    pub(crate) fn finalize_class_field_captures(
        &mut self,
        nodes: &oxc_semantic::AstNodes<'a>,
    ) -> Result<()> {
        if self.classes.is_empty() {
            return Ok(());
        }
        // Build list of (field_fn_id, class_owner_fn, init_span).
        let mut field_spans = Vec::<(u16, u16, oxc_span::Span)>::new();
        for info in &self.classes {
            for (elem_idx, element) in info.class.body.body.iter().enumerate() {
                let ClassElement::PropertyDefinition(p) = element else {
                    continue;
                };
                let Some(init) = &p.value else { continue };
                let field_fn = if p.r#static {
                    info.static_field_fns.get(&elem_idx).copied()
                } else {
                    info.init_fn
                };
                if let Some(fn_id) = field_fn {
                    field_spans.push((fn_id, info.owner_fn, init.span()));
                }
            }
        }
        if field_spans.is_empty() {
            return Ok(());
        }
        field_spans.sort_unstable_by_key(|(_, _, s)| s.start);
        let mut max_end_prefix = Vec::with_capacity(field_spans.len());
        let mut running_end = 0u32;
        for &(_, _, s) in &field_spans {
            running_end = running_end.max(s.end);
            max_end_prefix.push(running_end);
        }

        let mut sym_captures = Vec::<(u16, u16, oxc_semantic::SymbolId)>::new();
        let mut modules_arr_fns = HashSet::<u16>::new();
        let mut nested_fns_in_fields = Vec::<(u16, u16)>::new(); // (field_fn, nested_fn)

        for node in nodes.iter() {
            if !matches!(
                node.kind(),
                AstKind::IdentifierReference(_)
                    | AstKind::CallExpression(_)
                    | AstKind::NewExpression(_)
                    | AstKind::Function(_)
                    | AstKind::ArrowFunctionExpression(_)
                    | AstKind::StaticBlock(_)
            ) {
                continue;
            }
            let span = node.kind().span();
            let hi = field_spans.partition_point(|(_, _, s)| s.start <= span.start);
            let mut best: Option<(u16, u16, u32)> = None;
            let mut idx = hi;
            while idx > 0 && max_end_prefix[idx - 1] >= span.end {
                idx -= 1;
                let (fn_id, owner_fn, s) = field_spans[idx];
                if s.end >= span.end {
                    let len = s.end - s.start;
                    if best.is_none_or(|(_, _, blen)| len < blen) {
                        best = Some((fn_id, owner_fn, len));
                    }
                }
            }
            let Some((field_fn, class_owner, _)) = best else {
                continue;
            };
            match node.kind() {
                AstKind::IdentifierReference(id) => {
                    if let Some(sym) = self.symbol(id) {
                        if self.module_imports.contains_key(&sym) {
                            modules_arr_fns.insert(field_fn);
                        } else if let Some(&sym_owner) = self.owners.get(&sym) {
                            let ref_owner = self.owner(node.scope_id());
                            if ref_owner == class_owner || sym_owner == class_owner {
                                sym_captures.push((field_fn, class_owner, sym));
                            }
                        }
                    } else if self.injected_globals.contains_key(id.name.as_str()) {
                        modules_arr_fns.insert(field_fn);
                    }
                }
                AstKind::Function(f) if f.body.is_some() => {
                    if let Some(scope) = f.scope_id.get()
                        && let Some(&nested_id) = self.function_ids.get(&scope)
                        && matches!(
                            self.parent_function(nested_id),
                            Some(p) if p == class_owner || p == field_fn
                        )
                    {
                        nested_fns_in_fields.push((field_fn, nested_id));
                    }
                }
                AstKind::ArrowFunctionExpression(f) => {
                    if let Some(scope) = f.scope_id.get()
                        && let Some(&nested_id) = self.function_ids.get(&scope)
                        && matches!(
                            self.parent_function(nested_id),
                            Some(p) if p == class_owner || p == field_fn
                        )
                    {
                        nested_fns_in_fields.push((field_fn, nested_id));
                    }
                }
                AstKind::StaticBlock(b) => {
                    if let Some(scope) = b.scope_id.get()
                        && let Some(&nested_id) = self.function_ids.get(&scope)
                        && matches!(
                            self.parent_function(nested_id),
                            Some(p) if p == class_owner || p == field_fn
                        )
                    {
                        nested_fns_in_fields.push((field_fn, nested_id));
                    }
                }
                _ => {}
            }
        }

        for (field_fn, class_owner, sym) in sym_captures {
            self.captured.insert(sym);
            let uvs = &mut self.upvalues[field_fn as usize];
            if !uvs.contains(&sym) {
                uvs.push(sym);
            }
            if self.owners[&sym] != class_owner {
                self.capture_pub(class_owner, sym);
            }
        }
        for field_fn in modules_arr_fns {
            self.capture_synth(field_fn, SynthId::ModulesArray);
        }
        for (field_fn, nested_id) in nested_fns_in_fields {
            let class_owner = self.parent_function(field_fn).unwrap_or(0);
            let nested_uvs = self.upvalues[nested_id as usize].clone();
            for sym in nested_uvs {
                if self.owners.get(&sym) == Some(&field_fn) {
                    continue;
                }
                let uvs = &mut self.upvalues[field_fn as usize];
                if !uvs.contains(&sym) {
                    uvs.push(sym);
                }
                if self.owners.get(&sym) != Some(&class_owner) {
                    self.capture_pub(class_owner, sym);
                }
            }
            let nested_synths = self.synth_upvalues[nested_id as usize].clone();
            for synth in nested_synths {
                self.capture_synth(field_fn, synth);
            }
        }
        Ok(())
    }
}

/// Infer ES2024 `SetFunctionName` binding name from enclosing `AssignmentPattern`,
/// `VariableDeclarator`, `AssignmentExpression`, or `ObjectProperty` (unwrapping parens).
pub(crate) fn inferred_binding_name<'a>(
    nodes: &oxc_semantic::AstNodes<'a>,
    mut id: oxc_semantic::NodeId,
) -> Option<String> {
    loop {
        let parent_id = nodes.parent_id(id);
        if parent_id == id {
            return None;
        }
        match nodes.kind(parent_id) {
            AstKind::ParenthesizedExpression(_) => id = parent_id,
            AstKind::AssignmentPattern(p) => {
                return match &p.left {
                    BindingPattern::BindingIdentifier(b) => Some(b.name.to_string()),
                    _ => None,
                };
            }
            AstKind::FormalParameter(p) => {
                return match &p.pattern {
                    BindingPattern::BindingIdentifier(b) => Some(b.name.to_string()),
                    _ => None,
                };
            }
            AstKind::AssignmentTargetWithDefault(p) => {
                return match &p.binding {
                    AssignmentTarget::AssignmentTargetIdentifier(b) => Some(b.name.to_string()),
                    _ => None,
                };
            }
            AstKind::AssignmentTargetPropertyIdentifier(p) => {
                return Some(p.binding.name.to_string());
            }
            AstKind::VariableDeclarator(d) => {
                return match &d.id {
                    BindingPattern::BindingIdentifier(b) => Some(b.name.to_string()),
                    _ => None,
                };
            }
            AstKind::AssignmentExpression(a)
                if matches!(
                    a.operator,
                    AssignmentOperator::Assign
                        | AssignmentOperator::LogicalAnd
                        | AssignmentOperator::LogicalOr
                        | AssignmentOperator::LogicalNullish
                ) =>
            {
                return match &a.left {
                    AssignmentTarget::AssignmentTargetIdentifier(b)
                        if a.span.start == b.span.start =>
                    {
                        Some(b.name.to_string())
                    }
                    _ => None,
                };
            }
            AstKind::PropertyDefinition(p) => {
                let child_span = nodes.kind(id).span();
                if p.value.as_ref().is_some_and(|v| v.span() == child_span) {
                    if let PropertyKey::PrivateIdentifier(pr) = &p.key {
                        return Some(format!("#{}", pr.name));
                    }
                    return crate::aggregate::static_key(&p.key);
                }
                return None;
            }
            AstKind::ObjectProperty(m) => {
                // Only infer property key name when node is the property value (not a computed key),
                // and skip `__proto__` (ES2024 13.2.5.5). Prefix accessors with `get ` / `set `.
                let child_span = nodes.kind(id).span();
                if m.value.span() == child_span {
                    let k = crate::aggregate::static_key(&m.key)?;
                    return match m.kind {
                        PropertyKind::Get => Some(format!("get {k}")),
                        PropertyKind::Set => Some(format!("set {k}")),
                        PropertyKind::Init => {
                            if !m.computed && !m.method && !m.shorthand && k == "__proto__" {
                                None
                            } else {
                                Some(k)
                            }
                        }
                    };
                }
                return None;
            }
            AstKind::MethodDefinition(m) => {
                let child_span = nodes.kind(id).span();
                if m.value.span() == child_span
                    && matches!(
                        m.kind,
                        MethodDefinitionKind::Get | MethodDefinitionKind::Set
                    )
                {
                    let k = crate::aggregate::static_key(&m.key)?;
                    return Some(if m.kind == MethodDefinitionKind::Get {
                        format!("get {k}")
                    } else {
                        format!("set {k}")
                    });
                }
                return None;
            }
            _ => return None,
        }
    }
}

/// Compute `FunctionMeta::flags` (class ctor, argc, async, generator, non-ctor, and ES2024 `.length`).
pub(crate) fn compute_fn_flags(
    unit: Unit<'_>,
    is_ctor: bool,
    is_derived_ctor: bool,
    is_non_ctor: bool,
    needs_argc: bool,
    num_params: u16,
) -> u16 {
    let mut fn_flags: u16 = 0;
    if is_ctor
        || matches!(
            unit,
            Unit::EmptyConstructor(_) | Unit::DerivedEmptyConstructor(_)
        )
    {
        fn_flags |= ibex_bc::FUNC_FLAG_CLASS_CTOR;
    }
    if is_derived_ctor || matches!(unit, Unit::DerivedEmptyConstructor(_)) {
        fn_flags |= ibex_bc::FUNC_FLAG_DERIVED_CTOR;
    }
    if is_non_ctor || matches!(unit, Unit::Arrow(_)) {
        fn_flags |= ibex_bc::FUNC_FLAG_NON_CONSTRUCTOR;
    }
    if needs_argc {
        fn_flags |= ibex_bc::FUNC_FLAG_NEEDS_ARGC;
    }
    match unit {
        Unit::Function(f) => {
            if f.r#async {
                fn_flags |= ibex_bc::FUNC_FLAG_ASYNC | ibex_bc::FUNC_FLAG_NON_CONSTRUCTOR;
                if !f.generator {
                    fn_flags |= ibex_bc::FUNC_FLAG_NO_PROTOTYPE;
                }
            }
            if f.generator {
                fn_flags |= ibex_bc::FUNC_FLAG_GENERATOR | ibex_bc::FUNC_FLAG_NON_CONSTRUCTOR;
            }
            if is_non_ctor {
                fn_flags |= ibex_bc::FUNC_FLAG_NON_CONSTRUCTOR;
                if !f.generator {
                    fn_flags |= ibex_bc::FUNC_FLAG_NO_PROTOTYPE;
                }
            }
            let spec_len = f
                .params
                .items
                .iter()
                .take_while(|p| {
                    p.initializer.is_none()
                        && !matches!(p.pattern, BindingPattern::AssignmentPattern(_))
                })
                .count()
                .min(255) as u16;
            if spec_len != num_params {
                fn_flags |= ibex_bc::FUNC_FLAG_HAS_SPEC_LENGTH
                    | (spec_len << ibex_bc::FUNC_SPEC_LENGTH_SHIFT);
            }
        }
        Unit::Arrow(f) => {
            fn_flags |= ibex_bc::FUNC_FLAG_NON_CONSTRUCTOR | ibex_bc::FUNC_FLAG_NO_PROTOTYPE;
            if f.r#async {
                fn_flags |= ibex_bc::FUNC_FLAG_ASYNC;
            }
            let spec_len = f
                .params
                .items
                .iter()
                .take_while(|p| {
                    p.initializer.is_none()
                        && !matches!(p.pattern, BindingPattern::AssignmentPattern(_))
                })
                .count()
                .min(255) as u16;
            if spec_len != num_params {
                fn_flags |= ibex_bc::FUNC_FLAG_HAS_SPEC_LENGTH
                    | (spec_len << ibex_bc::FUNC_SPEC_LENGTH_SHIFT);
            }
        }
        Unit::ResumableDriver(_)
        | Unit::IterSelf
        | Unit::GenReturn
        | Unit::GenThrow
        | Unit::AsyncRun
        | Unit::AsyncExecutor
        | Unit::AsyncStep
        | Unit::AsyncFulfilled
        | Unit::AsyncRejected
        | Unit::AsyncGenNext
        | Unit::AsyncGenReturn
        | Unit::AsyncGenThrow
        | Unit::AsyncGenRun
        | Unit::AsyncGenExecutor
        | Unit::AsyncGenStep
        | Unit::ModuleExportGetter(_) => {
            fn_flags |= ibex_bc::FUNC_FLAG_NON_CONSTRUCTOR | ibex_bc::FUNC_FLAG_NO_PROTOTYPE;
        }
        _ => {}
    }
    fn_flags
}
