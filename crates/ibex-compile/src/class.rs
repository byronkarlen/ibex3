//! Direct AST/IR lowering for ES2024 classes, `super`, static blocks, accessors,
//! TypeScript parameter properties, and unforgeable internal-builtin `#private` members.
//!
//! @ref LLP 0005.003#step-1--reverse-pipeline-direct-lowering-green-at-every-step — AST-direct classes and private fields
//! @ref LLP 0006.005#phase-0-prerequisites-two-live-lockdown-gaps-in-ibex3-fix-first — OCap internal BuiltinId #private lowering

use ibex_bc::Opcode;
use oxc_ast::ast::*;

use crate::{
    CompileError, Result,
    aggregate::static_key,
    lower::{Key, Lower},
    scope::{MethodClassCtx, PrivateKind, SynthId},
};

pub(crate) const BUILTIN_OBJECT_ASSIGN: u16 = 14;
pub(crate) const BUILTIN_OBJECT_FREEZE: u16 = 16;
pub(crate) const BUILTIN_REFLECT_OWN_KEYS: u16 = 256;
pub(crate) const BUILTIN_OBJECT_SET_PROTO: u16 = 261;
pub(crate) const BUILTIN_REGEXP_CTOR: u16 = 170;
pub(crate) const BUILTIN_OBJECT_DEFINE_PROP: u16 = 262;
pub(crate) const BUILTIN_PRIVATE_BRAND_NEW: u16 = 400;
pub(crate) const BUILTIN_PRIVATE_BRAND_INIT: u16 = 401;
pub(crate) const BUILTIN_PRIVATE_BRAND_GET: u16 = 402;
pub(crate) const BUILTIN_PRIVATE_BRAND_HAS: u16 = 403;
pub(crate) const BUILTIN_INTERNAL_THROW_TYPE_ERROR: u16 = 404;
pub(crate) const BUILTIN_HOST_CAP_RESOLVE: u16 = 405;
pub(crate) const BUILTIN_INTERNAL_BYTES_FROM_HEX: u16 = 406;
pub(crate) const BUILTIN_OBJECT_REST: u16 = 407;
pub(crate) const BUILTIN_IS_FAST_ARRAY: u16 = 408;
pub(crate) const BUILTIN_REGEXP_LIT_TEST: u16 = 410;
pub(crate) const BUILTIN_ARRAY_APPEND_ITERABLE: u16 = 411;
pub(crate) const BUILTIN_CALL_SUPER: u16 = 412;
pub(crate) const BUILTIN_CALL_SUPER_SPREAD: u16 = 413;
pub(crate) const BUILTIN_CALL_ARGC: u16 = 414;
pub(crate) const BUILTIN_HARDEN_EXPORT_GRAPH: u16 = 570;
pub(crate) const BUILTIN_ITER_OPEN: u16 = 575;
pub(crate) const BUILTIN_ITER_STEP: u16 = 576;
pub(crate) const BUILTIN_ITER_CLOSE: u16 = 577;
pub(crate) const BUILTIN_ITER_CLOSE_SUPPRESS: u16 = 578;
pub(crate) const BUILTIN_ITER_REST: u16 = 579;
pub(crate) const BUILTIN_DEFINE_PROP_FAST: u16 = 580;
pub(crate) const BUILTIN_CHECK_NOT_NULLISH: u16 = 581;

impl<'a> Lower<'_, '_, 'a> {
    /// Emit `Opcode::CallBuiltin` directly to an internal VM builtin ID (bypassing `globalThis`).
    pub(crate) fn call_builtin(&mut self, dst: u8, bid: u16, args: &[u8]) -> Result<()> {
        let [lo, hi] = bid.to_le_bytes();
        if args.is_empty() {
            self.emit(Opcode::CallBuiltin, &[dst, lo, hi, 0, 0]);
        } else if (args[0] as usize) + args.len() <= 255
            && args.windows(2).all(|w| w[1] == w[0].wrapping_add(1))
        {
            self.emit(Opcode::CallBuiltin, &[dst, lo, hi, args[0], args.len() as u8]);
        } else {
            let mark = self.mark();
            let base = self.alloc_n(args.len())?;
            for (i, &arg) in args.iter().enumerate() {
                self.mov(base + i as u8, arg);
            }
            self.emit(Opcode::CallBuiltin, &[dst, lo, hi, base, args.len() as u8]);
            self.release(mark);
        }
        Ok(())
    }

    /// Throw a genuine internal `TypeError` via `BuiltinId::InternalThrowTypeError` (`404`),
    /// completely independent of `globalThis.TypeError`.
    pub(crate) fn throw_internal_type_error(&mut self, msg: &str) -> Result<()> {
        let mark = self.mark();
        let msg_reg = self.alloc()?;
        self.string(msg_reg, msg);
        let ign = self.alloc()?;
        self.call_builtin(ign, BUILTIN_INTERNAL_THROW_TYPE_ERROR, &[msg_reg])?;
        self.release(mark);
        Ok(())
    }
    /// Throw `TypeError` if `val` is `null` or `undefined` via fast internal `CheckNotNullish` (`581`).
    pub(crate) fn check_not_nullish(&mut self, val: u8) -> Result<()> {
        let mark = self.mark();
        let ign = self.alloc()?;
        self.call_builtin(ign, BUILTIN_CHECK_NOT_NULLISH, &[val])?;
        self.release(mark);
        Ok(())
    }

    /// Emit `if (is_object_or_fn(val)) goto is_obj` without clobbering `val`.
    pub(crate) fn branch_is_object_or_fn(
        &mut self,
        val: u8,
        is_obj: crate::ir::Label,
    ) -> Result<()> {
        let mark = self.mark();
        let not_obj = self.ir.label();
        let tmp = self.alloc()?;
        let tag = self.alloc()?;
        self.emit(Opcode::LoadNull, &[tmp]);
        self.ir.branch(Opcode::JStrictEq, &[val, tmp], not_obj);
        self.emit(Opcode::TypeOf, &[tag, val]);
        self.string(tmp, "object");
        self.ir.branch(Opcode::JStrictEq, &[tag, tmp], is_obj);
        self.string(tmp, "function");
        self.ir.branch(Opcode::JStrictEq, &[tag, tmp], is_obj);
        self.ir.bind(not_obj);
        self.release(mark);
        Ok(())
    }

    /// Convert a `Key` (`Id` or `Register`) into a runtime string/symbol register.
    fn key_to_reg(&mut self, key: &Key) -> Result<u8> {
        match *key {
            Key::Register(reg) => Ok(reg),
            Key::Id(atom) => {
                let reg = self.alloc()?;
                let [a, b] = atom.to_le_bytes();
                self.emit(Opcode::LoadStr, &[reg, a, b, 0, 0]);
                Ok(reg)
            }
        }
    }

    /// Evaluate a computed property key and coerce via `ToPropertyKey` (`Reflect.ownKeys({[k]:0})[0]`).
    fn eval_property_key(&mut self, key_expr: &Expression<'a>, dst: u8) -> Result<()> {
        let mark = self.mark();
        let raw = self.expr(key_expr)?;
        let obj = self.alloc()?;
        self.emit(Opcode::NewObject, &[obj, 1]);
        let zero = self.alloc()?;
        self.emit(Opcode::LoadZero, &[zero]);
        self.emit(Opcode::PutByVal, &[obj, raw, zero]);
        let keys = self.alloc()?;
        self.call_builtin(keys, BUILTIN_REFLECT_OWN_KEYS, &[obj])?;
        self.emit(Opcode::GetByVal, &[dst, keys, zero]);
        self.release(mark);
        Ok(())
    }

    /// Define a property descriptor via internal `DefinePropFast` (zero JS descriptor allocation,
    /// immune to `globalThis.Object` tampering).
    pub(crate) fn define_class_prop(
        &mut self,
        target: u8,
        key: u8,
        field_name: &str,
        value: u8,
        enumerable: bool,
        writable: Option<bool>,
    ) -> Result<()> {
        let mark = self.mark();
        let mut mask: i8 = 2; // configurable = true
        if enumerable {
            mask |= 1;
        }
        match field_name {
            "get" => mask |= 8,
            "set" => mask |= 16,
            _ => {
                if writable == Some(true) {
                    mask |= 4;
                }
            }
        }
        let flags = self.alloc()?;
        self.emit(Opcode::LoadI8, &[flags, mask as u8]);
        let ign = self.alloc()?;
        self.call_builtin(ign, BUILTIN_DEFINE_PROP_FAST, &[target, key, value, flags])?;
        self.release(mark);
        Ok(())
    }

    /// Lower a `ClassDeclaration` or `ClassExpression` directly to IR.
    pub fn class(&mut self, class: &Class<'a>, dst: u8) -> Result<()> {
        if !class.decorators.is_empty() {
            return Err(CompileError::new("class decorators are unsupported"));
        }
        let class_id = self.analysis.class_ids[&class.span.start];
        let info = &self.analysis.classes[class_id as usize];

        if info.is_simple {
            // Compact Phase 1 path for ordinary method-only classes without heritage/fields/privates.
            self.closure(dst, info.ctor_fn)?;
            if let Some(binding) = &class.id {
                self.init_binding(binding.symbol_id.get(), binding.name.as_str(), dst)?;
            }
            let prototype = self.alloc()?;
            self.emit(Opcode::NewObject, &[prototype, 4]);
            let pk = self.alloc()?;
            self.string(pk, "prototype");
            self.define_class_prop(dst, pk, "value", prototype, false, Some(false))?;
            let ck = self.alloc()?;
            self.string(ck, "constructor");
            self.define_class_prop(prototype, ck, "value", dst, false, Some(true))?;
            let mark = self.mark();
            for element in &class.body.body {
                match element {
                    ClassElement::MethodDefinition(method)
                        if method.kind == MethodDefinitionKind::Constructor
                            || method.value.body.is_none() => {}
                    ClassElement::MethodDefinition(method) => {
                        let key = self.property_key(&method.key)?;
                        let key_reg = self.key_to_reg(&key)?;
                        let closure = self.alloc()?;
                        self.closure(
                            closure,
                            self.analysis.function_ids[&method.value.scope_id.get().unwrap()],
                        )?;
                        let target = if method.r#static { dst } else { prototype };
                        let (field_name, writable) = match method.kind {
                            MethodDefinitionKind::Get => ("get", None),
                            MethodDefinitionKind::Set => ("set", None),
                            _ => ("value", Some(true)),
                        };
                        self.define_class_prop(target, key_reg, field_name, closure, false, writable)?;
                    }
                    ClassElement::TSIndexSignature(_) => {}
                    _ => {}
                }
                self.release(mark);
            }
            return Ok(());
        }

        let mark = self.mark();
        let has_heritage = info.has_heritage;
        let has_inst_priv = info.has_instance_privates;
        let has_stat_priv = info.has_static_privates;
        let ctor_fn = info.ctor_fn;
        let init_fn = info.init_fn;

        // Allocate fresh synthetic cells per class evaluation so repeated evaluations of a class
        // in a loop/factory never overwrite an earlier class's `super` base, brand, or privates.
        let mut class_synths: Vec<SynthId> = self
            .analysis
            .synth_owners
            .keys()
            .copied()
            .filter(|s| {
                matches!(
                    *s,
                    SynthId::ClassBase(cid)
                        | SynthId::ClassCtor(cid)
                        | SynthId::ClassInit(cid)
                        | SynthId::ClassBrand(cid)
                        | SynthId::ClassPrivate(cid, _)
                        | SynthId::ClassComputedKey(cid, _)
                        if cid == class_id
                ) && self.analysis.is_synth_cell(*s)
            })
            .collect();
        class_synths.sort();
        let class_header_suspends = self.is_resumable()
            && (class
                .heritage
                .as_ref()
                .is_some_and(|h| crate::resumable::expr_suspends(&h.expression))
                || class.body.body.iter().any(|el| match el {
                    ClassElement::MethodDefinition(m) => {
                        m.key.as_expression().is_some_and(crate::resumable::expr_suspends)
                    }
                    ClassElement::PropertyDefinition(p) => {
                        p.key.as_expression().is_some_and(crate::resumable::expr_suspends)
                    }
                    _ => false,
                }));
        let mut swapped_upvals: Vec<(SynthId, u8)> = Vec::new();
        for synth in class_synths {
            let boxed = self.is_synth_array_boxed(synth);
            if let Some(&reg) = self.synth_locals.get(&synth) {
                let m = self.mark();
                let undef = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undef]);
                self.emit_cell_new(reg, undef, boxed)?;
                self.release(m);
            } else if let Some(&slot) = self.frame_spill.synths.get(&synth) {
                let m = self.mark();
                let undef = self.alloc()?;
                let cell = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undef]);
                self.emit_cell_new(cell, undef, boxed)?;
                self.write_frame_spill(slot, cell)?;
                self.release(m);
            } else if self.is_resumable()
                && !class_header_suspends
                && let Some(&old_reg) = self.synth_upvalues.get(&synth)
            {
                let fresh = self.alloc()?;
                let m = self.mark();
                let undef = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undef]);
                self.emit_cell_new(fresh, undef, boxed)?;
                self.release(m);
                self.synth_upvalues.insert(synth, fresh);
                swapped_upvals.push((synth, old_reg));
            }
        }

        // 1. Evaluate heritage (superclass) expression if present.
        let base_reg = if let Some(heritage) = &class.heritage {
            let b = self.expr(&heritage.expression)?;
            self.store_synth(SynthId::ClassBase(class_id), b)?;
            Some(b)
        } else {
            None
        };

        // 2. Allocate unforgeable internal brand storage if class has instance privates.
        if has_inst_priv {
            let wm_mark = self.mark();
            let wm = self.alloc()?;
            self.call_builtin(wm, BUILTIN_PRIVATE_BRAND_NEW, &[])?;
            self.store_synth(SynthId::ClassBrand(class_id), wm)?;
            self.release(wm_mark);
        }

        // 3. Evaluate all computed property keys once at class definition time (in source order).
        let computed_slots = self.analysis.classes[class_id as usize]
            .computed_key_slots
            .clone();
        for (elem_idx, element) in class.body.body.iter().enumerate() {
            let Some(&key_slot) = computed_slots.get(&elem_idx) else {
                continue;
            };
            let key = match element {
                ClassElement::MethodDefinition(m) => &m.key,
                ClassElement::PropertyDefinition(p) => &p.key,
                _ => continue,
            };
            if let Some(expr) = key.as_expression() {
                let k_mark = self.mark();
                let k = self.alloc()?;
                self.eval_property_key(expr, k)?;
                self.store_synth(SynthId::ClassComputedKey(class_id, key_slot), k)?;
                self.release(k_mark);
            }
        }

        // 4. Create constructor closure, prototype, and link inheritance chain.
        if let Some(init_id) = init_fn {
            let im = self.mark();
            let init_cl = self.alloc()?;
            self.closure(init_cl, init_id)?;
            self.store_synth(SynthId::ClassInit(class_id), init_cl)?;
            self.release(im);
        }

        self.closure(dst, ctor_fn)?;
        if has_stat_priv {
            self.store_synth(SynthId::ClassCtor(class_id), dst)?;
        }

        let prototype = self.alloc()?;
        self.emit(Opcode::NewObject, &[prototype, 4]);
        {
            let pm = self.mark();
            let pk = self.alloc()?;
            self.string(pk, "prototype");
            self.define_class_prop(dst, pk, "value", prototype, false, Some(false))?;
            let ck = self.alloc()?;
            self.string(ck, "constructor");
            self.define_class_prop(prototype, ck, "value", dst, false, Some(true))?;
            self.release(pm);
        }

        if let Some(base) = base_reg {
            let hm = self.mark();
            let base_proto = self.alloc()?;
            let null_reg = self.alloc()?;
            self.emit(Opcode::LoadNull, &[null_reg]);
            let is_null = self.ir.label();
            let after_bp = self.ir.label();
            self.ir.branch(Opcode::JStrictEq, &[base, null_reg], is_null);
            self.get_id(base_proto, base, "prototype")?;
            self.ir.jump(after_bp);
            self.ir.bind(is_null);
            self.emit(Opcode::LoadNull, &[base_proto]);
            self.ir.bind(after_bp);
            let ign = self.alloc()?;
            self.call_builtin(ign, BUILTIN_OBJECT_SET_PROTO, &[prototype, base_proto])?;
            self.call_builtin(ign, BUILTIN_OBJECT_SET_PROTO, &[dst, base])?;
            self.release(hm);
        }

        // 5. Define methods, accessors, and private methods/accessors.
        let elem_mark = self.mark();
        for (elem_idx, element) in class.body.body.iter().enumerate() {
            let ClassElement::MethodDefinition(method) = element else {
                continue;
            };
            if method.kind == MethodDefinitionKind::Constructor || method.value.body.is_none() {
                continue;
            }
            let fn_id = self.analysis.function_ids[&method.value.scope_id.get().unwrap()];
            let closure = self.alloc()?;
            self.closure(closure, fn_id)?;

            if let PropertyKey::PrivateIdentifier(id) = &method.key {
                let priv_member = self.analysis.classes[class_id as usize]
                    .privates
                    .iter()
                    .find(|p| p.name == id.name.as_str())
                    .unwrap();
                let slot = match method.kind {
                    MethodDefinitionKind::Set => priv_member.setter_slot.unwrap(),
                    _ => priv_member.getter_slot.unwrap(),
                };
                self.store_synth(SynthId::ClassPrivate(class_id, slot), closure)?;
            } else {
                let key_reg = if let Some(&key_slot) = computed_slots.get(&elem_idx) {
                    let k = self.alloc()?;
                    self.load_synth(k, SynthId::ClassComputedKey(class_id, key_slot))?;
                    k
                } else {
                    let name = static_key(&method.key).unwrap();
                    let k = self.alloc()?;
                    self.string(k, &name);
                    k
                };
                let target = if method.r#static { dst } else { prototype };
                let (field_name, writable) = match method.kind {
                    MethodDefinitionKind::Get => ("get", None),
                    MethodDefinitionKind::Set => ("set", None),
                    _ => ("value", Some(true)),
                };
                self.define_class_prop(target, key_reg, field_name, closure, false, writable)?;
            }
            self.release(elem_mark);
        }

        // 6. Bind class identifier before static initializers run.
        if let Some(binding) = &class.id {
            self.init_binding(binding.symbol_id.get(), binding.name.as_str(), dst)?;
        }

        // 7. Run static field initializers and static blocks in exact declaration order.
        let mut static_block_cursor = 0usize;
        for (elem_idx, element) in class.body.body.iter().enumerate() {
            match element {
                ClassElement::PropertyDefinition(field)
                    if field.r#static && !field.declare && !field.r#type.is_abstract() =>
                {
                    let val = self.alloc()?;
                    if let Some(&init_fn_id) =
                        self.analysis.classes[class_id as usize]
                            .static_field_fns
                            .get(&elem_idx)
                    {
                        let fn_reg = self.alloc()?;
                        self.closure(fn_reg, init_fn_id)?;
                        self.call_registers(val, fn_reg, Some(dst), &[])?;
                    } else {
                        self.emit(Opcode::LoadUndef, &[val]);
                    }
                    if let PropertyKey::PrivateIdentifier(id) = &field.key {
                        let slot = self.analysis.classes[class_id as usize]
                            .privates
                            .iter()
                            .find(|p| p.name == id.name.as_str())
                            .unwrap()
                            .getter_slot
                            .unwrap();
                        self.store_synth(SynthId::ClassPrivate(class_id, slot), val)?;
                    } else {
                        let key_reg = if let Some(&key_slot) = computed_slots.get(&elem_idx) {
                            let k = self.alloc()?;
                            self.load_synth(k, SynthId::ClassComputedKey(class_id, key_slot))?;
                            k
                        } else {
                            let name = static_key(&field.key).unwrap();
                            let k = self.alloc()?;
                            self.string(k, &name);
                            k
                        };
                        self.define_class_prop(dst, key_reg, "value", val, true, Some(true))?;
                    }
                    self.release(elem_mark);
                }
                ClassElement::StaticBlock(_) => {
                    let block_fn_id =
                        self.analysis.classes[class_id as usize].static_blocks[static_block_cursor];
                    static_block_cursor += 1;
                    let fn_reg = self.alloc()?;
                    self.closure(fn_reg, block_fn_id)?;
                    let ign = self.alloc()?;
                    self.call_registers(ign, fn_reg, Some(dst), &[])?;
                    self.release(elem_mark);
                }
                _ => {}
            }
        }

        let _ = has_heritage;
        for (synth, old_reg) in swapped_upvals {
            self.synth_upvalues.insert(synth, old_reg);
        }
        self.release(mark);
        Ok(())
    }

    /// Compile `Unit::ClassFieldInit(class_id)` — initializes WeakMap private brand +
    /// private instance fields + public instance fields with `this = instance`.
    pub(crate) fn compile_class_field_init(&mut self, class_id: u16) -> Result<()> {
        let class = self.analysis.classes[class_id as usize].class;
        let has_inst_priv = self.analysis.classes[class_id as usize].has_instance_privates;
        let computed_slots = self.analysis.classes[class_id as usize]
            .computed_key_slots
            .clone();

        let this_reg = self.alloc()?;
        self.emit(Opcode::LoadThis, &[this_reg]);

        let priv_rec = if has_inst_priv {
            let wm = self.alloc()?;
            self.load_synth(wm, SynthId::ClassBrand(class_id))?;
            let rec = self.alloc()?;
            self.call_builtin(rec, BUILTIN_PRIVATE_BRAND_INIT, &[wm, this_reg])?;
            Some(rec)
        } else {
            None
        };

        let mark = self.mark();
        for (elem_idx, element) in class.body.body.iter().enumerate() {
            let ClassElement::PropertyDefinition(field) = element else {
                continue;
            };
            if field.r#static || field.declare || field.r#type.is_abstract() {
                continue;
            }
            let val = self.alloc()?;
            if let Some(init) = &field.value {
                self.expr_into(init, val)?;
            } else {
                self.emit(Opcode::LoadUndef, &[val]);
            }
            if let PropertyKey::PrivateIdentifier(id) = &field.key {
                let rec = priv_rec.unwrap();
                self.put_id(rec, id.name.as_str(), val)?;
            } else if let Some(&key_slot) = computed_slots.get(&elem_idx) {
                let k = self.alloc()?;
                self.load_synth(k, SynthId::ClassComputedKey(class_id, key_slot))?;
                self.define_class_prop(this_reg, k, "value", val, true, Some(true))?;
            } else {
                let name = static_key(&field.key).unwrap();
                if !self.define_own_id(this_reg, &name, val)? {
                    let k = self.alloc()?;
                    self.string(k, &name);
                    self.define_class_prop(this_reg, k, "value", val, true, Some(true))?;
                }
            }
            self.release(mark);
        }
        self.emit(Opcode::RetUndef, &[]);
        Ok(())
    }

    /// Compile `Unit::ClassStaticField(class_id, elem_idx)`.
    pub(crate) fn compile_class_static_field(
        &mut self,
        class_id: u16,
        elem_idx: u16,
    ) -> Result<()> {
        let class = self.analysis.classes[class_id as usize].class;
        let ClassElement::PropertyDefinition(field) = &class.body.body[elem_idx as usize] else {
            unreachable!()
        };
        if let Some(init) = &field.value {
            let val = self.expr(init)?;
            self.emit(Opcode::Ret, &[val]);
        } else {
            self.emit(Opcode::RetUndef, &[]);
        }
        Ok(())
    }

    /// Compile `Unit::ClassStaticBlock(class_id, block_idx)`.
    pub(crate) fn compile_class_static_block(
        &mut self,
        class_id: u16,
        block_idx: u16,
    ) -> Result<()> {
        let class = self.analysis.classes[class_id as usize].class;
        let block = class
            .body
            .body
            .iter()
            .filter_map(|e| match e {
                ClassElement::StaticBlock(b) => Some(b),
                _ => None,
            })
            .nth(block_idx as usize)
            .unwrap();
        self.statements(&block.body)?;
        self.emit(Opcode::RetUndef, &[]);
        Ok(())
    }

    /// Compile `Unit::DerivedEmptyConstructor(class_id)` — implicit forwarding constructor.
    pub(crate) fn compile_derived_empty_ctor(&mut self, class_id: u16) -> Result<()> {
        let has_init = self.analysis.classes[class_id as usize].init_fn.is_some();
        let raw_this = self.alloc()?;
        self.emit(Opcode::LoadThis, &[raw_this]);
        let base = self.alloc()?;
        self.load_synth(base, SynthId::ClassBase(class_id))?;
        let ret = self.alloc()?;
        let raw_args = self
            .raw_args_reg
            .expect("DerivedEmptyConstructor must capture raw_args_reg at instruction 0");
        self.call_builtin(ret, BUILTIN_CALL_SUPER_SPREAD, &[base, raw_this, raw_args])?;
        let self_reg = self.alloc()?;
        let is_obj = self.ir.label();
        let after = self.ir.label();
        self.branch_is_object_or_fn(ret, is_obj)?;
        self.mov(self_reg, raw_this);
        self.ir.jump(after);
        self.ir.bind(is_obj);
        self.mov(self_reg, ret);
        self.ir.bind(after);
        if has_init {
            let init_fn = self.alloc()?;
            self.load_synth(init_fn, SynthId::ClassInit(class_id))?;
            let ign = self.alloc()?;
            self.call_registers(ign, init_fn, Some(self_reg), &[])?;
        }
        self.emit(Opcode::Ret, &[self_reg]);
        Ok(())
    }

    /// Assign TypeScript constructor parameter properties (`constructor(public x: number)`) onto `target_this`.
    pub(crate) fn emit_ts_param_properties(
        &mut self,
        params: &FormalParameters<'a>,
        target_this: u8,
    ) -> Result<()> {
        let mark = self.mark();
        for param in &params.items {
            if param.accessibility.is_none() && !param.readonly && !param.r#override {
                continue;
            }
            if let BindingPattern::BindingIdentifier(id) = &param.pattern {
                let val = self.alloc()?;
                self.load_binding(val, id.symbol_id.get(), id.name.as_str())?;
                self.put_id(target_this, id.name.as_str(), val)?;
                self.release(mark);
            }
        }
        Ok(())
    }

    /// Run base constructor prologue (TS parameter properties + instance field initializer).
    pub(crate) fn emit_base_ctor_prologue(&mut self, unit: crate::scope::Unit<'a>) -> Result<()> {
        let Some(&class_id) = self.analysis.ctor_class.get(&self.id) else {
            return Ok(());
        };
        if self.analysis.classes[class_id as usize].has_heritage {
            return Ok(());
        }
        let mark = self.mark();
        let this_reg = self.alloc()?;
        self.emit(Opcode::LoadThis, &[this_reg]);
        if let Some(params) = unit.params() {
            self.emit_ts_param_properties(params, this_reg)?;
        }
        if self.analysis.classes[class_id as usize].init_fn.is_some() {
            let init_fn = self.alloc()?;
            self.load_synth(init_fn, SynthId::ClassInit(class_id))?;
            let ign = self.alloc()?;
            self.call_registers(ign, init_fn, Some(this_reg), &[])?;
        }
        self.release(mark);
        Ok(())
    }

    /// Load checked derived `this` (throws `ReferenceError` if `super()` has not run).
    pub(crate) fn emit_derived_this(&mut self, dst: u8, ctor_fn_id: u16) -> Result<()> {
        let mark = self.mark();
        self.load_synth(dst, SynthId::DerivedThis(ctor_fn_id))?;
        let undef = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[undef]);
        let ok = self.ir.label();
        self.ir.branch(Opcode::JStrictNeq, &[dst, undef], ok);
        self.throw_error("ReferenceError", "super() has not initialized this")?;
        self.ir.bind(ok);
        self.release(mark);
        Ok(())
    }

    /// Lower `super(args...)` inside a derived constructor.
    pub(crate) fn emit_super_call(
        &mut self,
        arguments: &[Argument<'a>],
        dst: u8,
    ) -> Result<()> {
        let Some(&ctor_fn_id) = self.analysis.derived_this_target.get(&self.id) else {
            return Err(CompileError::new("super() outside derived constructor"));
        };
        let class_id = self.analysis.ctor_class[&ctor_fn_id];
        let has_init = self.analysis.classes[class_id as usize].init_fn.is_some();
        let mark = self.mark();

        let base = self.alloc()?;
        self.load_synth(base, SynthId::ClassBase(class_id))?;
        let raw_this = self.alloc()?;
        if self.id == ctor_fn_id {
            self.emit(Opcode::LoadThis, &[raw_this]);
        } else {
            self.load_synth(raw_this, SynthId::DerivedRawThis(ctor_fn_id))?;
        }

        let ret = self.alloc()?;
        let has_spread = arguments.iter().any(|a| a.as_expression().is_none());
        if has_spread {
            let arr = self.alloc()?;
            self.emit_u16(Opcode::NewArray, arr, 0);
            for arg in arguments {
                match arg {
                    Argument::SpreadElement(s) => {
                        let v = self.expr(&s.argument)?;
                        self.append_iterable(arr, v)?;
                    }
                    other => {
                        let v = self.expr(other.to_expression())?;
                        self.emit(Opcode::ArrayPush, &[arr, v]);
                    }
                }
            }
            self.call_builtin(ret, BUILTIN_CALL_SUPER_SPREAD, &[base, raw_this, arr])?;
        } else {
            let mut call_args = Vec::with_capacity(arguments.len() + 2);
            call_args.push(base);
            call_args.push(raw_this);
            for arg in arguments {
                let r = self.expr(arg.to_expression())?;
                call_args.push(r);
            }
            self.call_builtin(ret, BUILTIN_CALL_SUPER, &call_args)?;
        }

        // Check super() wasn't already called.
        let prev_self = self.alloc()?;
        self.load_synth(prev_self, SynthId::DerivedThis(ctor_fn_id))?;
        let undef = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[undef]);
        let not_twice = self.ir.label();
        self.ir
            .branch(Opcode::JStrictEq, &[prev_self, undef], not_twice);
        self.throw_error("ReferenceError", "super() initialized this twice")?;
        self.ir.bind(not_twice);

        // Bind self = is_object_or_fn(ret) ? ret : raw_this
        let is_obj = self.ir.label();
        let after_pick = self.ir.label();
        self.branch_is_object_or_fn(ret, is_obj)?;
        self.mov(dst, raw_this);
        self.ir.jump(after_pick);
        self.ir.bind(is_obj);
        self.mov(dst, ret);
        self.ir.bind(after_pick);
        self.store_synth(SynthId::DerivedThis(ctor_fn_id), dst)?;

        // Run TS parameter properties & instance field initializers on `dst`.
        if let Some(params) = self.analysis.functions[ctor_fn_id as usize].params() {
            self.emit_ts_param_properties(params, dst)?;
        }
        if has_init {
            let init_fn = self.alloc()?;
            self.load_synth(init_fn, SynthId::ClassInit(class_id))?;
            let ign = self.alloc()?;
            self.call_registers(ign, init_fn, Some(dst), &[])?;
        }
        self.release(mark);
        Ok(())
    }

    /// Check and return `value` from a derived constructor per ES2024 rules.
    pub(crate) fn emit_derived_return(&mut self, value: u8, ctor_fn_id: u16) -> Result<()> {
        let mark = self.mark();
        let undef = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[undef]);
        let not_undef = self.ir.label();
        let is_obj = self.ir.label();
        self.ir.branch(Opcode::JStrictNeq, &[value, undef], not_undef);
        let self_val = self.alloc()?;
        self.emit_derived_this(self_val, ctor_fn_id)?;
        self.emit(Opcode::Ret, &[self_val]);

        self.ir.bind(not_undef);
        self.branch_is_object_or_fn(value, is_obj)?;
        self.throw_internal_type_error("Derived constructor returned a primitive")?;
        self.ir.bind(is_obj);
        self.emit(Opcode::Ret, &[value]);
        self.release(mark);
        Ok(())
    }

    fn super_target_and_receiver(&mut self, ctx: MethodClassCtx) -> Result<(u8, u8)> {
        let has_heritage = self.analysis.classes[ctx.class_id as usize].has_heritage;
        let target = self.alloc()?;
        if has_heritage {
            let base = self.alloc()?;
            self.load_synth(base, SynthId::ClassBase(ctx.class_id))?;
            if ctx.is_static {
                self.mov(target, base);
            } else {
                self.get_id(target, base, "prototype")?;
            }
        } else if ctx.is_static {
            let fn_ctor = self.alloc()?;
            self.get_global(fn_ctor, "Function")?;
            self.get_id(target, fn_ctor, "prototype")?;
        } else {
            let obj_ctor = self.alloc()?;
            self.get_global(obj_ctor, "Object")?;
            self.get_id(target, obj_ctor, "prototype")?;
        }
        let recv = self.alloc()?;
        self.load_this(recv)?;
        Ok((target, recv))
    }

    fn super_target_and_receiver_current(&mut self, err_msg: &str) -> Result<(u8, u8)> {
        if let Some(&ctx) = self.analysis.fn_class_ctx.get(&self.id) {
            return self.super_target_and_receiver(ctx);
        }
        if let Some(&home_span) = self.analysis.fn_home_obj.get(&self.id) {
            let home = self.alloc()?;
            self.load_synth(home, SynthId::HomeObject(home_span))?;
            let target = self.alloc()?;
            let obj_ctor = self.alloc()?;
            self.get_global(obj_ctor, "Object")?;
            let get_proto = self.alloc()?;
            self.get_id(get_proto, obj_ctor, "getPrototypeOf")?;
            self.call_registers(target, get_proto, Some(obj_ctor), &[home])?;
            let recv = self.alloc()?;
            self.load_this(recv)?;
            return Ok((target, recv));
        }
        Err(CompileError::new(err_msg))
    }

    /// Lower `super.prop` or `super[key]` read via `Reflect.get(target, key, receiver)`.
    pub(crate) fn emit_super_get(&mut self, dst: u8, key: &Key) -> Result<()> {
        let mark = self.mark();
        let (target, recv) =
            self.super_target_and_receiver_current("super property outside class method")?;
        let key_reg = self.key_to_reg(key)?;
        let reflect = self.alloc()?;
        self.get_global(reflect, "Reflect")?;
        let get_fn = self.alloc()?;
        self.get_id(get_fn, reflect, "get")?;
        self.call_registers(dst, get_fn, Some(reflect), &[target, key_reg, recv])?;
        self.release(mark);
        Ok(())
    }

    /// Lower `super.prop = val` or `super[key] = val` via `Reflect.set(target, key, val, receiver)`.
    pub(crate) fn emit_super_set(&mut self, key: &Key, value: u8) -> Result<()> {
        let mark = self.mark();
        let (target, recv) =
            self.super_target_and_receiver_current("super property outside class method")?;
        let key_reg = self.key_to_reg(key)?;
        let reflect = self.alloc()?;
        self.get_global(reflect, "Reflect")?;
        let set_fn = self.alloc()?;
        self.get_id(set_fn, reflect, "set")?;
        let ign = self.alloc()?;
        self.call_registers(ign, set_fn, Some(reflect), &[target, key_reg, value, recv])?;
        let ok = self.ir.label();
        self.ir.branch(Opcode::JTrue, &[ign], ok);
        self.throw_internal_type_error("Cannot assign to property via super")?;
        self.ir.bind(ok);
        self.release(mark);
        Ok(())
    }

    /// Lower `super.m(args...)` or `super[k](args...)` preserving `receiver`.
    pub(crate) fn emit_super_method_call(
        &mut self,
        key: &Key,
        arguments: &[Argument<'a>],
        dst: u8,
    ) -> Result<()> {
        let mark = self.mark();
        let (target, recv) =
            self.super_target_and_receiver_current("super method call outside class method")?;
        let key_reg = self.key_to_reg(key)?;
        let reflect = self.alloc()?;
        self.get_global(reflect, "Reflect")?;
        let get_fn = self.alloc()?;
        self.get_id(get_fn, reflect, "get")?;
        let method = self.alloc()?;
        self.call_registers(method, get_fn, Some(reflect), &[target, key_reg, recv])?;

        let has_spread = arguments.iter().any(|a| a.as_expression().is_none());
        if has_spread {
            let arr = self.alloc()?;
            self.emit_u16(Opcode::NewArray, arr, 0);
            for arg in arguments {
                match arg {
                    Argument::SpreadElement(s) => {
                        let v = self.expr(&s.argument)?;
                        self.append_iterable(arr, v)?;
                    }
                    other => {
                        let v = self.expr(other.to_expression())?;
                        self.emit(Opcode::ArrayPush, &[arr, v]);
                    }
                }
            }
            let apply = self.alloc()?;
            self.get_id(apply, method, "apply")?;
            self.call_registers(dst, apply, Some(method), &[recv, arr])?;
        } else {
            let call_base = self.alloc_n(arguments.len() + 2)?;
            self.mov(call_base, method);
            self.mov(call_base + 1, recv);
            for (i, arg) in arguments.iter().enumerate() {
                self.expr_into(arg.to_expression(), call_base + 2 + i as u8)?;
            }
            self.emit(Opcode::Call, &[dst, call_base, arguments.len() as u8]);
        }
        self.release(mark);
        Ok(())
    }

    /// Brand-check `obj` against static class constructor `class_id`.
    fn check_static_private_brand(&mut self, obj: u8, class_id: u16) -> Result<()> {
        let mark = self.mark();
        let ctor = self.alloc()?;
        self.load_synth(ctor, SynthId::ClassCtor(class_id))?;
        let ok = self.ir.label();
        self.ir.branch(Opcode::JStrictEq, &[obj, ctor], ok);
        self.throw_internal_type_error(
            "Cannot read static private member from an object whose class did not declare it",
        )?;
        self.ir.bind(ok);
        self.release(mark);
        Ok(())
    }

    /// Brand-check `obj` against internal brand storage and return its private record object.
    fn get_instance_private_record(&mut self, dst: u8, obj: u8, class_id: u16) -> Result<()> {
        let mark = self.mark();
        let wm = self.alloc()?;
        self.load_synth(wm, SynthId::ClassBrand(class_id))?;
        self.call_builtin(dst, BUILTIN_PRIVATE_BRAND_GET, &[wm, obj])?;
        self.release(mark);
        Ok(())
    }

    /// Read `obj.#field` from unforgeable internal brand / static cell storage.
    pub(crate) fn emit_private_get(
        &mut self,
        dst: u8,
        obj: u8,
        class_id: u16,
        priv_idx: u16,
    ) -> Result<()> {
        let member = &self.analysis.classes[class_id as usize].privates[priv_idx as usize];
        let is_static = member.is_static;
        let kind = member.kind;
        let name = member.name.clone();
        let getter_slot = member.getter_slot;
        let mark = self.mark();

        if is_static {
            self.check_static_private_brand(obj, class_id)?;
            match kind {
                PrivateKind::Field | PrivateKind::Method => {
                    self.load_synth(dst, SynthId::ClassPrivate(class_id, getter_slot.unwrap()))?;
                }
                PrivateKind::Getter | PrivateKind::Accessor => {
                    let g = self.alloc()?;
                    self.load_synth(g, SynthId::ClassPrivate(class_id, getter_slot.unwrap()))?;
                    self.call_registers(dst, g, Some(obj), &[])?;
                }
                PrivateKind::Setter => {
                    self.throw_internal_type_error("Private property was defined without a getter")?;
                }
            }
        } else {
            let rec = self.alloc()?;
            self.get_instance_private_record(rec, obj, class_id)?;
            match kind {
                PrivateKind::Field => {
                    self.get_id(dst, rec, &name)?;
                }
                PrivateKind::Method => {
                    self.load_synth(dst, SynthId::ClassPrivate(class_id, getter_slot.unwrap()))?;
                }
                PrivateKind::Getter | PrivateKind::Accessor => {
                    let g = self.alloc()?;
                    self.load_synth(g, SynthId::ClassPrivate(class_id, getter_slot.unwrap()))?;
                    self.call_registers(dst, g, Some(obj), &[])?;
                }
                PrivateKind::Setter => {
                    self.throw_internal_type_error("Private property was defined without a getter")?;
                }
            }
        }
        self.release(mark);
        Ok(())
    }

    /// Write `obj.#field = value` into unforgeable internal brand / static cell storage.
    pub(crate) fn emit_private_set(
        &mut self,
        obj: u8,
        class_id: u16,
        priv_idx: u16,
        value: u8,
    ) -> Result<()> {
        let member = &self.analysis.classes[class_id as usize].privates[priv_idx as usize];
        let is_static = member.is_static;
        let kind = member.kind;
        let name = member.name.clone();
        let getter_slot = member.getter_slot;
        let setter_slot = member.setter_slot;
        let mark = self.mark();

        if is_static {
            self.check_static_private_brand(obj, class_id)?;
            match kind {
                PrivateKind::Field => {
                    self.store_synth(SynthId::ClassPrivate(class_id, getter_slot.unwrap()), value)?;
                }
                PrivateKind::Setter | PrivateKind::Accessor => {
                    let s = self.alloc()?;
                    self.load_synth(s, SynthId::ClassPrivate(class_id, setter_slot.unwrap()))?;
                    let ign = self.alloc()?;
                    self.call_registers(ign, s, Some(obj), &[value])?;
                }
                PrivateKind::Method | PrivateKind::Getter => {
                    self.throw_internal_type_error("Private member is not writable")?;
                }
            }
        } else {
            let rec = self.alloc()?;
            self.get_instance_private_record(rec, obj, class_id)?;
            match kind {
                PrivateKind::Field => {
                    self.put_id(rec, &name, value)?;
                }
                PrivateKind::Setter | PrivateKind::Accessor => {
                    let s = self.alloc()?;
                    self.load_synth(s, SynthId::ClassPrivate(class_id, setter_slot.unwrap()))?;
                    let ign = self.alloc()?;
                    self.call_registers(ign, s, Some(obj), &[value])?;
                }
                PrivateKind::Method | PrivateKind::Getter => {
                    self.throw_internal_type_error("Private member is not writable")?;
                }
            }
        }
        self.release(mark);
        Ok(())
    }

    /// Lower `#field in obj` ergonomic brand check without touching `globalThis`.
    pub(crate) fn emit_private_in(
        &mut self,
        dst: u8,
        obj: u8,
        class_id: u16,
        priv_idx: u16,
    ) -> Result<()> {
        let is_static = self.analysis.classes[class_id as usize].privates[priv_idx as usize].is_static;
        let mark = self.mark();
        if is_static {
            let is_obj = self.ir.label();
            self.branch_is_object_or_fn(obj, is_obj)?;
            self.throw_internal_type_error("Right-hand side of 'in' is not an object")?;
            self.ir.bind(is_obj);
            let ctor = self.alloc()?;
            self.load_synth(ctor, SynthId::ClassCtor(class_id))?;
            self.emit(Opcode::StrictEq, &[dst, obj, ctor]);
        } else {
            let wm = self.alloc()?;
            self.load_synth(wm, SynthId::ClassBrand(class_id))?;
            self.call_builtin(dst, BUILTIN_PRIVATE_BRAND_HAS, &[wm, obj])?;
        }
        self.release(mark);
        Ok(())
    }
}

