//! Binding and assignment destructuring share value extraction, not reference evaluation.

use ibex_bc::Opcode;
use oxc_ast::ast::*;

use crate::{
    Result,
    lower::{Key, Lower},
    resumable::{pattern_suspends, target_suspends},
};

impl<'a> Lower<'_, '_, 'a> {
    pub fn default_value(&mut self, value: u8, default: &Expression<'a>) -> Result<()> {
        let mark = self.mark();
        let undefined = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[undefined]);
        let end = self.ir.label();
        self.ir.branch(Opcode::JStrictNeq, &[value, undefined], end);
        self.expr_into(default, value)?;
        self.ir.bind(end);
        self.release(mark);
        Ok(())
    }

    pub fn bind_pattern(&mut self, pattern: &BindingPattern<'a>, value: u8) -> Result<()> {
        let mark = self.mark();
        match pattern {
            BindingPattern::BindingIdentifier(id) => {
                self.init_binding(id.symbol_id.get(), id.name.as_str(), value)?
            }
            BindingPattern::AssignmentPattern(p) => {
                let temp = self.alloc()?;
                self.mov(temp, value);
                self.default_value(temp, &p.right)?;
                self.bind_pattern(&p.left, temp)?;
            }
            BindingPattern::ArrayPattern(p) => {
                let fast_simple = !self.is_resumable()
                    && p.rest.is_none()
                    && !p.elements.is_empty()
                    && p.elements.len() <= 8
                    && p.elements
                        .iter()
                        .all(|el| matches!(el, None | Some(BindingPattern::BindingIdentifier(_))));
                let fast_end = if fast_simple {
                    let fmark = self.mark();
                    let packed_flag = self.alloc()?;
                    self.emit(Opcode::LoadTrue, &[packed_flag]);
                    let is_fast = self.alloc()?;
                    self.call_builtin(
                        is_fast,
                        crate::class::BUILTIN_IS_FAST_ARRAY,
                        &[value, packed_flag],
                    )?;
                    let slow_path = self.ir.label();
                    let done_path = self.ir.label();
                    self.ir.branch(Opcode::JFalse, &[is_fast], slow_path);
                    let len = self.alloc()?;
                    self.emit(Opcode::GetLength, &[len, value]);
                    let need = self.alloc()?;
                    self.number(need, p.elements.len() as f64)?;
                    self.ir.branch(Opcode::JLessN, &[len, need], slow_path);
                    let idx_reg = self.alloc()?;
                    let item = self.alloc()?;
                    for (i, binding) in p.elements.iter().enumerate() {
                        if let Some(binding) = binding {
                            self.number(idx_reg, i as f64)?;
                            self.emit(Opcode::GetByVal, &[item, value, idx_reg]);
                            self.bind_pattern(binding, item)?;
                        }
                    }
                    self.ir.jump(done_path);
                    self.ir.bind(slow_path);
                    self.release(fmark);
                    Some(done_path)
                } else {
                    None
                };
                let spill_iter = self.is_resumable() && pattern_suspends(pattern);
                let sm = self.spill_mark();
                let (iterator, next, done) = self.open_iterator(value)?;
                if p.elements.is_empty() && p.rest.is_none() {
                    self.iterator_close(iterator, done, false)?;
                } else {
                    let slots = if spill_iter {
                        Some((self.spill(iterator)?, self.spill(next)?, self.spill(done)?))
                    } else {
                        None
                    };
                    let exc = self.alloc()?;
                    let try_start = self.ir.label();
                    let try_end = self.ir.label();
                    let catch_label = self.ir.label();
                    let final_entry = self.ir.label();
                    let end = self.ir.label();
                    let (kind_slot, val_slot) = if spill_iter {
                        let k_reg = self.alloc()?;
                        let v_reg = self.alloc()?;
                        self.emit(Opcode::LoadZero, &[k_reg]);
                        self.emit(Opcode::LoadUndef, &[v_reg]);
                        let ks = self.spill(k_reg)?;
                        let vs = self.spill(v_reg)?;
                        self.finalizers.push(crate::lower::Finally {
                            entry: final_entry,
                            kind: k_reg,
                            value: v_reg,
                            kind_slot: Some(ks),
                            value_slot: Some(vs),
                            actions: Vec::new(),
                        });
                        (Some(ks), Some(vs))
                    } else {
                        (None, None)
                    };
                    let body_mark = self.mark();
                    self.ir.bind(try_start);
                    for binding in &p.elements {
                        let (it, nx, dn) = if let Some((is, ns, ds)) = slots {
                            let (it, nx, dn) = (self.alloc()?, self.alloc()?, self.alloc()?);
                            self.load_spill(it, is)?;
                            self.load_spill(nx, ns)?;
                            self.load_spill(dn, ds)?;
                            (it, nx, dn)
                        } else {
                            (iterator, next, done)
                        };
                        if let Some(binding) = binding {
                            let item = self.alloc()?;
                            self.iterator_step(it, nx, dn, Some(item))?;
                            if let Some((_, _, ds)) = slots {
                                self.store_spill(ds, dn)?;
                            }
                            self.bind_pattern(binding, item)?;
                        } else {
                            self.iterator_step(it, nx, dn, None)?;
                            if let Some((_, _, ds)) = slots {
                                self.store_spill(ds, dn)?;
                            }
                        }
                        self.release(body_mark);
                    }
                    if let Some(rest) = &p.rest {
                        let (it, nx, dn) = if let Some((is, ns, ds)) = slots {
                            let (it, nx, dn) = (self.alloc()?, self.alloc()?, self.alloc()?);
                            self.load_spill(it, is)?;
                            self.load_spill(nx, ns)?;
                            self.load_spill(dn, ds)?;
                            (it, nx, dn)
                        } else {
                            (iterator, next, done)
                        };
                        let array = self.iterator_rest(it, nx, dn)?;
                        if let Some((_, _, ds)) = slots {
                            self.store_spill(ds, dn)?;
                        }
                        self.bind_pattern(&rest.argument, array)?;
                        self.release(body_mark);
                    }
                    self.ir.bind(try_end);
                    if let (Some(ks), Some(vs)) = (kind_slot, val_slot) {
                        let z = self.alloc()?;
                        self.emit(Opcode::LoadZero, &[z]);
                        self.store_spill(ks, z)?;
                        self.ir.jump(final_entry);

                        self.ir.bind(catch_label);
                        self.ir.handler(try_start, try_end, catch_label, exc);
                        let neg1 = self.alloc()?;
                        self.number(neg1, -1.0)?;
                        self.store_spill(ks, neg1)?;
                        self.store_spill(vs, exc)?;

                        self.ir.bind(final_entry);
                        let context = self.finalizers.pop().unwrap();
                        let (is, _, ds) = slots.unwrap();
                        let (it, dn) = (self.alloc()?, self.alloc()?);
                        self.load_spill(it, is)?;
                        self.load_spill(dn, ds)?;
                        let kv = self.alloc()?;
                        self.load_spill(kv, ks)?;
                        let tag = self.alloc()?;
                        let on_throw = self.ir.label();
                        self.number(tag, -1.0)?;
                        self.ir.branch(Opcode::JStrictEq, &[kv, tag], on_throw);

                        // Non-throw (normal or abrupt return): do NOT suppress close errors.
                        self.iterator_close(it, dn, false)?;
                        self.store_spill(ds, dn)?;
                        let action_labels: Vec<_> =
                            context.actions.iter().map(|_| self.ir.label()).collect();
                        for (index, &label) in action_labels.iter().enumerate() {
                            self.number(tag, (index + 1) as f64)?;
                            self.ir.branch(Opcode::JStrictEq, &[kv, tag], label);
                        }
                        self.ir.jump(end);

                        self.ir.bind(on_throw);
                        self.iterator_close(it, dn, true)?;
                        self.store_spill(ds, dn)?;
                        let saved_exc = self.alloc()?;
                        self.load_spill(saved_exc, vs)?;
                        self.emit(Opcode::Throw, &[saved_exc]);

                        for (label, action) in action_labels.into_iter().zip(context.actions) {
                            self.ir.bind(label);
                            let saved_val = self.alloc()?;
                            self.load_spill(saved_val, vs)?;
                            let is_ret = matches!(action, crate::lower::Abrupt::Return);
                            self.abrupt(action, is_ret.then_some(saved_val))?;
                        }
                        self.ir.bind(end);
                    } else {
                        self.iterator_close(iterator, done, false)?;
                        self.ir.jump(end);
                        self.ir.bind(catch_label);
                        self.ir.handler(try_start, try_end, catch_label, exc);
                        self.iterator_close(iterator, done, true)?;
                        self.emit(Opcode::Throw, &[exc]);
                        self.ir.bind(end);
                    }
                }
                if spill_iter {
                    self.release_spill(sm);
                }
                if let Some(done_path) = fast_end {
                    self.ir.bind(done_path);
                }
            }
            BindingPattern::ObjectPattern(p) => {
                let not_nullish = self.ir.label();
                let nullish = self.ir.label();
                self.branch_nullish(value, nullish)?;
                self.ir.jump(not_nullish);
                self.ir.bind(nullish);
                self.throw_internal_type_error("Cannot destructure property of undefined or null")?;
                self.ir.bind(not_nullish);
                let spill_obj = self.is_resumable() && pattern_suspends(pattern);
                let sm = self.spill_mark();
                let val_slot = if spill_obj {
                    Some(self.spill(value)?)
                } else {
                    None
                };
                enum SavedKey {
                    Id(u16),
                    Reg(u8),
                    Spill(u32),
                }
                let mut excluded = Vec::new();
                for property in &p.properties {
                    let key = self.rest_key(&property.key, p.rest.is_some())?;
                    let saved = match key {
                        Key::Id(a) => SavedKey::Id(a),
                        Key::Register(r) if spill_obj => SavedKey::Spill(self.spill(r)?),
                        Key::Register(r) => SavedKey::Reg(r),
                    };
                    let property_mark = self.mark();
                    let src_val = if let Some(vs) = val_slot {
                        let r = self.alloc()?;
                        self.load_spill(r, vs)?;
                        r
                    } else {
                        value
                    };
                    let item = self.alloc()?;
                    self.get_key(item, src_val, &key)?;
                    self.bind_pattern(&property.value, item)?;
                    self.release(property_mark);
                    excluded.push(saved);
                }
                if let Some(rest) = &p.rest {
                    let src_val = if let Some(vs) = val_slot {
                        let r = self.alloc()?;
                        self.load_spill(r, vs)?;
                        r
                    } else {
                        value
                    };
                    let mut excl_keys = Vec::with_capacity(excluded.len());
                    for k in excluded {
                        match k {
                            SavedKey::Id(a) => excl_keys.push(Key::Id(a)),
                            SavedKey::Reg(r) => excl_keys.push(Key::Register(r)),
                            SavedKey::Spill(slot) => {
                                let r = self.alloc()?;
                                self.load_spill(r, slot)?;
                                excl_keys.push(Key::Register(r));
                            }
                        }
                    }
                    let object = self.object_rest(src_val, &excl_keys)?;
                    self.bind_pattern(&rest.argument, object)?;
                }
                if spill_obj {
                    self.release_spill(sm);
                }
            }
        }
        self.release(mark);
        Ok(())
    }

    pub(crate) fn require_object(&mut self, value: u8, message: &str) -> Result<()> {
        let mark = self.mark();
        let valid = self.ir.label();
        let invalid = self.ir.label();
        let temp = self.alloc()?;
        let tag = self.alloc()?;
        self.emit(Opcode::LoadNull, &[temp]);
        self.ir.branch(Opcode::JStrictEq, &[value, temp], invalid);
        self.emit(Opcode::TypeOf, &[tag, value]);
        self.string(temp, "object");
        self.ir.branch(Opcode::JStrictEq, &[tag, temp], valid);
        self.string(temp, "function");
        self.ir.branch(Opcode::JStrictEq, &[tag, temp], valid);
        self.ir.bind(invalid);
        self.throw_error("TypeError", message)?;
        self.ir.bind(valid);
        self.release(mark);
        Ok(())
    }

    pub(crate) fn open_iterator(&mut self, value: u8) -> Result<(u8, u8, u8)> {
        let iterator = self.alloc()?;
        let next = self.alloc()?;
        let done = self.alloc()?;
        let mark = self.mark();
        let symbol = self.alloc()?;
        self.get_global(symbol, "Symbol")?;
        let key = self.alloc()?;
        self.get_id(key, symbol, "iterator")?;
        let method = self.alloc()?;
        self.emit(Opcode::GetByVal, &[method, value, key]);
        self.call_registers(iterator, method, Some(value), &[])?;
        self.require_object(
            iterator,
            "Result of the Symbol.iterator method is not an object",
        )?;
        self.get_id(next, iterator, "next")?;
        self.emit(Opcode::LoadFalse, &[done]);
        self.release(mark);
        Ok((iterator, next, done))
    }

    fn iterator_step(
        &mut self,
        iterator: u8,
        next: u8,
        done: u8,
        value_dst: Option<u8>,
    ) -> Result<()> {
        if let Some(dst) = value_dst {
            self.emit(Opcode::LoadUndef, &[dst]);
        }
        let after = self.ir.label();
        self.ir.branch(Opcode::JTrue, &[done], after);
        let mark = self.mark();
        self.emit(Opcode::LoadTrue, &[done]);
        let result = self.alloc()?;
        self.call_registers(result, next, Some(iterator), &[])?;
        self.require_object(result, "Iterator result is not an object")?;
        let is_done = self.alloc()?;
        self.get_id(is_done, result, "done")?;
        self.ir.branch(Opcode::JTrue, &[is_done], after);
        if let Some(dst) = value_dst {
            self.get_id(dst, result, "value")?;
        }
        self.emit(Opcode::LoadFalse, &[done]);
        self.release(mark);
        self.ir.bind(after);
        Ok(())
    }

    fn iterator_rest(&mut self, iterator: u8, next: u8, done: u8) -> Result<u8> {
        let array = self.alloc()?;
        self.emit_u16(Opcode::NewArray, array, 0);
        let top = self.ir.label();
        let end = self.ir.label();
        let mark = self.mark();
        let result = self.alloc()?;
        let temp = self.alloc()?;
        self.ir.bind(top);
        self.ir.branch(Opcode::JTrue, &[done], end);
        self.emit(Opcode::LoadTrue, &[done]);
        self.call_registers(result, next, Some(iterator), &[])?;
        self.require_object(result, "Iterator result is not an object")?;
        self.get_id(temp, result, "done")?;
        self.ir.branch(Opcode::JTrue, &[temp], end);
        self.get_id(temp, result, "value")?;
        self.emit(Opcode::LoadFalse, &[done]);
        self.emit(Opcode::ArrayPush, &[array, temp]);
        self.ir.jump(top);
        self.ir.bind(end);
        self.release(mark);
        Ok(array)
    }

    pub(crate) fn iterator_close(
        &mut self,
        iterator: u8,
        done: u8,
        suppress_errors: bool,
    ) -> Result<()> {
        let skip = self.ir.label();
        self.ir.branch(Opcode::JTrue, &[done], skip);
        // Mark done BEFORE invoking `.return()` so re-entrant closes cannot run twice.
        self.emit(Opcode::LoadTrue, &[done]);
        let mark = self.mark();
        let close_start = self.ir.label();
        let close_end = self.ir.label();
        let close_catch = self.ir.label();
        let close_exc = if suppress_errors {
            Some(self.alloc()?)
        } else {
            None
        };
        if suppress_errors {
            self.ir.bind(close_start);
        }
        let close_fn = self.alloc()?;
        self.get_id(close_fn, iterator, "return")?;
        self.branch_nullish(close_fn, close_end)?;
        let tag = self.alloc()?;
        let func_str = self.alloc()?;
        let ok = self.ir.label();
        self.emit(Opcode::TypeOf, &[tag, close_fn]);
        self.string(func_str, "function");
        self.ir.branch(Opcode::JStrictEq, &[tag, func_str], ok);
        self.throw_error("TypeError", "Iterator return is not callable")?;
        self.ir.bind(ok);
        let closed = self.alloc()?;
        self.call_registers(closed, close_fn, Some(iterator), &[])?;
        self.require_object(closed, "Iterator return result is not an object")?;
        self.ir.bind(close_end);
        if let Some(exc) = close_exc {
            self.ir.jump(skip);
            self.ir.bind(close_catch);
            self.ir.handler(close_start, close_end, close_catch, exc);
        }
        self.release(mark);
        self.ir.bind(skip);
        Ok(())
    }

    pub fn assign_pattern(&mut self, target: &AssignmentTarget<'a>, value: u8) -> Result<()> {
        let mark = self.mark();
        match target {
            AssignmentTarget::ArrayAssignmentTarget(p) => {
                let spill_iter = self.is_resumable() && target_suspends(target);
                let sm = self.spill_mark();
                let (iterator, next, done) = self.open_iterator(value)?;
                if p.elements.is_empty() && p.rest.is_none() {
                    self.iterator_close(iterator, done, false)?;
                } else {
                    let slots = if spill_iter {
                        Some((self.spill(iterator)?, self.spill(next)?, self.spill(done)?))
                    } else {
                        None
                    };
                    let exc = self.alloc()?;
                    let try_start = self.ir.label();
                    let try_end = self.ir.label();
                    let catch_label = self.ir.label();
                    let final_entry = self.ir.label();
                    let end = self.ir.label();
                    let (kind_slot, val_slot) = if spill_iter {
                        let k_reg = self.alloc()?;
                        let v_reg = self.alloc()?;
                        self.emit(Opcode::LoadZero, &[k_reg]);
                        self.emit(Opcode::LoadUndef, &[v_reg]);
                        let ks = self.spill(k_reg)?;
                        let vs = self.spill(v_reg)?;
                        self.finalizers.push(crate::lower::Finally {
                            entry: final_entry,
                            kind: k_reg,
                            value: v_reg,
                            kind_slot: Some(ks),
                            value_slot: Some(vs),
                            actions: Vec::new(),
                        });
                        (Some(ks), Some(vs))
                    } else {
                        (None, None)
                    };
                    let body_mark = self.mark();
                    self.ir.bind(try_start);
                    for binding in &p.elements {
                        if let Some(binding) = binding {
                            let (inner, init_opt) = match binding {
                                AssignmentTargetMaybeDefault::AssignmentTargetWithDefault(d) => {
                                    (&d.binding, Some(&d.init))
                                }
                                other => (other.to_assignment_target(), None),
                            };
                            if inner.as_simple_assignment_target().is_some() {
                                // ES2024 §13.15.5.5: evaluate LHS target reference BEFORE iterator_step!
                                let place = self.place(inner)?;
                                let (it, nx, dn) = if let Some((is, ns, ds)) = slots {
                                    let (it, nx, dn) =
                                        (self.alloc()?, self.alloc()?, self.alloc()?);
                                    self.load_spill(it, is)?;
                                    self.load_spill(nx, ns)?;
                                    self.load_spill(dn, ds)?;
                                    (it, nx, dn)
                                } else {
                                    (iterator, next, done)
                                };
                                let item = self.alloc()?;
                                self.iterator_step(it, nx, dn, Some(item))?;
                                if let Some((_, _, ds)) = slots {
                                    self.store_spill(ds, dn)?;
                                }
                                if let Some(init) = init_opt {
                                    self.default_value(item, init)?;
                                }
                                self.store_place(&place, item)?;
                            } else {
                                let (it, nx, dn) = if let Some((is, ns, ds)) = slots {
                                    let (it, nx, dn) =
                                        (self.alloc()?, self.alloc()?, self.alloc()?);
                                    self.load_spill(it, is)?;
                                    self.load_spill(nx, ns)?;
                                    self.load_spill(dn, ds)?;
                                    (it, nx, dn)
                                } else {
                                    (iterator, next, done)
                                };
                                let item = self.alloc()?;
                                self.iterator_step(it, nx, dn, Some(item))?;
                                if let Some((_, _, ds)) = slots {
                                    self.store_spill(ds, dn)?;
                                }
                                self.assign_default(binding, item)?;
                            }
                        } else {
                            let (it, nx, dn) = if let Some((is, ns, ds)) = slots {
                                let (it, nx, dn) = (self.alloc()?, self.alloc()?, self.alloc()?);
                                self.load_spill(it, is)?;
                                self.load_spill(nx, ns)?;
                                self.load_spill(dn, ds)?;
                                (it, nx, dn)
                            } else {
                                (iterator, next, done)
                            };
                            self.iterator_step(it, nx, dn, None)?;
                            if let Some((_, _, ds)) = slots {
                                self.store_spill(ds, dn)?;
                            }
                        }
                        self.release(body_mark);
                    }
                    if let Some(rest) = &p.rest {
                        if rest.target.as_simple_assignment_target().is_some() {
                            let place = self.place(&rest.target)?;
                            let (it, nx, dn) = if let Some((is, ns, ds)) = slots {
                                let (it, nx, dn) = (self.alloc()?, self.alloc()?, self.alloc()?);
                                self.load_spill(it, is)?;
                                self.load_spill(nx, ns)?;
                                self.load_spill(dn, ds)?;
                                (it, nx, dn)
                            } else {
                                (iterator, next, done)
                            };
                            let array = self.iterator_rest(it, nx, dn)?;
                            if let Some((_, _, ds)) = slots {
                                self.store_spill(ds, dn)?;
                            }
                            self.store_place(&place, array)?;
                        } else {
                            let (it, nx, dn) = if let Some((is, ns, ds)) = slots {
                                let (it, nx, dn) = (self.alloc()?, self.alloc()?, self.alloc()?);
                                self.load_spill(it, is)?;
                                self.load_spill(nx, ns)?;
                                self.load_spill(dn, ds)?;
                                (it, nx, dn)
                            } else {
                                (iterator, next, done)
                            };
                            let array = self.iterator_rest(it, nx, dn)?;
                            if let Some((_, _, ds)) = slots {
                                self.store_spill(ds, dn)?;
                            }
                            self.assign_pattern(&rest.target, array)?;
                        }
                        self.release(body_mark);
                    }
                    self.ir.bind(try_end);
                    if let (Some(ks), Some(vs)) = (kind_slot, val_slot) {
                        let z = self.alloc()?;
                        self.emit(Opcode::LoadZero, &[z]);
                        self.store_spill(ks, z)?;
                        self.ir.jump(final_entry);

                        self.ir.bind(catch_label);
                        self.ir.handler(try_start, try_end, catch_label, exc);
                        let neg1 = self.alloc()?;
                        self.number(neg1, -1.0)?;
                        self.store_spill(ks, neg1)?;
                        self.store_spill(vs, exc)?;

                        self.ir.bind(final_entry);
                        let context = self.finalizers.pop().unwrap();
                        let (is, _, ds) = slots.unwrap();
                        let (it, dn) = (self.alloc()?, self.alloc()?);
                        self.load_spill(it, is)?;
                        self.load_spill(dn, ds)?;
                        let kv = self.alloc()?;
                        self.load_spill(kv, ks)?;
                        let tag = self.alloc()?;
                        let on_throw = self.ir.label();
                        self.number(tag, -1.0)?;
                        self.ir.branch(Opcode::JStrictEq, &[kv, tag], on_throw);

                        // Non-throw (normal or abrupt return): do NOT suppress close errors.
                        self.iterator_close(it, dn, false)?;
                        self.store_spill(ds, dn)?;
                        let action_labels: Vec<_> =
                            context.actions.iter().map(|_| self.ir.label()).collect();
                        for (index, &label) in action_labels.iter().enumerate() {
                            self.number(tag, (index + 1) as f64)?;
                            self.ir.branch(Opcode::JStrictEq, &[kv, tag], label);
                        }
                        self.ir.jump(end);

                        self.ir.bind(on_throw);
                        self.iterator_close(it, dn, true)?;
                        self.store_spill(ds, dn)?;
                        let saved_exc = self.alloc()?;
                        self.load_spill(saved_exc, vs)?;
                        self.emit(Opcode::Throw, &[saved_exc]);

                        for (label, action) in action_labels.into_iter().zip(context.actions) {
                            self.ir.bind(label);
                            let saved_val = self.alloc()?;
                            self.load_spill(saved_val, vs)?;
                            let is_ret = matches!(action, crate::lower::Abrupt::Return);
                            self.abrupt(action, is_ret.then_some(saved_val))?;
                        }
                        self.ir.bind(end);
                    } else {
                        self.iterator_close(iterator, done, false)?;
                        self.ir.jump(end);
                        self.ir.bind(catch_label);
                        self.ir.handler(try_start, try_end, catch_label, exc);
                        self.iterator_close(iterator, done, true)?;
                        self.emit(Opcode::Throw, &[exc]);
                        self.ir.bind(end);
                    }
                }
                if spill_iter {
                    self.release_spill(sm);
                }
            }
            AssignmentTarget::ObjectAssignmentTarget(p) => {
                let not_nullish = self.ir.label();
                let nullish = self.ir.label();
                self.branch_nullish(value, nullish)?;
                self.ir.jump(not_nullish);
                self.ir.bind(nullish);
                self.throw_internal_type_error("Cannot destructure property of undefined or null")?;
                self.ir.bind(not_nullish);
                let spill_obj = self.is_resumable() && target_suspends(target);
                let sm = self.spill_mark();
                let val_slot = if spill_obj {
                    Some(self.spill(value)?)
                } else {
                    None
                };
                enum SavedKey {
                    Id(u16),
                    Reg(u8),
                    Spill(u32),
                }
                let mut excluded = Vec::new();
                let has_rest = p.rest.is_some();
                for property in &p.properties {
                    let key = match property {
                        AssignmentTargetProperty::AssignmentTargetPropertyIdentifier(p) => {
                            Key::Id(self.atom(p.binding.name.as_str())?)
                        }
                        AssignmentTargetProperty::AssignmentTargetPropertyProperty(p) => {
                            self.rest_key(&p.name, has_rest)?
                        }
                    };
                    let saved = match key {
                        Key::Id(a) => SavedKey::Id(a),
                        Key::Register(r) if spill_obj => SavedKey::Spill(self.spill(r)?),
                        Key::Register(r) => SavedKey::Reg(r),
                    };
                    let property_mark = self.mark();
                    match property {
                        AssignmentTargetProperty::AssignmentTargetPropertyIdentifier(p) => {
                            let src_val = if let Some(vs) = val_slot {
                                let r = self.alloc()?;
                                self.load_spill(r, vs)?;
                                r
                            } else {
                                value
                            };
                            let item = self.alloc()?;
                            self.get_key(item, src_val, &key)?;
                            if let Some(init) = &p.init {
                                self.default_value(item, init)?;
                            }
                            if let Some(&cid) =
                                self.analysis.class_inner_refs.get(&p.binding.span.start)
                            {
                                self.store_const_class_name(cid, p.binding.name.as_str())?;
                            } else {
                                self.store_binding(
                                    self.analysis.symbol(&p.binding),
                                    p.binding.name.as_str(),
                                    item,
                                )?;
                            }
                        }
                        AssignmentTargetProperty::AssignmentTargetPropertyProperty(p) => {
                            let (target_ref, opt_init) = match &p.binding {
                                AssignmentTargetMaybeDefault::AssignmentTargetWithDefault(d) => {
                                    (&d.binding, Some(&d.init))
                                }
                                other => (other.to_assignment_target(), None),
                            };
                            if target_ref.as_simple_assignment_target().is_some()
                                && !(self.is_resumable()
                                    && opt_init.is_some_and(crate::resumable::expr_suspends))
                            {
                                let place = self.place(target_ref)?;
                                let src_val = if let Some(vs) = val_slot {
                                    let r = self.alloc()?;
                                    self.load_spill(r, vs)?;
                                    r
                                } else {
                                    value
                                };
                                let key_r = match &saved {
                                    SavedKey::Id(a) => Key::Id(*a),
                                    SavedKey::Reg(r) => Key::Register(*r),
                                    SavedKey::Spill(s) => {
                                        let r = self.alloc()?;
                                        self.load_spill(r, *s)?;
                                        Key::Register(r)
                                    }
                                };
                                let item = self.alloc()?;
                                self.get_key(item, src_val, &key_r)?;
                                if let Some(init) = opt_init {
                                    self.default_value(item, init)?;
                                }
                                self.store_place(&place, item)?;
                            } else {
                                let src_val = if let Some(vs) = val_slot {
                                    let r = self.alloc()?;
                                    self.load_spill(r, vs)?;
                                    r
                                } else {
                                    value
                                };
                                let item = self.alloc()?;
                                self.get_key(item, src_val, &key)?;
                                self.assign_default(&p.binding, item)?;
                            }
                        }
                    }
                    self.release(property_mark);
                    excluded.push(saved);
                }
                if let Some(rest) = &p.rest {
                    let src_val = if let Some(vs) = val_slot {
                        let r = self.alloc()?;
                        self.load_spill(r, vs)?;
                        r
                    } else {
                        value
                    };
                    let mut excl_keys = Vec::with_capacity(excluded.len());
                    for k in excluded {
                        match k {
                            SavedKey::Id(a) => excl_keys.push(Key::Id(a)),
                            SavedKey::Reg(r) => excl_keys.push(Key::Register(r)),
                            SavedKey::Spill(slot) => {
                                let r = self.alloc()?;
                                self.load_spill(r, slot)?;
                                excl_keys.push(Key::Register(r));
                            }
                        }
                    }
                    let object = self.object_rest(src_val, &excl_keys)?;
                    self.assign_pattern(&rest.target, object)?;
                }
                if spill_obj {
                    self.release_spill(sm);
                }
            }
            _ => {
                if self.is_resumable() && target_suspends(target) {
                    let sm = self.spill_mark();
                    let val_slot = self.spill(value)?;
                    let place = self.place(target)?;
                    let val = self.alloc()?;
                    self.load_spill(val, val_slot)?;
                    self.store_place(&place, val)?;
                    self.release_spill(sm);
                } else {
                    let place = self.place(target)?;
                    self.store_place(&place, value)?;
                }
            }
        }
        self.release(mark);
        Ok(())
    }

    fn rest_key(&mut self, key: &PropertyKey<'a>, _rest: bool) -> Result<Key> {
        let key = self.property_key(key)?;
        if let Key::Register(reg) = key {
            self.call_builtin(reg, 549, &[reg])?;
        }
        Ok(key)
    }

    fn assign_default(
        &mut self,
        binding: &AssignmentTargetMaybeDefault<'a>,
        value: u8,
    ) -> Result<()> {
        match binding {
            AssignmentTargetMaybeDefault::AssignmentTargetWithDefault(p) => {
                self.default_value(value, &p.init)?;
                self.assign_pattern(&p.binding, value)
            }
            target => self.assign_pattern(target.to_assignment_target(), value),
        }
    }
}
