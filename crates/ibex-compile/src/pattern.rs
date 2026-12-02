//! Binding and assignment destructuring share value extraction, not reference evaluation.

use ibex_bc::Opcode;
use oxc_ast::ast::*;

use crate::{
    Result,
    lower::{Key, Lower},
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
                let (iterator, next, done) = self.open_iterator(value)?;
                if p.elements.is_empty() && p.rest.is_none() {
                    self.iterator_close(iterator, done, false)?;
                } else {
                    let exc = self.alloc()?;
                    let try_start = self.ir.label();
                    let try_end = self.ir.label();
                    let catch_label = self.ir.label();
                    let end = self.ir.label();
                    let body_mark = self.mark();
                    self.ir.bind(try_start);
                    for binding in &p.elements {
                        if let Some(binding) = binding {
                            let item = self.alloc()?;
                            self.iterator_step(iterator, next, done, Some(item))?;
                            self.bind_pattern(binding, item)?;
                        } else {
                            self.iterator_step(iterator, next, done, None)?;
                        }
                        self.release(body_mark);
                    }
                    if let Some(rest) = &p.rest {
                        let array = self.iterator_rest(iterator, next, done)?;
                        self.bind_pattern(&rest.argument, array)?;
                        self.release(body_mark);
                    }
                    self.ir.bind(try_end);
                    self.iterator_close(iterator, done, false)?;
                    self.ir.jump(end);
                    self.ir.bind(catch_label);
                    self.ir.handler(try_start, try_end, catch_label, exc);
                    self.iterator_close(iterator, done, true)?;
                    self.emit(Opcode::Throw, &[exc]);
                    self.ir.bind(end);
                }
            }
            BindingPattern::ObjectPattern(p) => {
                let mut excluded = Vec::new();
                for property in &p.properties {
                    let key = self.rest_key(&property.key, p.rest.is_some())?;
                    let property_mark = self.mark();
                    let item = self.alloc()?;
                    self.get_key(item, value, &key)?;
                    self.bind_pattern(&property.value, item)?;
                    self.release(property_mark);
                    excluded.push(key);
                }
                if let Some(rest) = &p.rest {
                    let object = self.object_rest(value, &excluded)?;
                    self.bind_pattern(&rest.argument, object)?;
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
                let (iterator, next, done) = self.open_iterator(value)?;
                if p.elements.is_empty() && p.rest.is_none() {
                    self.iterator_close(iterator, done, false)?;
                } else {
                    let exc = self.alloc()?;
                    let try_start = self.ir.label();
                    let try_end = self.ir.label();
                    let catch_label = self.ir.label();
                    let end = self.ir.label();
                    let body_mark = self.mark();
                    self.ir.bind(try_start);
                    for binding in &p.elements {
                        if let Some(binding) = binding {
                            let item = self.alloc()?;
                            self.iterator_step(iterator, next, done, Some(item))?;
                            self.assign_default(binding, item)?;
                        } else {
                            self.iterator_step(iterator, next, done, None)?;
                        }
                        self.release(body_mark);
                    }
                    if let Some(rest) = &p.rest {
                        let array = self.iterator_rest(iterator, next, done)?;
                        self.assign_pattern(&rest.target, array)?;
                        self.release(body_mark);
                    }
                    self.ir.bind(try_end);
                    self.iterator_close(iterator, done, false)?;
                    self.ir.jump(end);
                    self.ir.bind(catch_label);
                    self.ir.handler(try_start, try_end, catch_label, exc);
                    self.iterator_close(iterator, done, true)?;
                    self.emit(Opcode::Throw, &[exc]);
                    self.ir.bind(end);
                }
            }
            AssignmentTarget::ObjectAssignmentTarget(p) => {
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
                    let property_mark = self.mark();
                    let item = self.alloc()?;
                    self.get_key(item, value, &key)?;
                    match property {
                        AssignmentTargetProperty::AssignmentTargetPropertyIdentifier(p) => {
                            if let Some(init) = &p.init {
                                self.default_value(item, init)?;
                            }
                            self.store_binding(
                                self.analysis.symbol(&p.binding),
                                p.binding.name.as_str(),
                                item,
                            )?;
                        }
                        AssignmentTargetProperty::AssignmentTargetPropertyProperty(p) => {
                            self.assign_default(&p.binding, item)?;
                        }
                    }
                    self.release(property_mark);
                    excluded.push(key);
                }
                if let Some(rest) = &p.rest {
                    let object = self.object_rest(value, &excluded)?;
                    self.assign_pattern(&rest.target, object)?;
                }
            }
            _ => {
                let place = self.place(target)?;
                self.store_place(&place, value)?;
            }
        }
        self.release(mark);
        Ok(())
    }

    fn rest_key(&mut self, key: &PropertyKey<'a>, rest: bool) -> Result<Key> {
        let key = self.property_key(key)?;
        if !rest {
            return Ok(key);
        }
        if let Key::Register(reg) = key {
            let object = self.alloc()?;
            self.emit(Opcode::NewObject, &[object, 1]);
            let zero = self.alloc()?;
            self.number(zero, 0.0)?;
            self.emit(Opcode::PutByVal, &[object, reg, zero]);
            let reflect = self.alloc()?;
            self.get_global(reflect, "Reflect")?;
            let method = self.alloc()?;
            self.get_id(method, reflect, "ownKeys")?;
            let keys = self.alloc()?;
            self.call_registers(keys, method, Some(reflect), &[object])?;
            self.emit(Opcode::GetByVal, &[reg, keys, zero]);
            Ok(Key::Register(reg))
        } else {
            Ok(key)
        }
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
