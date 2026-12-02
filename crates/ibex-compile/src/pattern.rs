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
                self.store_binding(id.symbol_id.get(), id.name.as_str(), value)?
            }
            BindingPattern::AssignmentPattern(p) => {
                let temp = self.alloc()?;
                self.mov(temp, value);
                self.default_value(temp, &p.right)?;
                self.bind_pattern(&p.left, temp)?;
            }
            BindingPattern::ArrayPattern(p) => {
                for (index, binding) in p.elements.iter().enumerate() {
                    if let Some(binding) = binding {
                        let key = self.alloc()?;
                        self.number(key, index as f64)?;
                        let item = self.alloc()?;
                        self.emit(Opcode::GetByVal, &[item, value, key]);
                        self.bind_pattern(binding, item)?;
                        self.release(mark);
                    }
                }
                if let Some(rest) = &p.rest {
                    let array = self.array_rest(value, p.elements.len())?;
                    self.bind_pattern(&rest.argument, array)?;
                }
            }
            BindingPattern::ObjectPattern(p) => {
                let mut excluded = Vec::new();
                for property in &p.properties {
                    let key = self.rest_key(&property.key, p.rest.is_some())?;
                    let property_mark = self.mark();
                    let item = self.alloc()?;
                    self.get_key(item, value, &key);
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

    fn array_rest(&mut self, value: u8, start: usize) -> Result<u8> {
        let result = self.alloc()?;
        let method = self.alloc()?;
        self.get_id(method, value, "slice")?;
        let start_reg = self.alloc()?;
        self.number(start_reg, start as f64)?;
        self.call_registers(result, method, Some(value), &[start_reg])?;
        Ok(result)
    }

    pub fn assign_pattern(&mut self, target: &AssignmentTarget<'a>, value: u8) -> Result<()> {
        let mark = self.mark();
        match target {
            AssignmentTarget::ArrayAssignmentTarget(p) => {
                for (index, binding) in p.elements.iter().enumerate() {
                    if let Some(binding) = binding {
                        let key = self.alloc()?;
                        self.number(key, index as f64)?;
                        let item = self.alloc()?;
                        self.emit(Opcode::GetByVal, &[item, value, key]);
                        self.assign_default(binding, item)?;
                        self.release(mark);
                    }
                }
                if let Some(rest) = &p.rest {
                    let array = self.array_rest(value, p.elements.len())?;
                    self.assign_pattern(&rest.target, array)?;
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
                    self.get_key(item, value, &key);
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
