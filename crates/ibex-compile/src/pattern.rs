//! Binding and assignment destructuring share value extraction, not reference evaluation.

use ibex_bc::Opcode;
use oxc_ast::ast::*;

use crate::{CompileError, Result, lower::Lower};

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
                if p.rest.is_some() {
                    return Err(CompileError::new(
                        "object rest destructuring is unsupported",
                    ));
                }
                for property in &p.properties {
                    let key = self.property_key(&property.key)?;
                    let item = self.alloc()?;
                    self.get_key(item, value, &key);
                    self.bind_pattern(&property.value, item)?;
                    self.release(mark);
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
                if p.rest.is_some() {
                    return Err(CompileError::new("object rest assignment is unsupported"));
                }
                for property in &p.properties {
                    let item = self.alloc()?;
                    match property {
                        AssignmentTargetProperty::AssignmentTargetPropertyIdentifier(p) => {
                            self.get_id(item, value, p.binding.name.as_str())?;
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
                            let key = self.property_key(&p.name)?;
                            self.get_key(item, value, &key);
                            self.assign_default(&p.binding, item)?;
                        }
                    }
                    self.release(mark);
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
