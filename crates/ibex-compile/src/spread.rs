//! Dynamic argument lists use the standard iterable and apply/construct APIs.

use ibex_bc::Opcode;
use oxc_ast::ast::*;

use crate::{Result, lower::Lower};

impl<'a> Lower<'_, '_, 'a> {
    pub(super) fn append_iterable(&mut self, dst: u8, value: u8) -> Result<()> {
        let mark = self.mark();
        let ign = self.alloc()?;
        self.call_builtin(
            ign,
            crate::class::BUILTIN_ARRAY_APPEND_ITERABLE,
            &[dst, value],
        )?;
        self.release(mark);
        Ok(())
    }

    pub(super) fn spread_call(
        &mut self,
        callee: &Expression<'a>,
        arguments: &[Argument<'a>],
        dst: u8,
        construct: bool,
    ) -> Result<()> {
        let function = self.alloc()?;
        let receiver = self.alloc()?;
        match callee.without_parentheses() {
            Expression::StaticMemberExpression(m) if !construct => {
                self.expr_into(&m.object, receiver)?;
                self.get_id(function, receiver, m.property.name.as_str())?;
            }
            Expression::ComputedMemberExpression(m) if !construct => {
                self.expr_into(&m.object, receiver)?;
                let key = self.expr(&m.expression)?;
                self.emit(Opcode::GetByVal, &[function, receiver, key]);
            }
            Expression::PrivateFieldExpression(m) if !construct => {
                self.expr_into(&m.object, receiver)?;
                let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                self.emit_private_get(function, receiver, class_id, priv_idx)?;
            }
            Expression::ChainExpression(ch) if !construct => {
                let (fn_reg, recv_reg) = self.chain_with_receiver(&ch.expression)?;
                self.mov(function, fn_reg);
                self.mov(receiver, recv_reg);
            }
            _ => {
                self.expr_into(callee, function)?;
                self.emit(Opcode::LoadUndef, &[receiver]);
            }
        }
        let args = self.alloc()?;
        self.emit_u16(Opcode::NewArray, args, 0);
        let mark = self.mark();
        for argument in arguments {
            match argument {
                Argument::SpreadElement(s) => {
                    let value = self.expr(&s.argument)?;
                    self.append_iterable(args, value)?;
                }
                e => {
                    let value = self.expr(e.to_expression())?;
                    self.emit(Opcode::ArrayPush, &[args, value]);
                }
            }
            self.release(mark);
        }
        if self.analysis.uses_arguments {
            self.emit_tracked_spread_call(dst, function, receiver, args, construct)?;
        } else {
            let method = self.alloc()?;
            if construct {
                let reflect = self.alloc()?;
                self.get_global(reflect, "Reflect")?;
                self.get_id(method, reflect, "construct")?;
                self.call_registers(dst, method, Some(reflect), &[function, args])?;
            } else {
                self.get_id(method, function, "apply")?;
                self.call_registers(dst, method, Some(function), &[receiver, args])?;
            }
        }
        Ok(())
    }
}
