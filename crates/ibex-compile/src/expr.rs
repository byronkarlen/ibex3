//! Expressions preserve evaluation order, receivers, and short-circuit values.

use ibex_bc::Opcode;
use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::{
    CompileError, Result,
    lower::{Key, Lower, Place},
    opt,
};

impl<'a> Lower<'_, '_, 'a> {
    // @ref LLP 0001#35-typescript-frontend-and-aot-compiler-ibex-compile — stable leaf inlining
    fn inline_call(
        &mut self,
        callee: &Expression<'a>,
        arguments: &[Argument<'a>],
        dst: u8,
    ) -> Result<bool> {
        let Expression::Identifier(id) = callee else {
            return Ok(false);
        };
        let Some(&function) = self
            .analysis
            .symbol(id)
            .and_then(|s| self.analysis.facts.inline.get(&s))
        else {
            return Ok(false);
        };
        let unit = self.analysis.functions[function as usize];
        let params = unit.params().unwrap();
        if self.next_reg as usize + arguments.len().max(params.items.len()) + 24 > 256 {
            return Ok(false);
        }
        let mark = self.mark();
        let mut values = Vec::new();
        // All arguments, including unused extras, must run before the inlined body.
        for argument in arguments {
            values.push(self.expr(argument.to_expression())?);
        }
        let saved_numbers = self.numbers.clone();
        let mut saved_bindings = Vec::new();
        for (index, param) in params.items.iter().enumerate() {
            let BindingPattern::BindingIdentifier(id) = &param.pattern else {
                unreachable!()
            };
            let symbol = id.symbol_id.get().unwrap();
            let value = if let Some(&reg) = values.get(index) {
                if opt::is_number(
                    arguments[index].to_expression(),
                    self.analysis,
                    &saved_numbers,
                ) {
                    self.numbers.insert(symbol);
                }
                reg
            } else {
                let reg = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[reg]);
                reg
            };
            saved_bindings.push((symbol, self.bindings.insert(symbol, value)));
        }
        self.expr_into(self.analysis.facts.returns[function as usize].unwrap(), dst)?;
        for (symbol, previous) in saved_bindings.into_iter().rev() {
            if let Some(reg) = previous {
                self.bindings.insert(symbol, reg);
            } else {
                self.bindings.remove(&symbol);
            }
        }
        self.numbers = saved_numbers;
        self.release(mark);
        Ok(true)
    }

    pub fn discard_expression(&mut self, expression: &Expression<'a>) -> Result<()> {
        let prev_span = self.ir.set_span(Some(expression.span().start));
        let result = self.discard_expression_inner(expression);
        self.ir.set_span(prev_span);
        result
    }

    fn discard_expression_inner(&mut self, expression: &Expression<'a>) -> Result<()> {
        match expression.without_parentheses() {
            Expression::AssignmentExpression(e)
                if e.operator.to_binary_operator().is_some()
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &e.left
                    && let Some(symbol) = self.analysis.symbol(id)
                    && !self.analysis.is_cell(symbol)
                    && !self.analysis.needs_tdz(symbol)
                    && !self.analysis.scoping.symbol_flags(symbol).is_const_variable()
                    && let Some(&local) = self.locals.get(&symbol) =>
            {
                let old = self.alloc()?;
                self.mov(old, local);
                let right = self.expr(&e.right)?;
                let numeric = self.numbers.contains(&symbol)
                    && opt::is_number(&e.right, self.analysis, &self.numbers);
                self.binary_regs(
                    e.operator.to_binary_operator().unwrap().as_str(),
                    local,
                    old,
                    right,
                    numeric,
                )?;
            }
            Expression::UpdateExpression(e)
                if let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &e.argument
                    && let Some(symbol) = self.analysis.symbol(id)
                    && self.numbers.contains(&symbol)
                    && !self.analysis.is_cell(symbol)
                    && !self.analysis.needs_tdz(symbol)
                    && !self.analysis.scoping.symbol_flags(symbol).is_const_variable()
                    && let Some(&local) = self.locals.get(&symbol) =>
            {
                let delta: i8 = if e.operator.as_str() == "++" { 1 } else { -1 };
                self.emit(Opcode::AddI8N, &[local, local, delta as u8]);
            }
            _ => {
                self.expr(expression)?;
            }
        }
        Ok(())
    }

    pub fn expr(&mut self, expression: &Expression<'a>) -> Result<u8> {
        let dst = self.alloc()?;
        self.expr_into(expression, dst)?;
        Ok(dst)
    }

    pub fn expr_into(&mut self, expression: &Expression<'a>, dst: u8) -> Result<()> {
        let prev_span = self.ir.set_span(Some(expression.span().start));
        let result = self.expr_into_inner(expression, dst);
        self.ir.set_span(prev_span);
        result
    }

    fn expr_into_inner(&mut self, expression: &Expression<'a>, dst: u8) -> Result<()> {
        let mark = self.mark();
        if let Some(number) = opt::numeric_constant(expression) {
            self.number(dst, number)?;
            return Ok(());
        }
        match expression {
            Expression::NumericLiteral(n) => self.number(dst, n.value)?,
            Expression::BooleanLiteral(b) => self.emit(
                if b.value {
                    Opcode::LoadTrue
                } else {
                    Opcode::LoadFalse
                },
                &[dst],
            ),
            Expression::NullLiteral(_) => self.emit(Opcode::LoadNull, &[dst]),
            Expression::StringLiteral(s) => self.string(dst, &s.value.display().to_string()),
            Expression::BigIntLiteral(n) => {
                let base = self.alloc_n(3)?;
                self.get_global(base, "BigInt")?;
                self.emit(Opcode::LoadUndef, &[base + 1]);
                self.string(base + 2, n.value.as_str());
                self.emit(Opcode::Call, &[dst, base, 1]);
            }
            Expression::RegExpLiteral(r) => {
                let base = self.alloc_n(4)?;
                self.get_global(base, "RegExp")?;
                self.emit(Opcode::LoadUndef, &[base + 1]);
                self.string(base + 2, r.regex.pattern.text.as_str());
                self.string(base + 3, &r.regex.flags.to_string());
                self.emit(Opcode::Construct, &[dst, base, 2]);
            }
            Expression::Identifier(id) => {
                self.load_binding(dst, self.analysis.symbol(id), id.name.as_str())?
            }
            Expression::ThisExpression(_) => self.load_this(dst),
            Expression::ParenthesizedExpression(e) => self.expr_into(&e.expression, dst)?,
            Expression::BinaryExpression(e) => {
                self.binary(e.operator.as_str(), &e.left, &e.right, dst)?
            }
            Expression::LogicalExpression(e) => {
                self.expr_into(&e.left, dst)?;
                let end = self.ir.label();
                match e.operator.as_str() {
                    "&&" => self.ir.branch(Opcode::JFalse, &[dst], end),
                    "||" => self.ir.branch(Opcode::JTrue, &[dst], end),
                    "??" => {
                        let rhs = self.ir.label();
                        self.branch_nullish(dst, rhs)?;
                        self.ir.jump(end);
                        self.ir.bind(rhs);
                    }
                    _ => unreachable!(),
                }
                self.expr_into(&e.right, dst)?;
                self.ir.bind(end);
            }
            Expression::ConditionalExpression(e) => {
                let otherwise = self.ir.label();
                let end = self.ir.label();
                self.branch_condition(&e.test, otherwise, false)?;
                self.release(mark);
                self.expr_into(&e.consequent, dst)?;
                self.ir.jump(end);
                self.ir.bind(otherwise);
                self.expr_into(&e.alternate, dst)?;
                self.ir.bind(end);
            }
            Expression::SequenceExpression(e) => {
                for e in &e.expressions {
                    self.expr_into(e, dst)?;
                }
            }
            Expression::UnaryExpression(e) => self.unary(e, dst)?,
            Expression::UpdateExpression(e) => self.update(e, dst)?,
            Expression::AssignmentExpression(e) => self.assignment(e, dst)?,
            Expression::StaticMemberExpression(e) => {
                let obj = self.expr(&e.object)?;
                self.get_id(dst, obj, e.property.name.as_str())?;
            }
            Expression::ComputedMemberExpression(e) => {
                let obj = self.expr(&e.object)?;
                let key = self.expr(&e.expression)?;
                self.emit(Opcode::GetByVal, &[dst, obj, key]);
            }
            Expression::CallExpression(e) => {
                self.call(&e.callee, &e.arguments, dst, false, e.optional)?
            }
            Expression::NewExpression(e) => self.call(&e.callee, &e.arguments, dst, true, false)?,
            Expression::FunctionExpression(f) => {
                self.closure(dst, self.analysis.function_ids[&f.scope_id.get().unwrap()])?
            }
            Expression::ArrowFunctionExpression(f) => {
                self.closure(dst, self.analysis.function_ids[&f.scope_id.get().unwrap()])?
            }
            Expression::ObjectExpression(o) => self.object(o, dst)?,
            Expression::ArrayExpression(a) => self.array(a, dst)?,
            Expression::ClassExpression(c) => self.class(c, dst)?,
            Expression::TemplateLiteral(t) => {
                self.string(
                    dst,
                    &t.quasis[0]
                        .value
                        .cooked
                        .map(|s| s.display().to_string())
                        .unwrap_or_else(|| t.quasis[0].value.raw.to_string()),
                );
                for (index, expression) in t.expressions.iter().enumerate() {
                    let value = self.expr(expression)?;
                    self.emit(Opcode::Add, &[dst, dst, value]);
                    self.release(mark);
                    let text = t.quasis[index + 1]
                        .value
                        .cooked
                        .map(|s| s.display().to_string())
                        .unwrap_or_else(|| t.quasis[index + 1].value.raw.to_string());
                    if !text.is_empty() {
                        let text_reg = self.alloc()?;
                        self.string(text_reg, &text);
                        self.emit(Opcode::Add, &[dst, dst, text_reg]);
                        self.release(mark);
                    }
                }
            }
            Expression::TSAsExpression(e) => self.expr_into(&e.expression, dst)?,
            Expression::TSSatisfiesExpression(e) => self.expr_into(&e.expression, dst)?,
            Expression::TSTypeAssertion(e) => self.expr_into(&e.expression, dst)?,
            Expression::TSNonNullExpression(e) => self.expr_into(&e.expression, dst)?,
            Expression::TSInstantiationExpression(e) => self.expr_into(&e.expression, dst)?,
            Expression::ChainExpression(e) => self.chain(&e.expression, dst)?,
            _ => {
                return Err(CompileError::new(format!(
                    "unsupported expression at byte {}",
                    expression.span().start
                )));
            }
        }
        self.release(mark);
        Ok(())
    }

    fn binary(
        &mut self,
        op: &str,
        left: &Expression<'a>,
        right: &Expression<'a>,
        dst: u8,
    ) -> Result<()> {
        let numeric = opt::is_number(left, self.analysis, &self.numbers)
            && opt::is_number(right, self.analysis, &self.numbers);
        let a = if self.is_temp(dst) {
            self.expr_into(left, dst)?;
            dst
        } else {
            self.expr(left)?
        };
        if numeric
            && matches!(op, "+" | "-" | "&")
            && let Some(n) = opt::numeric_constant(right)
            && n.fract() == 0.0
            && if op == "-" {
                (-127.0..=127.0).contains(&n) && n != 0.0
            } else {
                (-128.0..=127.0).contains(&n) && !(op == "+" && n == 0.0 && n.is_sign_negative())
            }
        {
            let imm = if op == "-" { -(n as i8) } else { n as i8 };
            self.emit(
                if op == "&" {
                    Opcode::BitAndI8N
                } else {
                    Opcode::AddI8N
                },
                &[dst, a, imm as u8],
            );
            return Ok(());
        }
        let b = self.expr(right)?;
        self.binary_regs(op, dst, a, b, numeric)
    }

    pub fn binary_regs(&mut self, op: &str, dst: u8, a: u8, b: u8, numeric: bool) -> Result<()> {
        if let Some(opcode) = opt::binary_opcode(op, numeric) {
            self.emit(opcode, &[dst, a, b]);
        } else if op == "**" {
            self.power(dst, a, b)?;
        } else {
            return Err(CompileError::new(format!("unsupported operator {op}")));
        }
        Ok(())
    }

    fn unary(&mut self, expression: &UnaryExpression<'a>, dst: u8) -> Result<()> {
        if expression.operator.as_str() == "delete" {
            match &expression.argument {
                Expression::StaticMemberExpression(e) => {
                    let obj = self.expr(&e.object)?;
                    let [a, b] = self.atom(e.property.name.as_str())?.to_le_bytes();
                    self.emit(Opcode::DeleteById, &[dst, obj, a, b]);
                }
                Expression::ComputedMemberExpression(e) => {
                    let obj = self.expr(&e.object)?;
                    let key = self.expr(&e.expression)?;
                    self.emit(Opcode::DeleteByVal, &[dst, obj, key]);
                }
                _ => {
                    self.expr(&expression.argument)?;
                    self.emit(Opcode::LoadTrue, &[dst]);
                }
            }
            return Ok(());
        }
        let argument = self.expr(&expression.argument)?;
        match expression.operator.as_str() {
            "-" => self.emit(Opcode::Neg, &[dst, argument]),
            "!" => self.emit(Opcode::Not, &[dst, argument]),
            "~" => self.emit(Opcode::BitNot, &[dst, argument]),
            "typeof" => self.emit(Opcode::TypeOf, &[dst, argument]),
            "void" => self.emit(Opcode::LoadUndef, &[dst]),
            "+" => {
                let zero = self.alloc()?;
                self.number(zero, 0.0)?;
                self.emit(Opcode::Sub, &[dst, argument, zero]);
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    pub fn branch_nullish(&mut self, value: u8, target: crate::ir::Label) -> Result<()> {
        let mark = self.mark();
        let null = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[null]);
        self.ir.branch(Opcode::JStrictEq, &[value, null], target);
        self.emit(Opcode::LoadNull, &[null]);
        self.ir.branch(Opcode::JStrictEq, &[value, null], target);
        self.release(mark);
        Ok(())
    }

    pub fn place(&mut self, target: &AssignmentTarget<'a>) -> Result<Place> {
        if let Some(simple) = target.as_simple_assignment_target() {
            self.simple_place(simple)
        } else {
            Err(CompileError::new(
                "destructuring target used as a single reference",
            ))
        }
    }

    fn simple_place(&mut self, target: &SimpleAssignmentTarget<'a>) -> Result<Place> {
        match target {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => Ok(Place::Binding(
                self.analysis.symbol(id),
                id.name.to_string(),
            )),
            SimpleAssignmentTarget::StaticMemberExpression(e) => {
                let obj = self.expr(&e.object)?;
                Ok(Place::Property(
                    obj,
                    Key::Id(self.atom(e.property.name.as_str())?),
                ))
            }
            SimpleAssignmentTarget::ComputedMemberExpression(e) => {
                let obj = self.expr(&e.object)?;
                let key = self.expr(&e.expression)?;
                Ok(Place::Property(obj, Key::Register(key)))
            }
            _ => Err(CompileError::new("unsupported assignment reference")),
        }
    }

    fn assignment(&mut self, expression: &AssignmentExpression<'a>, dst: u8) -> Result<()> {
        if expression.operator.as_str() == "=" {
            if expression.left.as_simple_assignment_target().is_some() {
                let place = self.place(&expression.left)?;
                self.expr_into(&expression.right, dst)?;
                self.store_place(&place, dst)?;
            } else {
                self.expr_into(&expression.right, dst)?;
                self.assign_pattern(&expression.left, dst)?;
            }
            return Ok(());
        }
        let place = self.place(&expression.left)?;
        let old = self.alloc()?;
        self.load_place(old, &place)?;
        if let Some(operator) = expression.operator.to_logical_operator() {
            let end = self.ir.label();
            self.mov(dst, old);
            match operator.as_str() {
                "&&" => self.ir.branch(Opcode::JFalse, &[old], end),
                "||" => self.ir.branch(Opcode::JTrue, &[old], end),
                "??" => {
                    let rhs = self.ir.label();
                    self.branch_nullish(old, rhs)?;
                    self.ir.jump(end);
                    self.ir.bind(rhs);
                }
                _ => unreachable!(),
            }
            self.expr_into(&expression.right, dst)?;
            self.store_place(&place, dst)?;
            self.ir.bind(end);
        } else {
            let right = self.expr(&expression.right)?;
            let numeric = matches!(&place, Place::Binding(Some(symbol), _) if self.numbers.contains(symbol))
                && opt::is_number(&expression.right, self.analysis, &self.numbers);
            let operator = expression.operator.to_binary_operator().unwrap();
            self.binary_regs(operator.as_str(), dst, old, right, numeric)?;
            self.store_place(&place, dst)?;
        }
        Ok(())
    }

    pub fn update(&mut self, expression: &UpdateExpression<'a>, dst: u8) -> Result<()> {
        let place = self.simple_place(&expression.argument)?;
        let old = self.alloc()?;
        self.load_place(old, &place)?;
        let value = self.alloc()?;
        let delta: i8 = if expression.operator.as_str() == "++" {
            1
        } else {
            -1
        };
        let numeric =
            matches!(&place, Place::Binding(Some(symbol), _) if self.numbers.contains(symbol));
        if numeric {
            self.emit(Opcode::AddI8N, &[value, old, delta as u8]);
        } else {
            let zero = self.alloc()?;
            self.number(zero, 0.0)?;
            self.emit(Opcode::Sub, &[old, old, zero]);
            self.number(zero, -(delta as f64))?;
            self.emit(Opcode::Sub, &[value, old, zero]);
        }
        self.store_place(&place, value)?;
        self.mov(dst, if expression.prefix { value } else { old });
        Ok(())
    }

    fn call(
        &mut self,
        callee: &Expression<'a>,
        arguments: &[Argument<'a>],
        dst: u8,
        construct: bool,
        optional: bool,
    ) -> Result<()> {
        if arguments.iter().any(|a| a.as_expression().is_none()) {
            return self.spread_call(callee, arguments, dst, construct);
        }
        let callee = callee.without_parentheses();
        if !construct && !optional && self.inline_call(callee, arguments, dst)? {
            return Ok(());
        }
        if !construct && !optional {
            match callee {
                Expression::StaticMemberExpression(e)
                    if arguments.is_empty() && e.property.name != "length" =>
                {
                    let mark = self.mark();
                    let obj = self.expr(&e.object)?;
                    if let Some(ic) = self.try_ic() {
                        let [a, b] = self.atom(e.property.name.as_str())?.to_le_bytes();
                        self.emit(Opcode::CallProp0, &[dst, obj, a, b, ic]);
                    } else {
                        let callee_reg = self.alloc()?;
                        self.get_id(callee_reg, obj, e.property.name.as_str())?;
                        self.call_registers(dst, callee_reg, Some(obj), &[])?;
                    }
                    self.release(mark);
                    return Ok(());
                }
                Expression::StaticMemberExpression(_) | Expression::ComputedMemberExpression(_) => {
                }
                _ if arguments.len() <= 3 => {
                    let mark = self.mark();
                    let callee_reg = self.expr(callee)?;
                    let mut arg_regs = [0u8; 3];
                    for (index, argument) in arguments.iter().enumerate() {
                        arg_regs[index] = self.expr(argument.to_expression())?;
                    }
                    match arguments.len() {
                        0 => self.emit(Opcode::Call0, &[dst, callee_reg]),
                        1 => self.emit(Opcode::Call1, &[dst, callee_reg, arg_regs[0]]),
                        2 => self.emit(Opcode::Call2, &[dst, callee_reg, arg_regs[0], arg_regs[1]]),
                        3 => self.emit(
                            Opcode::Call3,
                            &[dst, callee_reg, arg_regs[0], arg_regs[1], arg_regs[2]],
                        ),
                        _ => unreachable!(),
                    }
                    self.release(mark);
                    return Ok(());
                }
                _ => {}
            }
        }
        let base = self.alloc_n(arguments.len() + 2)?;
        if !construct {
            match callee {
                Expression::StaticMemberExpression(e) => {
                    self.expr_into(&e.object, base + 1)?;
                    self.get_id(base, base + 1, e.property.name.as_str())?;
                }
                Expression::ComputedMemberExpression(e) => {
                    self.expr_into(&e.object, base + 1)?;
                    let mark = self.mark();
                    let key = self.expr(&e.expression)?;
                    self.emit(Opcode::GetByVal, &[base, base + 1, key]);
                    self.release(mark);
                }
                _ => {
                    self.expr_into(callee, base)?;
                    self.emit(Opcode::LoadUndef, &[base + 1]);
                }
            }
        } else {
            self.expr_into(callee, base)?;
            self.emit(Opcode::LoadUndef, &[base + 1]);
        }
        let skip = self.ir.label();
        let end = self.ir.label();
        if optional {
            self.branch_nullish(base, skip)?;
        }
        for (index, argument) in arguments.iter().enumerate() {
            self.expr_into(argument.to_expression(), base + 2 + index as u8)?;
        }
        self.emit(
            if construct {
                Opcode::Construct
            } else {
                Opcode::Call
            },
            &[dst, base, arguments.len() as u8],
        );
        if optional {
            self.ir.jump(end);
            self.ir.bind(skip);
            self.emit(Opcode::LoadUndef, &[dst]);
            self.ir.bind(end);
        }
        Ok(())
    }

    fn chain(&mut self, expression: &ChainElement<'a>, dst: u8) -> Result<()> {
        match expression {
            ChainElement::CallExpression(e) => {
                self.call(&e.callee, &e.arguments, dst, false, e.optional)
            }
            ChainElement::StaticMemberExpression(e) => {
                let obj = self.expr(&e.object)?;
                let skip = self.ir.label();
                let end = self.ir.label();
                if e.optional {
                    self.branch_nullish(obj, skip)?;
                }
                self.get_id(dst, obj, e.property.name.as_str())?;
                self.ir.jump(end);
                self.ir.bind(skip);
                self.emit(Opcode::LoadUndef, &[dst]);
                self.ir.bind(end);
                Ok(())
            }
            ChainElement::ComputedMemberExpression(e) => {
                let obj = self.expr(&e.object)?;
                let skip = self.ir.label();
                let end = self.ir.label();
                if e.optional {
                    self.branch_nullish(obj, skip)?;
                }
                let key = self.expr(&e.expression)?;
                self.emit(Opcode::GetByVal, &[dst, obj, key]);
                self.ir.jump(end);
                self.ir.bind(skip);
                self.emit(Opcode::LoadUndef, &[dst]);
                self.ir.bind(end);
                Ok(())
            }
            _ => Err(CompileError::new("unsupported optional chain")),
        }
    }
}
