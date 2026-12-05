//! Expressions preserve evaluation order, receivers, and short-circuit values.

use ibex_bc::Opcode;
use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::{
    CompileError, Result,
    lower::{Key, Lower, Place},
    opt,
    resumable::{args_suspend, expr_suspends, target_suspends},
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
                let pat_str = r.regex.pattern.text.as_str();
                let flg_str = r.regex.flags.to_string();
                validate_regexp_literal(pat_str, &flg_str)?;
                let mark = self.mark();
                let pat = self.alloc()?;
                self.string(pat, pat_str);
                let flg = self.alloc()?;
                self.string(flg, &flg_str);
                self.call_builtin(dst, crate::class::BUILTIN_REGEXP_CTOR, &[pat, flg])?;
                self.release(mark);
            }
            Expression::Identifier(id) => {
                self.load_binding(dst, self.analysis.symbol(id), id.name.as_str())?
            }
            Expression::ThisExpression(_) => self.load_this(dst)?,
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
                if matches!(e.object, Expression::Super(_)) {
                    let key = Key::Id(self.atom(e.property.name.as_str())?);
                    self.emit_super_get(dst, &key)?;
                } else {
                    let obj = self.expr(&e.object)?;
                    self.get_id(dst, obj, e.property.name.as_str())?;
                }
            }
            Expression::ComputedMemberExpression(e) => {
                if matches!(e.object, Expression::Super(_)) {
                    let key = self.expr(&e.expression)?;
                    self.emit_super_get(dst, &Key::Register(key))?;
                } else if self.is_resumable() && expr_suspends(&e.expression) {
                    let spill_mark = self.spill_mark();
                    let obj = self.expr(&e.object)?;
                    let obj_slot = self.spill(obj)?;
                    let key = self.expr(&e.expression)?;
                    let obj2 = self.alloc()?;
                    self.load_spill(obj2, obj_slot)?;
                    self.emit(Opcode::GetByVal, &[dst, obj2, key]);
                    self.release_spill(spill_mark);
                } else {
                    let obj = self.expr(&e.object)?;
                    let key = self.expr(&e.expression)?;
                    self.emit(Opcode::GetByVal, &[dst, obj, key]);
                }
            }
            Expression::PrivateFieldExpression(e) => {
                let obj = self.expr(&e.object)?;
                let (class_id, priv_idx) = self.analysis.private_refs[&e.span.start];
                self.emit_private_get(dst, obj, class_id, priv_idx)?;
            }
            Expression::PrivateInExpression(e) => {
                let obj = self.expr(&e.right)?;
                let (class_id, priv_idx) = self.analysis.private_refs[&e.span.start];
                self.emit_private_in(dst, obj, class_id, priv_idx)?;
            }
            Expression::CallExpression(e) => {
                if let Some(&(dep_mod, dep_kind)) = self.analysis.cjs_requires.get(&e.span.start) {
                    self.emit_cjs_require(dst, dep_mod, dep_kind)?;
                } else if e.arguments.is_empty()
                    && !e.optional
                    && let Expression::Identifier(id) = &e.callee
                    && id.name == "__ibex_argc"
                    && self.analysis.symbol(id).is_none()
                {
                    self.needs_argc = true;
                    self.call_builtin(dst, crate::class::BUILTIN_CALL_ARGC, &[])?;
                } else {
                    self.call(&e.callee, &e.arguments, dst, false, e.optional)?;
                }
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
                if self.is_resumable() && t.expressions.iter().any(expr_suspends) {
                    self.resumable_template(t, dst)?;
                } else {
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
            }
            Expression::TaggedTemplateExpression(t) => self.tagged_template(t, dst)?,
            Expression::YieldExpression(y) => {
                if y.delegate {
                    let arg = y
                        .argument
                        .as_ref()
                        .ok_or_else(|| CompileError::new("yield* requires an operand"))?;
                    self.emit_yield_star(arg, dst, y.span.start)?;
                } else {
                    self.emit_suspend_kind(y.argument.as_ref(), dst, y.span.start, false)?;
                }
            }
            Expression::AwaitExpression(a) => {
                self.emit_suspend_kind(Some(&a.argument), dst, a.span.start, true)?;
            }
            Expression::ImportMeta(_) => {
                let meta_reg = self.synth_reg(crate::scope::SynthId::ImportMeta)?;
                self.mov(dst, meta_reg);
            }
            Expression::NewTarget(_) => {
                self.call_builtin(dst, 462, &[])?;
            }
            Expression::ImportExpression(ie) => {
                self.emit_import_expr(ie, dst)?;
            }
            Expression::TSAsExpression(e) => self.expr_into(&e.expression, dst)?,
            Expression::TSSatisfiesExpression(e) => self.expr_into(&e.expression, dst)?,
            Expression::TSTypeAssertion(e) => self.expr_into(&e.expression, dst)?,
            Expression::TSNonNullExpression(e) => self.expr_into(&e.expression, dst)?,
            Expression::TSInstantiationExpression(e) => self.expr_into(&e.expression, dst)?,
            Expression::ChainExpression(e) => self.chain(&e.expression, dst)?,
            Expression::JSXElement(e) => self.jsx_element(e, dst)?,
            Expression::JSXFragment(e) => self.jsx_fragment(e, dst)?,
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
        if self.is_resumable() && expr_suspends(right) {
            let spill_mark = self.spill_mark();
            let a = self.expr(left)?;
            let a_slot = self.spill(a)?;
            let b = self.expr(right)?;
            let a2 = self.alloc()?;
            self.load_spill(a2, a_slot)?;
            self.binary_regs(op, dst, a2, b, numeric)?;
            self.release_spill(spill_mark);
            return Ok(());
        }
        // Commutative `imm8 & expr`: pure numeric left operand has no side effects,
        // and BitAndI8N applies ToNumber (matching ToNumeric + TypeError on BigInt/Symbol).
        if op == "&"
            && let Some(n) = opt::numeric_constant(left)
            && n.fract() == 0.0
            && (-128.0..=127.0).contains(&n)
        {
            let b = if self.is_temp(dst) {
                self.expr_into(right, dst)?;
                dst
            } else {
                self.expr(right)?
            };
            self.emit(Opcode::BitAndI8N, &[dst, b, (n as i8) as u8]);
            return Ok(());
        }
        let a = if self.is_temp(dst) {
            self.expr_into(left, dst)?;
            dst
        } else {
            self.expr(left)?
        };
        if let Some(n) = opt::numeric_constant(right)
            && n.fract() == 0.0
        {
            if op == "&" && (-128.0..=127.0).contains(&n) {
                self.emit(Opcode::BitAndI8N, &[dst, a, (n as i8) as u8]);
                return Ok(());
            }
            if op == "-" && (-127.0..=127.0).contains(&n) && n != 0.0 {
                self.emit(Opcode::AddI8N, &[dst, a, (-(n as i8)) as u8]);
                return Ok(());
            }
            if op == "+"
                && numeric
                && (-128.0..=127.0).contains(&n)
                && !(n == 0.0 && n.is_sign_negative())
            {
                self.emit(Opcode::AddI8N, &[dst, a, (n as i8) as u8]);
                return Ok(());
            }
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
            match crate::ts::unwrap_parens_and_ts(&expression.argument) {
                Expression::StaticMemberExpression(e) => {
                    let obj = self.expr(&e.object)?;
                    let [a, b] = self.atom(e.property.name.as_str())?.to_le_bytes();
                    self.emit(Opcode::DeleteById, &[dst, obj, a, b]);
                }
                Expression::ComputedMemberExpression(e) => {
                    if self.is_resumable() && expr_suspends(&e.expression) {
                        let sm = self.spill_mark();
                        let obj = self.expr(&e.object)?;
                        let obj_slot = self.spill(obj)?;
                        let key = self.expr(&e.expression)?;
                        let obj2 = self.alloc()?;
                        self.load_spill(obj2, obj_slot)?;
                        self.emit(Opcode::DeleteByVal, &[dst, obj2, key]);
                        self.release_spill(sm);
                    } else {
                        let obj = self.expr(&e.object)?;
                        let key = self.expr(&e.expression)?;
                        self.emit(Opcode::DeleteByVal, &[dst, obj, key]);
                    }
                }
                Expression::ChainExpression(e) => {
                    self.delete_chain(&e.expression, dst)?;
                }
                _ => {
                    self.expr(&expression.argument)?;
                    self.emit(Opcode::LoadTrue, &[dst]);
                }
            }
            return Ok(());
        }
        if expression.operator.as_str() == "typeof"
            && let Expression::Identifier(id) = expression.argument.without_parentheses()
        {
            let symbol = self.analysis.symbol(id);
            let is_unbound_global = symbol
                .map(|s| {
                    !self.analysis.owners.contains_key(&s)
                        && !self.analysis.module_imports.contains_key(&s)
                })
                .unwrap_or(true)
                && !(self.analysis.is_cjs && (id.name == "module" || id.name == "exports"))
                && !self.analysis.injected_globals.contains_key(id.name.as_str())
                && !(id.name == "arguments"
                    && self.analysis.fn_arguments_target.contains_key(&self.id))
                && id.name != "globalThis"
                && id.name != "undefined";
            if is_unbound_global {
                let mark = self.mark();
                let g = self.alloc()?;
                let val = self.alloc()?;
                self.emit(Opcode::LoadGlobal, &[g]);
                self.get_id(val, g, &id.name)?;
                self.emit(Opcode::TypeOf, &[dst, val]);
                self.release(mark);
                return Ok(());
            }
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
                if matches!(e.object, Expression::Super(_)) {
                    Ok(Place::SuperProperty(Key::Id(
                        self.atom(e.property.name.as_str())?,
                    )))
                } else {
                    let obj = self.expr(&e.object)?;
                    Ok(Place::Property(
                        obj,
                        Key::Id(self.atom(e.property.name.as_str())?),
                    ))
                }
            }
            SimpleAssignmentTarget::ComputedMemberExpression(e) => {
                if matches!(e.object, Expression::Super(_)) {
                    let key = self.expr(&e.expression)?;
                    Ok(Place::SuperProperty(Key::Register(key)))
                } else if self.is_resumable() && expr_suspends(&e.expression) {
                    let sm = self.spill_mark();
                    let obj = self.expr(&e.object)?;
                    let obj_slot = self.spill(obj)?;
                    let key = self.expr(&e.expression)?;
                    let obj2 = self.alloc()?;
                    self.load_spill(obj2, obj_slot)?;
                    self.release_spill(sm);
                    Ok(Place::Property(obj2, Key::Register(key)))
                } else {
                    let obj = self.expr(&e.object)?;
                    let key = self.expr(&e.expression)?;
                    Ok(Place::Property(obj, Key::Register(key)))
                }
            }
            SimpleAssignmentTarget::PrivateFieldExpression(e) => {
                let obj = self.expr(&e.object)?;
                let (class_id, priv_idx) = self.analysis.private_refs[&e.span.start];
                Ok(Place::PrivateField(obj, class_id, priv_idx))
            }
            SimpleAssignmentTarget::TSAsExpression(e) => self.expr_as_place(&e.expression),
            SimpleAssignmentTarget::TSSatisfiesExpression(e) => self.expr_as_place(&e.expression),
            SimpleAssignmentTarget::TSTypeAssertion(e) => self.expr_as_place(&e.expression),
            SimpleAssignmentTarget::TSNonNullExpression(e) => self.expr_as_place(&e.expression),
        }
    }

    fn expr_as_place(&mut self, expr: &Expression<'a>) -> Result<Place> {
        match crate::ts::unwrap_parens_and_ts(expr) {
            Expression::Identifier(id) => Ok(Place::Binding(
                self.analysis.symbol(id),
                id.name.to_string(),
            )),
            Expression::StaticMemberExpression(e) => {
                if matches!(e.object, Expression::Super(_)) {
                    Ok(Place::SuperProperty(Key::Id(
                        self.atom(e.property.name.as_str())?,
                    )))
                } else {
                    let obj = self.expr(&e.object)?;
                    Ok(Place::Property(
                        obj,
                        Key::Id(self.atom(e.property.name.as_str())?),
                    ))
                }
            }
            Expression::ComputedMemberExpression(e) => {
                if matches!(e.object, Expression::Super(_)) {
                    let key = self.expr(&e.expression)?;
                    Ok(Place::SuperProperty(Key::Register(key)))
                } else if self.is_resumable() && expr_suspends(&e.expression) {
                    let sm = self.spill_mark();
                    let obj = self.expr(&e.object)?;
                    let obj_slot = self.spill(obj)?;
                    let key = self.expr(&e.expression)?;
                    let obj2 = self.alloc()?;
                    self.load_spill(obj2, obj_slot)?;
                    self.release_spill(sm);
                    Ok(Place::Property(obj2, Key::Register(key)))
                } else {
                    let obj = self.expr(&e.object)?;
                    let key = self.expr(&e.expression)?;
                    Ok(Place::Property(obj, Key::Register(key)))
                }
            }
            Expression::PrivateFieldExpression(e) => {
                let obj = self.expr(&e.object)?;
                let (class_id, priv_idx) = self.analysis.private_refs[&e.span.start];
                Ok(Place::PrivateField(obj, class_id, priv_idx))
            }
            _ => Err(CompileError::new("unsupported assignment reference")),
        }
    }

    fn tagged_template(&mut self, t: &TaggedTemplateExpression<'a>, dst: u8) -> Result<()> {
        let mark = self.mark();
        let (callee, receiver) = match &t.tag {
            Expression::StaticMemberExpression(m) => {
                let obj = self.expr(&m.object)?;
                let f = self.alloc()?;
                self.get_id(f, obj, m.property.name.as_str())?;
                (f, Some(obj))
            }
            Expression::ComputedMemberExpression(m) => {
                let obj = self.expr(&m.object)?;
                let key = self.expr(&m.expression)?;
                let f = self.alloc()?;
                self.emit(Opcode::GetByVal, &[f, obj, key]);
                (f, Some(obj))
            }
            tag => (self.expr(tag)?, None),
        };
        let n = t.quasi.quasis.len();
        let cooked = self.alloc()?;
        let raw = self.alloc()?;
        self.emit_u16(Opcode::NewArray, cooked, n as u16);
        self.emit_u16(Opcode::NewArray, raw, n as u16);
        let tmp = self.alloc()?;
        for q in &t.quasi.quasis {
            if let Some(c) = q.value.cooked {
                self.string(tmp, &c.display().to_string());
            } else {
                self.emit(Opcode::LoadUndef, &[tmp]);
            }
            self.emit(Opcode::ArrayPush, &[cooked, tmp]);
            self.string(tmp, q.value.raw.as_str());
            self.emit(Opcode::ArrayPush, &[raw, tmp]);
        }
        // Freeze `raw`, attach non-enumerable/non-writable/non-configurable `raw` onto `cooked`, freeze `cooked`.
        let ign = self.alloc()?;
        self.call_builtin(ign, 16, &[raw])?; // ObjectFreeze = 16
        let desc = self.alloc()?;
        self.emit(Opcode::NewObject, &[desc, 4]);
        self.put_id(desc, "value", raw)?;
        let f_false = self.alloc()?;
        self.emit(Opcode::LoadFalse, &[f_false]);
        self.put_id(desc, "writable", f_false)?;
        self.put_id(desc, "enumerable", f_false)?;
        self.put_id(desc, "configurable", f_false)?;
        let k_raw = self.alloc()?;
        self.string(k_raw, "raw");
        self.call_builtin(ign, crate::class::BUILTIN_OBJECT_DEFINE_PROP, &[cooked, k_raw, desc])?;
        self.call_builtin(ign, 16, &[cooked])?; // ObjectFreeze = 16
        let mut arg_regs = Vec::with_capacity(1 + t.quasi.expressions.len());
        arg_regs.push(cooked);
        for expr in &t.quasi.expressions {
            arg_regs.push(self.expr(expr)?);
        }
        self.call_registers(dst, callee, receiver, &arg_regs)?;
        self.release(mark);
        Ok(())
    }

    fn assignment(&mut self, expression: &AssignmentExpression<'a>, dst: u8) -> Result<()> {
        if self.is_resumable()
            && (expr_suspends(&expression.right) || target_suspends(&expression.left))
        {
            return self.resumable_assignment(expression, dst);
        }
        if expression.operator.as_str() == "=" {
            if expression.left.as_simple_assignment_target().is_some() {
                let place = self.place(&expression.left)?;
                // ES2024 PutValue in strict mode: check whether an unresolved global exists
                // BEFORE evaluating the RHS; if absent, throw ReferenceError after RHS!
                let strict_global_check = if let Place::Binding(None, ref name) = place {
                    let is_strict = self.analysis.is_module
                        || matches!(
                            self.analysis.functions.first(),
                            Some(crate::scope::Unit::Script(p))
                                if p.directives.iter().any(|d| d.directive == "use strict")
                        );
                    if is_strict && name != "arguments" && name != "module" {
                        let g = self.alloc()?;
                        let k = self.alloc()?;
                        let has = self.alloc()?;
                        self.emit(Opcode::LoadGlobal, &[g]);
                        self.string(k, name);
                        self.emit(Opcode::In, &[has, k, g]);
                        Some((has, name.clone()))
                    } else {
                        None
                    }
                } else {
                    None
                };
                self.expr_into(&expression.right, dst)?;
                if let Some((has, name)) = strict_global_check {
                    let ok = self.ir.label();
                    self.ir.branch(Opcode::JTrue, &[has], ok);
                    self.throw_error("ReferenceError", &format!("{name} is not defined"))?;
                    self.ir.bind(ok);
                }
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
        let callee = crate::ts::unwrap_parens_and_ts(callee);
        if !construct && !optional && matches!(callee, Expression::Super(_)) {
            return self.emit_super_call(arguments, dst);
        }
        if self.is_resumable() && (expr_suspends(callee) || args_suspend(arguments)) {
            return self.resumable_call(callee, arguments, dst, construct, optional);
        }
        if !construct && !optional {
            if let Expression::StaticMemberExpression(e) = callee
                && !e.optional
                && e.property.name.as_str() == "test"
                && arguments.len() == 1
                && let Some(arg_expr) = arguments[0].as_expression()
                && let Expression::RegExpLiteral(r) = crate::ts::unwrap_parens_and_ts(&e.object)
            {
                let flags_str = r.regex.flags.to_string();
                if !flags_str.contains('g') && !flags_str.contains('y') {
                    let mark = self.mark();
                    let pat = self.alloc()?;
                    self.string(pat, r.regex.pattern.text.as_str());
                    let flg = self.alloc()?;
                    self.string(flg, &flags_str);
                    let inp = self.expr(arg_expr)?;
                    self.call_builtin(
                        dst,
                        crate::class::BUILTIN_REGEXP_LIT_TEST,
                        &[pat, flg, inp],
                    )?;
                    self.release(mark);
                    return Ok(());
                }
            }
            if let Expression::StaticMemberExpression(e) = callee
                && matches!(e.object, Expression::Super(_))
            {
                let key = Key::Id(self.atom(e.property.name.as_str())?);
                return self.emit_super_method_call(&key, arguments, dst);
            }
            if let Expression::ComputedMemberExpression(e) = callee
                && matches!(e.object, Expression::Super(_))
            {
                let key = self.expr(&e.expression)?;
                return self.emit_super_method_call(&Key::Register(key), arguments, dst);
            }
        }
        if arguments.iter().any(|a| a.as_expression().is_none()) {
            return self.spread_call(callee, arguments, dst, construct);
        }
        if !construct && !optional && self.inline_call(callee, arguments, dst)? {
            return Ok(());
        }
        if !construct && !optional && !self.analysis.uses_arguments {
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
                Expression::StaticMemberExpression(_)
                | Expression::ComputedMemberExpression(_)
                | Expression::PrivateFieldExpression(_)
                | Expression::ChainExpression(_) => {}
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
                Expression::PrivateFieldExpression(e) => {
                    self.expr_into(&e.object, base + 1)?;
                    let (class_id, priv_idx) = self.analysis.private_refs[&e.span.start];
                    self.emit_private_get(base, base + 1, class_id, priv_idx)?;
                }
                Expression::ChainExpression(ch) => {
                    let (fn_reg, recv_reg) = self.chain_with_receiver(&ch.expression)?;
                    self.mov(base, fn_reg);
                    self.mov(base + 1, recv_reg);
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
        if self.analysis.uses_arguments {
            self.emit_tracked_call_window(dst, base, arguments.len(), construct)?;
        } else {
            self.emit(
                if construct {
                    Opcode::Construct
                } else {
                    Opcode::Call
                },
                &[dst, base, arguments.len() as u8],
            );
        }
        if optional {
            self.ir.jump(end);
            self.ir.bind(skip);
            self.emit(Opcode::LoadUndef, &[dst]);
            self.ir.bind(end);
        }
        Ok(())
    }
}

fn validate_regexp_literal(pattern: &str, flags: &str) -> Result<()> {
    let unicode = flags.contains('u') || flags.contains('v');
    let v_mode = flags.contains('v');
    let bytes = pattern.as_bytes();
    let mut i = 0usize;
    let mut in_class = false;
    // Inside `[...]`: 0 = none / just finished range, 1 = single atom, 2 = class escape (\d/\w/\s/\p)
    let mut class_prev: u8 = 0;
    let mut expecting_range_rhs = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' {
            i += 1;
            if i >= bytes.len() {
                break;
            }
            let esc = bytes[i];
            let mut is_class_escape = matches!(esc, b'd' | b'D' | b'w' | b'W' | b's' | b'S');
            if unicode && (esc == b'p' || esc == b'P') {
                if i + 1 >= bytes.len() || bytes[i + 1] != b'{' {
                    return Err(CompileError::new(
                        "Invalid Unicode property escape in RegExp literal",
                    ));
                }
                let start = i + 2;
                let Some(rel_end) = bytes[start..].iter().position(|&c| c == b'}') else {
                    return Err(CompileError::new(
                        "Unterminated Unicode property escape in RegExp literal",
                    ));
                };
                let expr = &pattern[start..start + rel_end];
                if !is_valid_unicode_property_expr(expr, v_mode) {
                    return Err(CompileError::new(format!(
                        "Invalid Unicode property escape `\\p{{{expr}}}`"
                    )));
                }
                i = start + rel_end + 1;
                is_class_escape = true;
            } else if unicode && esc == b'u' && bytes.get(i + 1) == Some(&b'{') {
                if let Some(rel_end) = bytes[i + 2..].iter().position(|&c| c == b'}') {
                    i = i + 2 + rel_end + 1;
                } else {
                    i += 1;
                }
            } else if esc == b'u' && i + 4 < bytes.len() {
                i += 5;
            } else if esc == b'x' && i + 2 < bytes.len() {
                i += 3;
            } else if esc == b'c' && i + 1 < bytes.len() {
                i += 2;
            } else {
                i += 1;
            }
            if in_class {
                if expecting_range_rhs {
                    if unicode && is_class_escape {
                        return Err(CompileError::new(
                            "Invalid character class range in RegExp literal",
                        ));
                    }
                    expecting_range_rhs = false;
                    class_prev = 0;
                } else {
                    class_prev = if is_class_escape { 2 } else { 1 };
                }
            }
            continue;
        }
        if b == b'[' && !in_class {
            in_class = true;
            class_prev = 0;
            expecting_range_rhs = false;
            i += 1;
            if bytes.get(i) == Some(&b'^') {
                i += 1;
            }
            continue;
        }
        if b == b']' && in_class {
            in_class = false;
            class_prev = 0;
            expecting_range_rhs = false;
            i += 1;
            continue;
        }
        if in_class {
            if b == b'-'
                && !expecting_range_rhs
                && class_prev != 0
                && bytes.get(i + 1) != Some(&b']')
            {
                if unicode && class_prev == 2 {
                    return Err(CompileError::new(
                        "Invalid character class range in RegExp literal",
                    ));
                }
                expecting_range_rhs = true;
                i += 1;
                continue;
            }
            if expecting_range_rhs {
                expecting_range_rhs = false;
                class_prev = 0;
            } else {
                class_prev = 1;
            }
            // Advance one UTF-8 char
            let ch_len = pattern[i..].chars().next().map_or(1, char::len_utf8);
            i += ch_len;
            continue;
        }
        if !in_class && b == b'(' && i + 2 < bytes.len() && bytes[i + 1] == b'?' && bytes[i + 2] == b'<' {
            let next = bytes.get(i + 3).copied();
            if next == Some(b'>') {
                return Err(CompileError::new(
                    "Invalid empty capture group name in RegExp literal",
                ));
            }
        }
        i += 1;
    }
    Ok(())
}

fn is_valid_unicode_property_expr(expr: &str, v_mode: bool) -> bool {
    if expr.is_empty() {
        return false;
    }
    if let Some((name, value)) = expr.split_once('=') {
        if value.is_empty() {
            return false;
        }
        return matches!(
            name,
            "General_Category" | "gc" | "Script" | "sc" | "Script_Extensions" | "scx"
        );
    }
    if expr.starts_with("In") {
        return false;
    }
    if matches!(
        expr,
        "General_Category" | "gc" | "Script" | "sc" | "Script_Extensions" | "scx"
    ) {
        return false;
    }
    match expr {
        "ASCII"
            | "ASCII_Hex_Digit"
            | "AHex"
            | "Alphabetic"
            | "Alpha"
            | "Any"
            | "Assigned"
            | "Bidi_Control"
            | "Bidi_C"
            | "Bidi_Mirrored"
            | "Bidi_M"
            | "Case_Ignorable"
            | "CI"
            | "Cased"
            | "Changes_When_Casefolded"
            | "CWCF"
            | "Changes_When_Casemapped"
            | "CWCM"
            | "Changes_When_Lowercased"
            | "CWL"
            | "Changes_When_NFKC_Casefolded"
            | "CWKCF"
            | "Changes_When_Titlecased"
            | "CWT"
            | "Changes_When_Uppercased"
            | "CWU"
            | "Dash"
            | "Default_Ignorable_Code_Point"
            | "DI"
            | "Deprecated"
            | "Dep"
            | "Diacritic"
            | "Dia"
            | "Emoji"
            | "Emoji_Component"
            | "EComp"
            | "Emoji_Modifier"
            | "EMod"
            | "Emoji_Modifier_Base"
            | "EBase"
            | "Emoji_Presentation"
            | "EPres"
            | "Extended_Pictographic"
            | "ExtPict"
            | "Extender"
            | "Ext"
            | "Grapheme_Base"
            | "Gr_Base"
            | "Grapheme_Extend"
            | "Gr_Ext"
            | "Hex_Digit"
            | "Hex"
            | "IDS_Binary_Operator"
            | "IDSB"
            | "IDS_Trinary_Operator"
            | "IDST"
            | "ID_Continue"
            | "IDC"
            | "ID_Start"
            | "IDS"
            | "Ideographic"
            | "Ideo"
            | "Join_Control"
            | "Join_C"
            | "Logical_Order_Exception"
            | "LOE"
            | "Lowercase"
            | "Lower"
            | "Math"
            | "Noncharacter_Code_Point"
            | "NChar"
            | "Pattern_Syntax"
            | "Pat_Syn"
            | "Pattern_White_Space"
            | "Pat_WS"
            | "Quotation_Mark"
            | "QMark"
            | "Radical"
            | "Regional_Indicator"
            | "RI"
            | "Sentence_Terminal"
            | "STerm"
            | "Soft_Dotted"
            | "SD"
            | "Terminal_Punctuation"
            | "Term"
            | "Unified_Ideograph"
            | "UIdeo"
            | "Uppercase"
            | "Upper"
            | "Variation_Selector"
            | "VS"
            | "White_Space"
            | "WSpace"
            | "space"
            | "XID_Continue"
            | "XIDC"
            | "XID_Start"
            | "XIDS"
            | "L" | "LC" | "Lu" | "Ll" | "Lt" | "Lm" | "Lo"
            | "M" | "Mn" | "Mc" | "Me"
            | "N" | "Nd" | "Nl" | "No"
            | "P" | "Pc" | "Pd" | "Ps" | "Pe" | "Pi" | "Pf" | "Po"
            | "S" | "Sm" | "Sc" | "Sk" | "So"
            | "Z" | "Zs" | "Zl" | "Zp"
            | "C" | "Cc" | "Cf" | "Cs" | "Co" | "Cn"
            | "Letter" | "Cased_Letter" | "Uppercase_Letter" | "Lowercase_Letter"
            | "Titlecase_Letter" | "Modifier_Letter" | "Other_Letter"
            | "Mark" | "Nonspacing_Mark" | "Spacing_Mark" | "Enclosing_Mark"
            | "Number" | "Decimal_Number" | "Letter_Number" | "Other_Number"
            | "Punctuation" | "Connector_Punctuation" | "Dash_Punctuation"
            | "Open_Punctuation" | "Close_Punctuation" | "Initial_Punctuation"
            | "Final_Punctuation" | "Other_Punctuation"
            | "Symbol" | "Math_Symbol" | "Currency_Symbol" | "Modifier_Symbol" | "Other_Symbol"
            | "Separator" | "Space_Separator" | "Line_Separator" | "Paragraph_Separator"
            | "Other" | "Control" | "Format" | "Surrogate" | "Private_Use" | "Unassigned" => true,
            | "Basic_Emoji"
            | "Emoji_Keycap_Sequence"
            | "RGI_Emoji_Modifier_Sequence"
            | "RGI_Emoji_Flag_Sequence"
            | "RGI_Emoji_Tag_Sequence"
            | "RGI_Emoji_ZWJ_Sequence"
            | "RGI_Emoji" => v_mode,
            _ => false,
    }
}
