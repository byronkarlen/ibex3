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
        if self.boundary.is_some() {
            return Ok(false);
        }
        let Expression::Identifier(id) = callee else {
            return Ok(false);
        };
        let Some(sym) = self.analysis.symbol(id) else {
            return Ok(false);
        };
        let Some(&function) = self.analysis.facts.inline.get(&sym) else {
            return Ok(false);
        };
        if let Some(Some(req_owner)) = self.analysis.facts.inline_owner.get(&sym)
            && *req_owner != self.id
        {
            return Ok(false);
        }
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
        let mut saved_plain = Vec::new();
        for (index, param) in params.items.iter().enumerate() {
            let BindingPattern::BindingIdentifier(id) = &param.pattern else {
                unreachable!()
            };
            let symbol = id.symbol_id.get().unwrap();
            let value = if let Some(&reg) = values.get(index) {
                let arg_expr = arguments[index].to_expression();
                if self.analysis.writes[&symbol].is_empty()
                    && opt::is_number(arg_expr, self.analysis, &saved_numbers)
                {
                    self.numbers.insert(symbol);
                }
                let single_expr_inline =
                    self.analysis.facts.returns[function as usize].is_some();
                if single_expr_inline
                    && self.analysis.writes[&symbol].is_empty()
                    && let Some(shape) = self.expr_plain_shape(arg_expr)
                {
                    saved_plain.push((symbol, self.plain_object_bindings.insert(symbol, shape)));
                } else if let Some(prev) = self.plain_object_bindings.remove(&symbol) {
                    saved_plain.push((symbol, Some(prev)));
                }
                reg
            } else {
                if let Some(prev) = self.plain_object_bindings.remove(&symbol) {
                    saved_plain.push((symbol, Some(prev)));
                }
                let reg = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[reg]);
                reg
            };
            saved_bindings.push((symbol, self.bindings.insert(symbol, value)));
        }
        self.inlining_depth += 1;
        let inline_res: Result<()> = (|| {
            if let Some(ret_expr) = self.analysis.facts.returns[function as usize] {
                self.expr_into(ret_expr, dst)?;
            } else if let Some(stmts) = self.analysis.facts.inline_stmts[function as usize] {
                let mut returned = false;
                for stmt in stmts {
                    match stmt {
                        Statement::VariableDeclaration(vd) => {
                            for d in &vd.declarations {
                                let BindingPattern::BindingIdentifier(id) = &d.id else {
                                    unreachable!()
                                };
                                let sym = id.symbol_id.get().unwrap();
                                let reg = self.alloc()?;
                                if let Some(init) = d.init.as_ref() {
                                    self.expr_into(init, reg)?;
                                    if self.analysis.writes[&sym].is_empty()
                                        && opt::is_number(init, self.analysis, &self.numbers)
                                    {
                                        self.numbers.insert(sym);
                                    } else {
                                        self.numbers.remove(&sym);
                                    }
                                } else {
                                    self.emit(Opcode::LoadUndef, &[reg]);
                                    self.numbers.remove(&sym);
                                }
                                saved_bindings.push((sym, self.bindings.insert(sym, reg)));
                            }
                        }
                        Statement::ExpressionStatement(es) => {
                            self.discard_expression(&es.expression)?;
                        }
                        Statement::ReturnStatement(r) => {
                            if let Some(arg) = r.argument.as_ref() {
                                self.expr_into(arg, dst)?;
                            } else {
                                self.emit(Opcode::LoadUndef, &[dst]);
                            }
                            returned = true;
                        }
                        _ => unreachable!(),
                    }
                }
                if !returned {
                    self.emit(Opcode::LoadUndef, &[dst]);
                }
            }
            Ok(())
        })();
        self.inlining_depth -= 1;
        inline_res?;
        for (symbol, previous) in saved_plain.into_iter().rev() {
            if let Some(shape) = previous {
                self.plain_object_bindings.insert(symbol, shape);
            } else {
                self.plain_object_bindings.remove(&symbol);
            }
        }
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
                    && !self.analysis.class_inner_refs.contains_key(&id.span.start)
                    && !self
                        .analysis
                        .scoping
                        .symbol_flags(symbol)
                        .is_const_variable()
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
                    && !self.analysis.class_inner_refs.contains_key(&id.span.start)
                    && !self
                        .analysis
                        .scoping
                        .symbol_flags(symbol)
                        .is_const_variable()
                    && let Some(&local) = self.locals.get(&symbol) =>
            {
                let delta: i8 = if e.operator.as_str() == "++" { 1 } else { -1 };
                self.emit(Opcode::AddI8N, &[local, local, delta as u8]);
            }
            Expression::UpdateExpression(e) => {
                let tmp = self.alloc()?;
                self.update_inner(e, tmp, true)?;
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
        if let Some(number) = opt::numeric_constant(expression, self.boundary.is_some()) {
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
            Expression::StringLiteral(s) => self.string_wtf8(dst, s.value.as_bytes()),
            Expression::BigIntLiteral(n) => {
                let mark = self.mark();
                let input = self.alloc()?;
                self.string(input, n.value.as_str());
                self.call_builtin(dst, 180, &[input])?;
                self.release(mark);
            }
            Expression::RegExpLiteral(r) => {
                let pat_str = r.regex.pattern.text.as_str();
                let flg_str = r.regex.flags.to_string();
                crate::regexp_validate::validate_regexp_literal(pat_str, &flg_str)?;
                let mark = self.mark();
                let pat = self.alloc()?;
                self.string(pat, pat_str);
                let flg = self.alloc()?;
                self.string(flg, &flg_str);
                self.call_builtin(dst, crate::class::BUILTIN_REGEXP_CTOR, &[pat, flg])?;
                self.release(mark);
            }
            Expression::Identifier(id) => {
                if let Some(&cid) = self.analysis.class_inner_refs.get(&id.span.start) {
                    self.load_const_class_name(dst, cid, id.name.as_str())?
                } else {
                    self.load_binding(dst, self.analysis.symbol(id), id.name.as_str())?
                }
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
                    "??" => self.branch_not_nullish(dst, end)?,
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
                    let (target, recv, key) = self.eval_super_ref(
                        None,
                        Some(e.property.name.as_str()),
                        "super property outside class method",
                    )?;
                    self.emit_super_get_ref(dst, target, recv, &key)?;
                } else {
                    let pure_prim = self
                        .expr_plain_shape(&e.object)
                        .and_then(|s| s.props.get(e.property.name.as_str()).copied());
                    let obj = self.expr(&e.object)?;
                    self.get_id(dst, obj, e.property.name.as_str())?;
                    if let Some(is_prim) = pure_prim
                        && let Some(crate::ir::Instruction::Bytes(b)) = self.ir.instructions.last()
                        && b.first() == Some(&(Opcode::GetById as u8))
                    {
                        let idx = self.ir.instructions.len() - 1;
                        self.ir.pure_prop_reads.insert(idx, is_prim);
                    }
                }
            }
            Expression::ComputedMemberExpression(e) => {
                if matches!(e.object, Expression::Super(_)) {
                    let (target, recv, key) = self.eval_super_ref(
                        Some(&e.expression),
                        None,
                        "super property outside class method",
                    )?;
                    self.emit_super_get_ref(dst, target, recv, &key)?;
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
                } else if self.try_inline_leaf_call(e, dst)? {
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
                    if let Some(c) = t.quasis[0].value.cooked {
                        self.string_wtf8(dst, c.as_bytes());
                    } else {
                        self.string(dst, t.quasis[0].value.raw.as_str());
                    }
                    for (index, expression) in t.expressions.iter().enumerate() {
                        let value = self.expr(expression)?;
                        self.call_builtin(value, 549, &[value])?;
                        self.emit(Opcode::Add, &[dst, dst, value]);
                        self.release(mark);
                        let q = &t.quasis[index + 1].value;
                        let bytes = q.cooked.map(|s| s.as_bytes()).unwrap_or(q.raw.as_bytes());
                        if !bytes.is_empty() {
                            let text_reg = self.alloc()?;
                            self.string_wtf8(text_reg, bytes);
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
                if let Some(&target_fn) = self.analysis.fn_new_target.get(&self.id) {
                    self.load_synth(dst, crate::scope::SynthId::ArrowNewTarget(target_fn))?;
                } else {
                    self.call_builtin(dst, 462, &[])?;
                }
            }
            Expression::ImportExpression(ie) => {
                self.emit_import_expr(ie, dst)?;
            }
            Expression::TSAsExpression(e) => self.lower_ts_as(e, dst)?,
            Expression::TSSatisfiesExpression(e) => self.expr_into(&e.expression, dst)?,
            Expression::TSTypeAssertion(e) => self.lower_ts_type_assertion(e, dst)?,
            Expression::TSNonNullExpression(e) => self.lower_ts_non_null(e, dst)?,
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
            && let Some(n) = opt::numeric_constant(left, self.boundary.is_some())
            && n.fract() == 0.0
            && (-128.0..=65535.0).contains(&n)
        {
            let b = if self.is_temp(dst) {
                self.expr_into(right, dst)?;
                dst
            } else {
                self.expr(right)?
            };
            if (-128.0..=127.0).contains(&n) {
                self.emit(Opcode::BitAndI8N, &[dst, b, (n as i8) as u8]);
            } else {
                let [lo, hi] = (n as u16).to_le_bytes();
                self.emit(Opcode::BitAndU16N, &[dst, b, lo, hi]);
            }
            return Ok(());
        }
        let a = if self.is_temp(dst) {
            self.expr_into(left, dst)?;
            dst
        } else {
            self.expr(left)?
        };
        if let Some(n) = opt::numeric_constant(right, self.boundary.is_some())
            && n.fract() == 0.0
        {
            if op == "&" && (-128.0..=127.0).contains(&n) {
                self.emit(Opcode::BitAndI8N, &[dst, a, (n as i8) as u8]);
                return Ok(());
            }
            if op == "&" && (128.0..=65535.0).contains(&n) {
                let [lo, hi] = (n as u16).to_le_bytes();
                self.emit(Opcode::BitAndU16N, &[dst, a, lo, hi]);
                return Ok(());
            }
            if matches!(op, "<<" | ">>" | ">>>") && (-2147483648.0..=4294967295.0).contains(&n) {
                let sh = ((n as i64) as u32 & 31) as u8;
                let opc = match op {
                    "<<" => Opcode::ShlI8,
                    ">>" => Opcode::ShrI8,
                    _ => Opcode::UShrI8,
                };
                self.emit(opc, &[dst, a, sh]);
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

    pub(crate) fn check_strict_delete(&mut self, dst: u8) -> Result<()> {
        if self.is_strict_mode() {
            let ok = self.ir.label();
            self.ir.branch(Opcode::JTrue, &[dst], ok);
            self.throw_internal_type_error("Cannot delete property")?;
            self.ir.bind(ok);
        }
        Ok(())
    }

    fn unary(&mut self, expression: &UnaryExpression<'a>, dst: u8) -> Result<()> {
        if expression.operator.as_str() == "delete" {
            match crate::ts::unwrap_parens_and_ts(&expression.argument) {
                Expression::StaticMemberExpression(e) => {
                    if matches!(
                        crate::ts::unwrap_parens_and_ts(&e.object),
                        Expression::Super(_)
                    ) {
                        let tmp = self.alloc()?;
                        self.load_this(tmp)?;
                        self.throw_error("ReferenceError", "Unsupported reference to 'super'")?;
                    } else {
                        let obj = self.expr(&e.object)?;
                        let [a, b] = self.atom(e.property.name.as_str())?.to_le_bytes();
                        self.emit(Opcode::DeleteById, &[dst, obj, a, b]);
                        self.check_strict_delete(dst)?;
                    }
                }
                Expression::ComputedMemberExpression(e) => {
                    if matches!(
                        crate::ts::unwrap_parens_and_ts(&e.object),
                        Expression::Super(_)
                    ) {
                        let tmp = self.alloc()?;
                        self.load_this(tmp)?;
                        let _ = self.expr(&e.expression)?;
                        self.throw_error("ReferenceError", "Unsupported reference to 'super'")?;
                    } else if self.is_resumable() && expr_suspends(&e.expression) {
                        let sm = self.spill_mark();
                        let obj = self.expr(&e.object)?;
                        let obj_slot = self.spill(obj)?;
                        let key = self.expr(&e.expression)?;
                        let obj2 = self.alloc()?;
                        self.load_spill(obj2, obj_slot)?;
                        self.emit(Opcode::DeleteByVal, &[dst, obj2, key]);
                        self.release_spill(sm);
                        self.check_strict_delete(dst)?;
                    } else {
                        let obj = self.expr(&e.object)?;
                        let key = self.expr(&e.expression)?;
                        self.emit(Opcode::DeleteByVal, &[dst, obj, key]);
                        self.check_strict_delete(dst)?;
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
                && !self
                    .analysis
                    .injected_globals
                    .contains_key(id.name.as_str())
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
        self.ir.branch(Opcode::JNullish, &[value], target);
        Ok(())
    }

    pub fn branch_not_nullish(&mut self, value: u8, target: crate::ir::Label) -> Result<()> {
        self.ir.branch(Opcode::JNotNullish, &[value], target);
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
            SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => {
                if let Some(&cid) = self.analysis.class_inner_refs.get(&id.span.start) {
                    Ok(Place::ConstClassName(cid, id.name.to_string()))
                } else {
                    Ok(Place::Binding(
                        self.analysis.symbol(id),
                        id.name.to_string(),
                    ))
                }
            }
            SimpleAssignmentTarget::StaticMemberExpression(e) => {
                if matches!(e.object, Expression::Super(_)) {
                    let (target, recv, key) = self.eval_super_ref(
                        None,
                        Some(e.property.name.as_str()),
                        "super property outside class method",
                    )?;
                    Ok(Place::SuperProperty(target, recv, key))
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
                    let (target, recv, key) = self.eval_super_ref(
                        Some(&e.expression),
                        None,
                        "super property outside class method",
                    )?;
                    Ok(Place::SuperProperty(target, recv, key))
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
            Expression::Identifier(id) => {
                if let Some(&cid) = self.analysis.class_inner_refs.get(&id.span.start) {
                    Ok(Place::ConstClassName(cid, id.name.to_string()))
                } else {
                    Ok(Place::Binding(
                        self.analysis.symbol(id),
                        id.name.to_string(),
                    ))
                }
            }
            Expression::StaticMemberExpression(e) => {
                if matches!(e.object, Expression::Super(_)) {
                    let (target, recv, key) = self.eval_super_ref(
                        None,
                        Some(e.property.name.as_str()),
                        "super property outside class method",
                    )?;
                    Ok(Place::SuperProperty(target, recv, key))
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
                    let (target, recv, key) = self.eval_super_ref(
                        Some(&e.expression),
                        None,
                        "super property outside class method",
                    )?;
                    Ok(Place::SuperProperty(target, recv, key))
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

    pub(crate) fn eval_template_object(
        &mut self,
        quasi: &TemplateLiteral<'a>,
        cooked: u8,
    ) -> Result<()> {
        let mark = self.mark();
        let n = quasi.quasis.len();
        let site_reg = self.alloc()?;
        self.string(
            site_reg,
            &format!(
                "m{}:t{}:{}",
                self.analysis.module_id, quasi.span.start, quasi.span.end
            ),
        );
        self.call_builtin(cooked, 565, &[site_reg])?;
        let cached = self.ir.label();
        let undef = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[undef]);
        self.ir.branch(Opcode::JStrictNeq, &[cooked, undef], cached);
        let raw = self.alloc()?;
        self.emit_u16(Opcode::NewArray, cooked, n as u16);
        self.emit_u16(Opcode::NewArray, raw, n as u16);
        let tmp = self.alloc()?;
        for q in &quasi.quasis {
            if let Some(c) = q.value.cooked {
                self.string_wtf8(tmp, c.as_bytes());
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
        let k_raw = self.alloc()?;
        self.string(k_raw, "raw");
        self.define_class_prop_cfg(cooked, k_raw, "value", raw, false, false, Some(false))?;
        self.call_builtin(ign, 16, &[cooked])?; // ObjectFreeze = 16
        self.call_builtin(cooked, 565, &[site_reg, cooked])?;
        self.ir.bind(cached);
        self.release(mark);
        Ok(())
    }

    fn tagged_template(&mut self, t: &TaggedTemplateExpression<'a>, dst: u8) -> Result<()> {
        if self.is_resumable()
            && (expr_suspends(&t.tag) || t.quasi.expressions.iter().any(expr_suspends))
        {
            return self.resumable_tagged_template(t, dst);
        }
        let mark = self.mark();
        let (callee, receiver) = match crate::ts::unwrap_parens_and_ts(&t.tag) {
            Expression::StaticMemberExpression(m) => {
                if matches!(m.object, Expression::Super(_)) {
                    let (target, recv, key) = self.eval_super_ref(
                        None,
                        Some(m.property.name.as_str()),
                        "super method call outside class method",
                    )?;
                    let f = self.alloc()?;
                    self.emit_super_get_ref(f, target, recv, &key)?;
                    self.emit_outer_ts_wrappers_parens(&t.tag, f)?;
                    (f, Some(recv))
                } else {
                    let obj = self.expr(&m.object)?;
                    let f = self.alloc()?;
                    self.get_id(f, obj, m.property.name.as_str())?;
                    self.emit_outer_ts_wrappers_parens(&t.tag, f)?;
                    (f, Some(obj))
                }
            }
            Expression::ComputedMemberExpression(m) => {
                if matches!(m.object, Expression::Super(_)) {
                    let (target, recv, key) = self.eval_super_ref(
                        Some(&m.expression),
                        None,
                        "super method call outside class method",
                    )?;
                    let f = self.alloc()?;
                    self.emit_super_get_ref(f, target, recv, &key)?;
                    self.emit_outer_ts_wrappers_parens(&t.tag, f)?;
                    (f, Some(recv))
                } else {
                    let obj = self.expr(&m.object)?;
                    let key = self.expr(&m.expression)?;
                    let f = self.alloc()?;
                    self.emit(Opcode::GetByVal, &[f, obj, key]);
                    self.emit_outer_ts_wrappers_parens(&t.tag, f)?;
                    (f, Some(obj))
                }
            }
            Expression::PrivateFieldExpression(m) => {
                let obj = self.expr(&m.object)?;
                let f = self.alloc()?;
                let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                self.emit_private_get(f, obj, class_id, priv_idx)?;
                self.emit_outer_ts_wrappers_parens(&t.tag, f)?;
                (f, Some(obj))
            }
            Expression::ChainExpression(ch) => {
                let (f, recv) = self.chain_with_receiver(&ch.expression)?;
                self.emit_outer_ts_wrappers_parens(&t.tag, f)?;
                (f, Some(recv))
            }
            _ => (self.expr(&t.tag)?, None),
        };
        let cooked = self.alloc()?;
        self.eval_template_object(&t.quasi, cooked)?;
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
                    if self.is_strict_mode() && name != "arguments" && name != "module" {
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
        let prim_key = expression
            .left
            .as_simple_assignment_target()
            .is_some_and(|t| self.computed_key_is_primitive(t));
        match place {
            Place::Property(obj, Key::Register(key_reg)) if !prim_key => {
                self.emit(Opcode::RequireObject, &[obj]);
                self.call_builtin(key_reg, 549, &[key_reg])?;
            }
            Place::SuperProperty(target, _, Key::Register(key_reg)) if !prim_key => {
                self.emit(Opcode::RequireObject, &[target]);
                self.call_builtin(key_reg, 549, &[key_reg])?;
            }
            _ => {}
        }
        let old = self.alloc()?;
        self.load_place(old, &place)?;
        if let Some(simple) = expression.left.as_simple_assignment_target() {
            self.emit_simple_target_ts_wrappers(simple, old)?;
        }
        if let Some(operator) = expression.operator.to_logical_operator() {
            let end = self.ir.label();
            self.mov(dst, old);
            match operator.as_str() {
                "&&" => self.ir.branch(Opcode::JFalse, &[old], end),
                "||" => self.ir.branch(Opcode::JTrue, &[old], end),
                "??" => self.branch_not_nullish(old, end)?,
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

    fn computed_key_is_primitive(&self, target: &SimpleAssignmentTarget<'a>) -> bool {
        if let SimpleAssignmentTarget::ComputedMemberExpression(m) = target {
            return opt::is_number(&m.expression, self.analysis, &self.numbers)
                || matches!(
                    crate::ts::unwrap_parens_and_ts(&m.expression),
                    Expression::StringLiteral(_)
                );
        }
        false
    }

    pub fn update(&mut self, expression: &UpdateExpression<'a>, dst: u8) -> Result<()> {
        self.update_inner(expression, dst, false)
    }

    fn update_inner(
        &mut self,
        expression: &UpdateExpression<'a>,
        dst: u8,
        discard: bool,
    ) -> Result<()> {
        let place = self.simple_place(&expression.argument)?;
        let prim_key = self.computed_key_is_primitive(&expression.argument);
        match place {
            Place::Property(obj, Key::Register(key_reg)) if !prim_key => {
                self.emit(Opcode::RequireObject, &[obj]);
                self.call_builtin(key_reg, 549, &[key_reg])?;
            }
            Place::SuperProperty(target, _, Key::Register(key_reg)) if !prim_key => {
                self.emit(Opcode::RequireObject, &[target]);
                self.call_builtin(key_reg, 549, &[key_reg])?;
            }
            _ => {}
        }
        let old = self.alloc()?;
        self.load_place(old, &place)?;
        self.emit_simple_target_ts_wrappers(&expression.argument, old)?;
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
            if !expression.prefix && !discard {
                // ES2024 UpdateExpression: ToNumeric(old) preserving -0 and BigInt with one valueOf.
                self.emit(Opcode::Neg, &[old, old]);
                self.emit(Opcode::Neg, &[old, old]);
            }
            let d_reg = self.alloc()?;
            self.number(d_reg, delta as f64)?;
            self.call_builtin(value, 550, &[old, d_reg])?;
        }
        self.store_place(&place, value)?;
        if !discard {
            self.mov(dst, if expression.prefix { value } else { old });
        }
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
        let orig_callee = callee;
        let callee = crate::ts::unwrap_parens_and_ts(callee);
        if !construct && !optional && matches!(callee, Expression::Super(_)) {
            return self.emit_super_call(arguments, dst);
        }
        if self.is_resumable() && (expr_suspends(callee) || args_suspend(arguments)) {
            return self.resumable_call(orig_callee, arguments, dst, construct, optional);
        }
        let callee_wrapped =
            self.boundary.is_some() && crate::boundary_check::has_checked_ts_wrapper(orig_callee);
        if !construct && !optional {
            if !callee_wrapped
                && let Expression::StaticMemberExpression(e) = callee
                && !e.optional
                && e.property.name.as_str() == "test"
                && arguments.len() == 1
                && !(self.boundary.is_some()
                    && crate::boundary_check::has_checked_ts_wrapper(&e.object))
                && let Some(arg_expr) = arguments[0].as_expression()
                && self.is_pure_call_prop_arg(arg_expr)
                && let Expression::RegExpLiteral(r) = crate::ts::unwrap_parens_and_ts(&e.object)
            {
                let pat_str = r.regex.pattern.text.as_str();
                let flags_str = r.regex.flags.to_string();
                crate::regexp_validate::validate_regexp_literal(pat_str, &flags_str)?;
                if !flags_str.contains('g') && !flags_str.contains('y') {
                    let mark = self.mark();
                    let pat = self.alloc()?;
                    self.string(pat, pat_str);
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
                let (target, recv, key) = self.eval_super_ref(
                    None,
                    Some(e.property.name.as_str()),
                    "super method call outside class method",
                )?;
                return self.emit_super_method_call_ref(
                    target,
                    recv,
                    &key,
                    orig_callee,
                    arguments,
                    dst,
                );
            }
            if let Expression::ComputedMemberExpression(e) = callee
                && matches!(e.object, Expression::Super(_))
            {
                let (target, recv, key) = self.eval_super_ref(
                    Some(&e.expression),
                    None,
                    "super method call outside class method",
                )?;
                return self.emit_super_method_call_ref(
                    target,
                    recv,
                    &key,
                    orig_callee,
                    arguments,
                    dst,
                );
            }
        }
        if arguments.iter().any(|a| a.as_expression().is_none()) {
            return self.spread_call(orig_callee, arguments, dst, construct);
        }
        if !construct && !optional && self.inline_call(callee, arguments, dst)? {
            return Ok(());
        }
        if !construct && !optional {
            if !callee_wrapped
                && let Expression::StaticMemberExpression(e) = callee
                && self.try_inline_array_hof(e, arguments, dst)?
            {
                return Ok(());
            }
            match callee {
                Expression::StaticMemberExpression(e)
                    if !callee_wrapped
                        && arguments.len() <= 2
                        && e.property.name != "length"
                        && (arguments.is_empty()
                            || (!is_dataview_method_name(e.property.name.as_str())
                                && arguments
                                    .iter()
                                    .all(|a| self.is_pure_call_prop_arg(a.to_expression())))) =>
                {
                    let mark = self.mark();
                    let obj = self.expr(&e.object)?;
                    if let Some(ic) = self.try_ic()
                        && let Ok(atom) = self.named_key(e.property.name.as_str())
                    {
                        let [a, b] = atom.to_le_bytes();
                        match arguments.len() {
                            0 => self.emit(Opcode::CallProp0, &[dst, obj, a, b, ic]),
                            1 => {
                                let a0 = self.expr(arguments[0].to_expression())?;
                                self.emit(Opcode::CallProp1, &[dst, obj, a0, a, b, ic]);
                            }
                            2 => {
                                let a0 = self.expr(arguments[0].to_expression())?;
                                let a1 = self.expr(arguments[1].to_expression())?;
                                self.emit(Opcode::CallProp2, &[dst, obj, a0, a1, a, b, ic]);
                            }
                            _ => unreachable!(),
                        }
                    } else {
                        let callee_reg = self.alloc()?;
                        self.get_id(callee_reg, obj, e.property.name.as_str())?;
                        let mut arg_regs = [0u8; 2];
                        for (idx, arg) in arguments.iter().enumerate() {
                            arg_regs[idx] = self.expr(arg.to_expression())?;
                        }
                        self.call_registers(
                            dst,
                            callee_reg,
                            Some(obj),
                            &arg_regs[..arguments.len()],
                        )?;
                    }
                    self.release(mark);
                    return Ok(());
                }
                Expression::StaticMemberExpression(e)
                    if !callee_wrapped && !e.optional && arguments.len() <= 2 =>
                {
                    let mark = self.mark();
                    let mut obj = self.expr(&e.object)?;
                    if !self.is_temp(obj) && opt::args_write_local(arguments) {
                        let tmp = self.alloc()?;
                        self.mov(tmp, obj);
                        obj = tmp;
                    }
                    let callee_reg = self.alloc()?;
                    self.get_id(callee_reg, obj, e.property.name.as_str())?;
                    self.emit_call_this_short(dst, callee_reg, obj, arguments)?;
                    self.release(mark);
                    return Ok(());
                }
                Expression::ComputedMemberExpression(e)
                    if !callee_wrapped && !e.optional && arguments.len() <= 2 =>
                {
                    let mark = self.mark();
                    let mut obj = self.expr(&e.object)?;
                    if !self.is_temp(obj)
                        && (opt::expr_writes_local(&e.expression) || opt::args_write_local(arguments))
                    {
                        let tmp = self.alloc()?;
                        self.mov(tmp, obj);
                        obj = tmp;
                    }
                    let key = self.expr(&e.expression)?;
                    let callee_reg = self.alloc()?;
                    self.emit(Opcode::GetByVal, &[callee_reg, obj, key]);
                    self.emit_call_this_short(dst, callee_reg, obj, arguments)?;
                    self.release(mark);
                    return Ok(());
                }
                Expression::PrivateFieldExpression(e)
                    if !callee_wrapped && arguments.len() <= 2 =>
                {
                    let mark = self.mark();
                    let mut obj = self.expr(&e.object)?;
                    if !self.is_temp(obj) && opt::args_write_local(arguments) {
                        let tmp = self.alloc()?;
                        self.mov(tmp, obj);
                        obj = tmp;
                    }
                    let callee_reg = self.alloc()?;
                    let (class_id, priv_idx) = self.analysis.private_refs[&e.span.start];
                    self.emit_private_get(callee_reg, obj, class_id, priv_idx)?;
                    self.emit_call_this_short(dst, callee_reg, obj, arguments)?;
                    self.release(mark);
                    return Ok(());
                }
                Expression::StaticMemberExpression(_)
                | Expression::ComputedMemberExpression(_)
                | Expression::PrivateFieldExpression(_)
                | Expression::ChainExpression(_) => {}
                _ if arguments.len() <= 3 => {
                    let mark = self.mark();
                    let callee_reg = self.expr(orig_callee)?;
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
                    self.emit_outer_ts_wrappers_parens(orig_callee, base)?;
                }
                Expression::ComputedMemberExpression(e) => {
                    self.expr_into(&e.object, base + 1)?;
                    let mark = self.mark();
                    let key = self.expr(&e.expression)?;
                    self.emit(Opcode::GetByVal, &[base, base + 1, key]);
                    self.release(mark);
                    self.emit_outer_ts_wrappers_parens(orig_callee, base)?;
                }
                Expression::PrivateFieldExpression(e) => {
                    self.expr_into(&e.object, base + 1)?;
                    let (class_id, priv_idx) = self.analysis.private_refs[&e.span.start];
                    self.emit_private_get(base, base + 1, class_id, priv_idx)?;
                    self.emit_outer_ts_wrappers_parens(orig_callee, base)?;
                }
                Expression::ChainExpression(ch) => {
                    let (fn_reg, recv_reg) = self.chain_with_receiver(&ch.expression)?;
                    self.mov(base, fn_reg);
                    self.mov(base + 1, recv_reg);
                    self.emit_outer_ts_wrappers_parens(orig_callee, base)?;
                }
                _ => {
                    self.expr_into(orig_callee, base)?;
                    self.emit(Opcode::LoadUndef, &[base + 1]);
                }
            }
        } else {
            self.expr_into(orig_callee, base)?;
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

    /// True if evaluating `expr` cannot throw, has no side effects, and cannot observe mutations
    /// from an accessor getter on `obj.prop`. Allows fusing `GetById` + `Call` into `CallProp1`/`CallProp2`
    /// without violating ES2024 evaluation order.
    ///
    /// @ref LLP 0007.021#21-op_call_prop1-0x63--op_call_prop2-0x64--c-non-zero-typedarrayfill-ibex-bc-ibex-compile-ibex-vm-ibex-aot-formal — pure arg guard for CallProp1/CallProp2
    /// @ref LLP 0007.025#24-zero-mov-contiguous-calls--numeric-callprop-args-ibex-compile — pure numeric binary/unary CallProp args
    pub(crate) fn is_pure_call_prop_arg(&self, expr: &Expression<'a>) -> bool {
        self.is_pure_call_prop_arg_depth(expr, 0)
    }

    fn is_pure_call_prop_arg_depth(&self, expr: &Expression<'a>, depth: u8) -> bool {
        if depth > 4 {
            return false;
        }
        match expr.without_parentheses() {
            Expression::NumericLiteral(_)
            | Expression::StringLiteral(_)
            | Expression::BooleanLiteral(_)
            | Expression::NullLiteral(_) => true,
            Expression::UnaryExpression(u)
                if matches!(u.operator.as_str(), "-" | "+" | "~")
                    && (matches!(
                        u.argument.without_parentheses(),
                        Expression::NumericLiteral(_)
                    ) || (self.is_pure_call_prop_arg_depth(&u.argument, depth + 1)
                        && opt::is_number(&u.argument, self.analysis, &self.numbers))) =>
            {
                true
            }
            Expression::BinaryExpression(b)
                if matches!(
                    b.operator.as_str(),
                    "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>" | ">>>"
                ) && self.is_pure_call_prop_arg_depth(&b.left, depth + 1)
                    && self.is_pure_call_prop_arg_depth(&b.right, depth + 1)
                    && opt::is_number(&b.left, self.analysis, &self.numbers)
                    && opt::is_number(&b.right, self.analysis, &self.numbers) =>
            {
                true
            }
            Expression::Identifier(id) => {
                self.active_enum.is_none()
                    && self.analysis.symbol(id).is_some_and(|symbol| {
                        !self.analysis.is_cell(symbol)
                            && !self.analysis.needs_tdz(symbol)
                            && !self.analysis.module_imports.contains_key(&symbol)
                            && !self.analysis.class_inner_refs.contains_key(&id.span.start)
                            && (self.locals.contains_key(&symbol)
                                || self.bindings.contains_key(&symbol))
                    })
            }
            _ => false,
        }
    }

    fn emit_call_this_short(
        &mut self,
        dst: u8,
        callee_reg: u8,
        obj: u8,
        arguments: &[Argument<'a>],
    ) -> Result<()> {
        match arguments.len() {
            0 => self.emit(Opcode::CallThis0, &[dst, callee_reg, obj]),
            1 => {
                let a0 = self.expr(arguments[0].to_expression())?;
                self.emit(Opcode::CallThis1, &[dst, callee_reg, obj, a0]);
            }
            2 => {
                let mut a0 = self.expr(arguments[0].to_expression())?;
                if !self.is_temp(a0) && opt::expr_writes_local(arguments[1].to_expression()) {
                    let tmp = self.alloc()?;
                    self.mov(tmp, a0);
                    a0 = tmp;
                }
                let a1 = self.expr(arguments[1].to_expression())?;
                self.emit(Opcode::CallThis2, &[dst, callee_reg, obj, a0, a1]);
            }
            _ => unreachable!(),
        }
        Ok(())
    }
}

fn is_dataview_method_name(name: &str) -> bool {
    matches!(
        name,
        "getUint8"
            | "getInt8"
            | "getUint16"
            | "getInt16"
            | "getUint32"
            | "getInt32"
            | "getFloat32"
            | "getFloat64"
            | "setUint8"
            | "setInt8"
            | "setUint16"
            | "setInt16"
            | "setUint32"
            | "setInt32"
            | "setFloat32"
            | "setFloat64"
    )
}
