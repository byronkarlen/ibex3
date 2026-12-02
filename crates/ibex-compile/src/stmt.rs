//! Structured statements become labeled control flow; abrupt completion crosses finally pads.

use ibex_bc::Opcode;
use oxc_ast::ast::*;
use oxc_semantic::SymbolId;
use oxc_span::{GetSpan, Span};

use crate::{
    CompileError, Result,
    ir::Label,
    lower::{Abrupt, Control, Finally, Lower},
    opt,
};

impl<'a> Lower<'_, '_, 'a> {
    pub fn statements(&mut self, statements: &[Statement<'a>]) -> Result<()> {
        let mark = self.mark();
        for statement in statements {
            if let Some(function) = hoisted_function(statement)
                && function.body.is_some()
            {
                self.function_declaration(function)?;
                self.release(mark);
            }
        }
        for statement in statements {
            if hoisted_function(statement).is_none() {
                self.stmt(statement)?;
            }
            self.release(mark);
        }
        Ok(())
    }

    fn function_declaration(&mut self, function: &Function<'a>) -> Result<()> {
        let value = self.alloc()?;
        self.closure(
            value,
            self.analysis.function_ids[&function.scope_id.get().unwrap()],
        )?;
        if let Some(binding) = &function.id {
            self.store_binding(binding.symbol_id.get(), binding.name.as_str(), value)?;
        }
        Ok(())
    }

    pub fn stmt(&mut self, statement: &Statement<'a>) -> Result<()> {
        let mark = self.mark();
        match statement {
            Statement::EmptyStatement(_) | Statement::DebuggerStatement(_) => {}
            Statement::ExpressionStatement(e) => {
                self.discard_expression(&e.expression)?;
            }
            Statement::VariableDeclaration(d) => self.variable(d)?,
            Statement::FunctionDeclaration(f) if f.body.is_some() => {
                self.function_declaration(f)?
            }
            Statement::FunctionDeclaration(_) => {}
            Statement::BlockStatement(block) => self.block(block)?,
            Statement::ReturnStatement(r) => {
                let value = if let Some(e) = &r.argument {
                    self.expr(e)?
                } else {
                    let value = self.alloc()?;
                    self.emit(Opcode::LoadUndef, &[value]);
                    value
                };
                self.abrupt(Abrupt::Return, Some(value))?;
            }
            Statement::ThrowStatement(t) => {
                let value = self.expr(&t.argument)?;
                self.emit(Opcode::Throw, &[value]);
            }
            Statement::IfStatement(e) => {
                let otherwise = self.ir.label();
                let end = self.ir.label();
                let test = self.expr(&e.test)?;
                self.ir.branch(Opcode::JFalse, &[test], otherwise);
                self.release(mark);
                self.stmt(&e.consequent)?;
                self.ir.jump(end);
                self.ir.bind(otherwise);
                if let Some(alternate) = &e.alternate {
                    self.stmt(alternate)?;
                }
                self.ir.bind(end);
            }
            Statement::WhileStatement(e) => self.while_loop(&e.test, &e.body, false)?,
            Statement::DoWhileStatement(e) => self.while_loop(&e.test, &e.body, true)?,
            Statement::ForStatement(e) => self.for_loop(e)?,
            Statement::ForInStatement(e) => self.for_in(e)?,
            Statement::BreakStatement(e) => {
                self.control_jump(e.label.as_ref().map(|l| l.name.as_str()), false)?
            }
            Statement::ContinueStatement(e) => {
                self.control_jump(e.label.as_ref().map(|l| l.name.as_str()), true)?
            }
            Statement::LabeledStatement(e) => self.labeled(e)?,
            Statement::SwitchStatement(e) => self.switch(e)?,
            Statement::TryStatement(e) => self.try_statement(e)?,
            Statement::ClassDeclaration(c) => {
                let value = self.alloc()?;
                self.class(c, value)?;
            }
            Statement::TSTypeAliasDeclaration(_) | Statement::TSInterfaceDeclaration(_) => {}
            Statement::ExportNamedDeclaration(_) => {}
            Statement::ExportDeclaration(e) => self.declaration(&e.declaration)?,
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    self.function_declaration(f)?
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    let value = self.alloc()?;
                    self.class(c, value)?;
                }
                expression if expression.as_expression().is_some() => {
                    self.expr(expression.to_expression())?;
                }
                _ => return Err(CompileError::new("unsupported default export")),
            },
            _ => {
                return Err(CompileError::new(format!(
                    "unsupported statement at byte {}",
                    statement.span().start
                )));
            }
        }
        self.release(mark);
        Ok(())
    }

    fn declaration(&mut self, declaration: &Declaration<'a>) -> Result<()> {
        match declaration {
            Declaration::VariableDeclaration(d) => self.variable(d),
            Declaration::FunctionDeclaration(f) => self.function_declaration(f),
            Declaration::ClassDeclaration(c) => {
                let value = self.alloc()?;
                self.class(c, value)
            }
            Declaration::TSInterfaceDeclaration(_) | Declaration::TSTypeAliasDeclaration(_) => {
                Ok(())
            }
            _ => Err(CompileError::new("unsupported exported declaration")),
        }
    }

    fn variable(&mut self, declaration: &VariableDeclaration<'a>) -> Result<()> {
        if declaration.declare {
            return Ok(());
        }
        let mark = self.mark();
        for variable in &declaration.declarations {
            if let Some(initializer) = &variable.init {
                let value = self.expr(initializer)?;
                self.bind_pattern(&variable.id, value)?;
            } else if declaration.kind != VariableDeclarationKind::Var {
                let value = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[value]);
                self.bind_pattern(&variable.id, value)?;
            }
            self.release(mark);
        }
        Ok(())
    }

    fn block(&mut self, block: &BlockStatement<'a>) -> Result<()> {
        if let Some(scope) = block.scope_id.get() {
            self.enter_scope(scope)?;
        }
        self.statements(&block.body)
    }

    fn push_loop(&mut self, end: Label, step: Label, labels: Vec<String>) {
        self.controls.push(Control {
            labels,
            break_to: end,
            continue_to: Some(step),
            finally_depth: self.finalizers.len(),
            unlabeled_break: true,
        });
    }

    fn while_loop(
        &mut self,
        test: &Expression<'a>,
        body: &Statement<'a>,
        do_first: bool,
    ) -> Result<()> {
        let mark = self.mark();
        let top = self.ir.label();
        let step = self.ir.label();
        let end = self.ir.label();
        let labels = std::mem::take(&mut self.pending_labels);
        self.push_loop(end, step, labels);
        if !do_first {
            self.ir.jump(step);
        }
        self.ir.bind(top);
        self.stmt(body)?;
        self.ir.bind(step);
        let value = self.expr(test)?;
        self.ir.branch(Opcode::JTrue, &[value], top);
        self.ir.bind(end);
        self.controls.pop();
        self.release(mark);
        Ok(())
    }

    fn writes_within(&self, symbol: SymbolId, span: Span) -> bool {
        self.analysis.writes.get(&symbol).is_some_and(|writes| {
            writes
                .iter()
                .any(|w| w.start >= span.start && w.end <= span.end)
        })
    }

    fn fusion<'b>(
        &self,
        statement: &'b ForStatement<'a>,
    ) -> Option<(u8, &'b Expression<'a>, bool)> {
        let Expression::BinaryExpression(test) = statement.test.as_ref()? else {
            return None;
        };
        if test.operator.as_str() != "<" {
            return None;
        }
        let Expression::Identifier(counter) = &test.left else {
            return None;
        };
        let symbol = self.analysis.symbol(counter)?;
        if !self.analysis.numeric.contains(&symbol)
            || self.analysis.captured.contains(&symbol)
            || self.writes_within(symbol, statement.body.span())
        {
            return None;
        }
        let Expression::UpdateExpression(update) = statement.update.as_ref()? else {
            return None;
        };
        let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &update.argument else {
            return None;
        };
        if update.operator.as_str() != "++" || self.analysis.symbol(id) != Some(symbol) {
            return None;
        }
        let known_number = opt::is_number(&test.right, self.analysis, &self.analysis.numeric);
        if opt::numeric_constant(&test.right).is_none() {
            let Expression::Identifier(limit) = &test.right else {
                return None;
            };
            let limit = self.analysis.symbol(limit)?;
            if limit == symbol
                || !self.locals.contains_key(&limit)
                || self.analysis.captured.contains(&limit)
                || self.writes_within(limit, statement.span)
            {
                return None;
            }
        }
        Some((*self.locals.get(&symbol)?, &test.right, known_number))
    }

    fn for_loop(&mut self, statement: &ForStatement<'a>) -> Result<()> {
        let mark = self.mark();
        if let Some(scope) = statement.scope_id.get() {
            self.enter_scope(scope)?;
        }
        if let Some(init) = &statement.init {
            match init {
                ForStatementInit::VariableDeclaration(d) => self.variable(d)?,
                expression => {
                    self.expr(expression.to_expression())?;
                }
            }
            self.release(mark);
        }
        self.clone_loop_cells(statement)?;
        let labels = std::mem::take(&mut self.pending_labels);
        let end = self.ir.label();
        if let Some((counter, limit, known_number)) = self.fusion(statement) {
            let limit_reg = self.expr(limit)?;
            let slow = self.ir.label();
            if !known_number {
                let temp_mark = self.mark();
                let ty = self.alloc()?;
                let number = self.alloc()?;
                self.emit(Opcode::TypeOf, &[ty, limit_reg]);
                self.string(number, "number");
                self.ir.branch(Opcode::JStrictNeq, &[ty, number], slow);
                self.release(temp_mark);
            }
            self.fused_loop(statement, counter, limit_reg, end, labels.clone())?;
            if !known_number {
                self.ir.bind(slow);
                self.generic_for(statement, end, labels)?;
            }
        } else {
            self.generic_for(statement, end, labels)?;
        }
        self.ir.bind(end);
        self.release(mark);
        Ok(())
    }

    fn fused_loop(
        &mut self,
        statement: &ForStatement<'a>,
        counter: u8,
        limit: u8,
        end: Label,
        labels: Vec<String>,
    ) -> Result<()> {
        let body = self.ir.label();
        let step = self.ir.label();
        self.ir.branch(Opcode::JLessN, &[counter, limit], body);
        self.ir.jump(end);
        self.ir.bind(body);
        self.push_loop(end, step, labels);
        self.stmt(&statement.body)?;
        self.ir.bind(step);
        self.ir
            .branch(Opcode::IncAndJLessN, &[counter, limit], body);
        self.ir.jump(end);
        self.controls.pop();
        Ok(())
    }

    fn generic_for(
        &mut self,
        statement: &ForStatement<'a>,
        end: Label,
        labels: Vec<String>,
    ) -> Result<()> {
        let mark = self.mark();
        let test = self.ir.label();
        let body = self.ir.label();
        let step = self.ir.label();
        self.push_loop(end, step, labels);
        self.ir.bind(test);
        if let Some(condition) = &statement.test {
            self.condition(condition, body, end)?;
            self.release(mark);
        } else {
            self.ir.jump(body);
        }
        self.ir.bind(body);
        self.stmt(&statement.body)?;
        self.ir.bind(step);
        self.clone_loop_cells(statement)?;
        if let Some(update) = &statement.update {
            self.discard_expression(update)?;
            self.release(mark);
        }
        self.ir.jump(test);
        self.controls.pop();
        Ok(())
    }

    fn condition(&mut self, condition: &Expression<'a>, yes: Label, no: Label) -> Result<()> {
        if let Expression::BinaryExpression(test) = condition {
            let numeric = opt::is_number(&test.left, self.analysis, &self.analysis.numeric)
                && opt::is_number(&test.right, self.analysis, &self.analysis.numeric);
            let opcode = match test.operator.as_str() {
                "<" => Some(if numeric {
                    Opcode::JLessN
                } else {
                    Opcode::JLess
                }),
                "<=" if numeric => Some(Opcode::JLeN),
                "===" => Some(Opcode::JStrictEq),
                "!==" => Some(Opcode::JStrictNeq),
                _ => None,
            };
            if let Some(opcode) = opcode {
                let a = self.expr(&test.left)?;
                let b = self.expr(&test.right)?;
                self.ir.branch(opcode, &[a, b], yes);
                self.ir.jump(no);
                return Ok(());
            }
        }
        let value = self.expr(condition)?;
        self.ir.branch(Opcode::JTrue, &[value], yes);
        self.ir.jump(no);
        Ok(())
    }

    fn clone_loop_cells(&mut self, statement: &ForStatement<'a>) -> Result<()> {
        if let Some(ForStatementInit::VariableDeclaration(d)) = &statement.init
            && d.kind != VariableDeclarationKind::Var
            && let Some(scope) = statement.scope_id.get()
        {
            let mark = self.mark();
            let mut symbols = self
                .analysis
                .scoping
                .get_bindings(scope)
                .values()
                .copied()
                .collect::<Vec<_>>();
            symbols.sort_by_key(|s| self.analysis.scoping.symbol_span(*s).start);
            for symbol in symbols {
                if self.analysis.captured.contains(&symbol) && self.locals.contains_key(&symbol) {
                    let cell = self.cell(symbol)?;
                    let value = self.alloc()?;
                    self.emit(Opcode::LoadCell, &[value, cell]);
                    self.emit(Opcode::NewCell, &[cell, value]);
                    self.release(mark);
                }
            }
        }
        Ok(())
    }

    fn labeled(&mut self, statement: &LabeledStatement<'a>) -> Result<()> {
        let mut labels = vec![statement.label.name.to_string()];
        let mut body = &statement.body;
        while let Statement::LabeledStatement(statement) = body {
            labels.push(statement.label.name.to_string());
            body = &statement.body;
        }
        if matches!(
            body,
            Statement::ForStatement(_)
                | Statement::WhileStatement(_)
                | Statement::DoWhileStatement(_)
                | Statement::ForInStatement(_)
                | Statement::SwitchStatement(_)
        ) {
            self.pending_labels = labels;
            self.stmt(body)
        } else {
            let end = self.ir.label();
            self.controls.push(Control {
                labels,
                break_to: end,
                continue_to: None,
                finally_depth: self.finalizers.len(),
                unlabeled_break: false,
            });
            self.stmt(body)?;
            self.controls.pop();
            self.ir.bind(end);
            Ok(())
        }
    }

    fn control_jump(&mut self, label: Option<&str>, is_continue: bool) -> Result<()> {
        let control = self
            .controls
            .iter()
            .rev()
            .find(|control| match label {
                Some(label) => control.labels.iter().any(|name| name == label),
                None => {
                    if is_continue {
                        control.continue_to.is_some()
                    } else {
                        control.unlabeled_break
                    }
                }
            })
            .ok_or_else(|| CompileError::new("break/continue has no enclosing target"))?;
        let target = if is_continue {
            control
                .continue_to
                .ok_or_else(|| CompileError::new("continue label does not name a loop"))?
        } else {
            control.break_to
        };
        self.abrupt(Abrupt::Jump(target, control.finally_depth), None)
    }

    pub fn abrupt(&mut self, action: Abrupt, value: Option<u8>) -> Result<()> {
        let target_depth = match action {
            Abrupt::Return => 0,
            Abrupt::Jump(_, depth) => depth,
        };
        if self.finalizers.len() > target_depth {
            let index = self.finalizers.len() - 1;
            let code = if let Some(position) = self.finalizers[index]
                .actions
                .iter()
                .position(|a| *a == action)
            {
                position + 1
            } else {
                self.finalizers[index].actions.push(action);
                self.finalizers[index].actions.len()
            };
            let (kind, saved, entry) = {
                let f = &self.finalizers[index];
                (f.kind, f.value, f.entry)
            };
            if let Some(value) = value {
                self.mov(saved, value);
            }
            self.number(kind, code as f64)?;
            self.ir.jump(entry);
        } else {
            match action {
                Abrupt::Return => self.emit(Opcode::Ret, &[value.unwrap()]),
                Abrupt::Jump(label, _) => self.ir.jump(label),
            }
        }
        Ok(())
    }

    fn switch(&mut self, statement: &SwitchStatement<'a>) -> Result<()> {
        if let Some(scope) = statement.scope_id.get() {
            self.enter_scope(scope)?;
        }
        let discriminant = self.expr(&statement.discriminant)?;
        let mark = self.mark();
        let end = self.ir.label();
        let labels = statement
            .cases
            .iter()
            .map(|_| self.ir.label())
            .collect::<Vec<_>>();
        let mut default = end;
        for (case, &label) in statement.cases.iter().zip(&labels) {
            if let Some(test) = &case.test {
                let test = self.expr(test)?;
                self.ir
                    .branch(Opcode::JStrictEq, &[discriminant, test], label);
                self.release(mark);
            } else {
                default = label;
            }
        }
        self.ir.jump(default);
        let names = std::mem::take(&mut self.pending_labels);
        self.controls.push(Control {
            labels: names,
            break_to: end,
            continue_to: None,
            finally_depth: self.finalizers.len(),
            unlabeled_break: true,
        });
        for (case, label) in statement.cases.iter().zip(labels) {
            self.ir.bind(label);
            self.statements(&case.consequent)?;
        }
        self.controls.pop();
        self.ir.bind(end);
        Ok(())
    }

    fn try_statement(&mut self, statement: &TryStatement<'a>) -> Result<()> {
        let mark = self.mark();
        let start = self.ir.label();
        let try_end = self.ir.label();
        let caught = self.ir.label();
        let normal = self.ir.label();
        let end = self.ir.label();
        let exception = self.alloc()?;
        let final_entry = self.ir.label();
        if statement.finalizer.is_some() {
            let kind = self.alloc()?;
            let value = self.alloc()?;
            self.finalizers.push(Finally {
                entry: final_entry,
                kind,
                value,
                actions: Vec::new(),
            });
        }
        self.ir.bind(start);
        self.block(&statement.block)?;
        self.ir.jump(normal);
        self.ir.bind(try_end);
        if let Some(handler) = &statement.handler {
            self.ir.bind(caught);
            self.ir.handler(start, try_end, caught, exception);
            if let Some(scope) = handler.scope_id.get() {
                self.enter_scope(scope)?;
            }
            if let Some(scope) = handler.body.scope_id.get()
                && Some(scope) != handler.scope_id.get()
            {
                self.enter_scope(scope)?;
            }
            if let Some(param) = &handler.param {
                self.bind_pattern(&param.pattern, exception)?;
            }
            self.statements(&handler.body.body)?;
            self.ir.jump(normal);
        }
        if let Some(finalizer) = &statement.finalizer {
            let catch_end = self.ir.label();
            self.ir.bind(catch_end);
            let exceptional = self.ir.label();
            self.ir.bind(exceptional);
            if statement.handler.is_some() {
                self.ir.handler(caught, catch_end, exceptional, exception);
            } else {
                self.ir.handler(start, try_end, exceptional, exception);
            }
            let context = self.finalizers.last().unwrap();
            let (kind, saved) = (context.kind, context.value);
            self.mov(saved, exception);
            self.number(kind, -1.0)?;
            self.ir.jump(final_entry);
            self.ir.bind(normal);
            self.number(kind, 0.0)?;
            self.ir.jump(final_entry);
            self.ir.bind(final_entry);
            let context = self.finalizers.pop().unwrap();
            self.block(finalizer)?;
            let tag = self.alloc()?;
            let rethrow = self.ir.label();
            self.number(tag, -1.0)?;
            self.ir.branch(Opcode::JStrictEq, &[kind, tag], rethrow);
            let action_labels = context
                .actions
                .iter()
                .map(|_| self.ir.label())
                .collect::<Vec<_>>();
            for (index, &label) in action_labels.iter().enumerate() {
                self.number(tag, (index + 1) as f64)?;
                self.ir.branch(Opcode::JStrictEq, &[kind, tag], label);
            }
            self.ir.jump(end);
            self.ir.bind(rethrow);
            self.emit(Opcode::Throw, &[saved]);
            for (action, label) in context.actions.into_iter().zip(action_labels) {
                self.ir.bind(label);
                self.abrupt(action, Some(saved))?;
            }
        } else {
            self.ir.bind(normal);
        }
        self.ir.bind(end);
        self.release(mark);
        Ok(())
    }

    fn for_in(&mut self, statement: &ForInStatement<'a>) -> Result<()> {
        if let Some(scope) = statement.scope_id.get() {
            self.enter_scope(scope)?;
        }
        let object = self.expr(&statement.right)?;
        let end = self.ir.label();
        self.branch_nullish(object, end)?;
        let keys = self.enumerable_keys(object)?;
        let length = self.alloc()?;
        self.emit(Opcode::GetLength, &[length, keys]);
        let index = self.alloc()?;
        self.number(index, 0.0)?;
        let top = self.ir.label();
        let body = self.ir.label();
        let step = self.ir.label();
        let labels = std::mem::take(&mut self.pending_labels);
        self.push_loop(end, step, labels);
        self.ir.bind(top);
        self.ir.branch(Opcode::JLessN, &[index, length], body);
        self.ir.jump(end);
        self.ir.bind(body);
        let mark = self.mark();
        let key = self.alloc()?;
        self.emit(Opcode::GetByVal, &[key, keys, index]);
        let present = self.alloc()?;
        self.emit(Opcode::In, &[present, key, object]);
        self.ir.branch(Opcode::JFalse, &[present], step);
        match &statement.left {
            ForStatementLeft::VariableDeclaration(d) => {
                if let Some(scope) = statement.scope_id.get() {
                    self.enter_scope(scope)?;
                }
                self.bind_pattern(&d.declarations[0].id, key)?;
            }
            target => self.assign_pattern(target.to_assignment_target(), key)?,
        }
        self.release(mark);
        self.stmt(&statement.body)?;
        self.ir.bind(step);
        self.ir.branch(Opcode::IncAndJLessN, &[index, length], body);
        self.ir.bind(end);
        self.controls.pop();
        Ok(())
    }

    fn enumerable_keys(&mut self, object: u8) -> Result<u8> {
        let keys = self.alloc()?;
        self.emit_u16(Opcode::NewArray, keys, 0);
        let mark = self.mark();
        let builtin = self.alloc()?;
        self.get_global(builtin, "Object")?;
        let current = self.alloc()?;
        self.mov(current, object);
        let seen = self.alloc()?;
        let null = self.alloc()?;
        self.emit(Opcode::LoadNull, &[null]);
        self.emit(Opcode::NewObjectWithProto, &[seen, null, 4]);
        let names_method = self.alloc()?;
        self.get_id(names_method, builtin, "getOwnPropertyNames")?;
        let descriptor_method = self.alloc()?;
        self.get_id(descriptor_method, builtin, "getOwnPropertyDescriptor")?;
        let prototype_method = self.alloc()?;
        self.get_id(prototype_method, builtin, "getPrototypeOf")?;
        let names = self.alloc()?;
        let length = self.alloc()?;
        let index = self.alloc()?;
        let property = self.alloc()?;
        let descriptor = self.alloc()?;
        let flag = self.alloc()?;
        let prototype = self.ir.label();
        let body = self.ir.label();
        let step = self.ir.label();
        let next_prototype = self.ir.label();
        let end = self.ir.label();
        self.ir.bind(prototype);
        self.branch_nullish(current, end)?;
        self.call_registers(names, names_method, Some(builtin), &[current])?;
        self.emit(Opcode::GetLength, &[length, names]);
        self.number(index, 0.0)?;
        self.ir.branch(Opcode::JLessN, &[index, length], body);
        self.ir.jump(next_prototype);
        self.ir.bind(body);
        self.emit(Opcode::GetByVal, &[property, names, index]);
        self.emit(Opcode::GetByVal, &[flag, seen, property]);
        self.ir.branch(Opcode::JTrue, &[flag], step);
        self.call_registers(
            descriptor,
            descriptor_method,
            Some(builtin),
            &[current, property],
        )?;
        self.branch_nullish(descriptor, step)?;
        self.emit(Opcode::LoadTrue, &[flag]);
        self.emit(Opcode::PutByVal, &[seen, property, flag]);
        self.get_id(flag, descriptor, "enumerable")?;
        self.ir.branch(Opcode::JFalse, &[flag], step);
        self.emit(Opcode::ArrayPush, &[keys, property]);
        self.ir.bind(step);
        self.ir.branch(Opcode::IncAndJLessN, &[index, length], body);
        self.ir.bind(next_prototype);
        self.call_registers(current, prototype_method, Some(builtin), &[current])?;
        self.ir.jump(prototype);
        self.ir.bind(end);
        self.release(mark);
        Ok(keys)
    }
}

fn hoisted_function<'s, 'a>(statement: &'s Statement<'a>) -> Option<&'s Function<'a>> {
    match statement {
        Statement::FunctionDeclaration(function) => Some(function),
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::FunctionDeclaration(function) => Some(function),
            _ => None,
        },
        Statement::ExportDefaultDeclaration(export) => match &export.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(function) => Some(function),
            _ => None,
        },
        _ => None,
    }
}
