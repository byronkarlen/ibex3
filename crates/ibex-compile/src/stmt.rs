//! Structured statements become labeled control flow; abrupt completion crosses finally pads.

use ibex_bc::Opcode;
use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::{
    CompileError, Result,
    lower::{Abrupt, Control, Finally, Lower},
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
            self.init_binding(binding.symbol_id.get(), binding.name.as_str(), value)?;
        }
        Ok(())
    }

    pub fn stmt(&mut self, statement: &Statement<'a>) -> Result<()> {
        let prev_span = self.ir.set_span(Some(statement.span().start));
        let result = self.stmt_inner(statement);
        self.ir.set_span(prev_span);
        result
    }

    fn stmt_inner(&mut self, statement: &Statement<'a>) -> Result<()> {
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
                self.branch_condition(&e.test, otherwise, false)?;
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
            Statement::ImportDeclaration(_)
            | Statement::ExportFromDeclaration(_)
            | Statement::ExportAllDeclaration(_) => {
                return Err(CompileError::new(
                    "static imports and re-exports require compile_file with a file resolver",
                ));
            }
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

    pub fn variable(&mut self, declaration: &VariableDeclaration<'a>) -> Result<()> {
        if declaration.declare {
            return Ok(());
        }
        let mark = self.mark();
        for variable in &declaration.declarations {
            if let Some(initializer) = &variable.init {
                let direct_reg = if declaration.kind != VariableDeclarationKind::Var
                    && let BindingPattern::BindingIdentifier(id) = &variable.id
                    && let Some(symbol) = id.symbol_id.get()
                    && let Some(&reg) = self.locals.get(&symbol)
                    && !self.analysis.is_cell(symbol)
                    && !self.analysis.all_refs.get(&symbol).is_some_and(|refs| {
                        let span = initializer.span();
                        refs.iter()
                            .any(|r| r.start >= span.start && r.end <= span.end)
                    }) {
                    Some((symbol, reg))
                } else {
                    None
                };
                if let Some((symbol, reg)) = direct_reg {
                    self.expr_into(initializer, reg)?;
                    self.mark_initialized(symbol)?;
                } else {
                    let value = self.expr(initializer)?;
                    self.bind_pattern(&variable.id, value)?;
                }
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
