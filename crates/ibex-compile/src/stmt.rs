//! Structured statements become labeled control flow; abrupt completion crosses finally pads.

use ibex_bc::Opcode;
use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::{
    CompileError, Result,
    lower::{Abrupt, Control, Finally, Lower},
    resumable::expr_suspends,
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
                if self.id == 0 && self.analysis.is_cjs {
                    self.emit_cjs_export_bridge()?;
                }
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
            Statement::ForOfStatement(e) => self.for_of(e)?,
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
                if !c.declare {
                    let value = self.alloc()?;
                    self.class(c, value)?;
                }
            }
            Statement::TSEnumDeclaration(e) => self.ts_enum(e)?,
            Statement::TSNamespaceDeclaration(m) => self.ts_namespace(m)?,
            Statement::TSTypeAliasDeclaration(_)
            | Statement::TSInterfaceDeclaration(_)
            | Statement::TSImportEqualsDeclaration(_)
            | Statement::TSExternalModuleDeclaration(_)
            | Statement::TSGlobalDeclaration(_) => {}
            Statement::ExportNamedDeclaration(_) => {}
            Statement::ImportDeclaration(d) => {
                if !self.analysis.is_module && !d.import_kind.is_type() {
                    return Err(CompileError::new(
                        "static imports and re-exports require compile_file with a file resolver",
                    ));
                }
            }
            Statement::ExportFromDeclaration(d) => {
                if !self.analysis.is_module && !d.export_kind.is_type() {
                    return Err(CompileError::new(
                        "static imports and re-exports require compile_file with a file resolver",
                    ));
                }
            }
            Statement::ExportAllDeclaration(d) => {
                if !self.analysis.is_module && !d.export_kind.is_type() {
                    return Err(CompileError::new(
                        "static imports and re-exports require compile_file with a file resolver",
                    ));
                }
            }
            Statement::ExportDeclaration(e) => self.declaration(&e.declaration)?,
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if f.body.is_some() {
                        if f.id.is_some() {
                            self.function_declaration(f)?;
                        } else {
                            let val = self.alloc()?;
                            self.closure(
                                val,
                                self.analysis.function_ids[&f.scope_id.get().unwrap()],
                            )?;
                            if self.analysis.has_module_default_synth {
                                self.store_synth(crate::scope::SynthId::ModuleDefault, val)?;
                            }
                        }
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    if !c.declare {
                        let value = self.alloc()?;
                        self.class(c, value)?;
                        if c.id.is_none() && self.analysis.has_module_default_synth {
                            self.store_synth(crate::scope::SynthId::ModuleDefault, value)?;
                        }
                    }
                }
                ExportDefaultDeclarationKind::TSInterfaceDeclaration(_) => {}
                expression if expression.as_expression().is_some() => {
                    let val = self.expr(expression.to_expression())?;
                    if self.analysis.has_module_default_synth {
                        self.store_synth(crate::scope::SynthId::ModuleDefault, val)?;
                    }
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
            Declaration::FunctionDeclaration(f) if f.body.is_some() => self.function_declaration(f),
            Declaration::FunctionDeclaration(_) => Ok(()),
            Declaration::ClassDeclaration(c) if !c.declare => {
                let value = self.alloc()?;
                self.class(c, value)
            }
            Declaration::ClassDeclaration(_) => Ok(()),
            Declaration::TSEnumDeclaration(e) => self.ts_enum(e),
            Declaration::TSNamespaceDeclaration(m) => self.ts_namespace(m),
            Declaration::TSInterfaceDeclaration(_)
            | Declaration::TSTypeAliasDeclaration(_)
            | Declaration::TSImportEqualsDeclaration(_)
            | Declaration::TSExternalModuleDeclaration(_)
            | Declaration::TSGlobalDeclaration(_) => Ok(()),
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
                | Statement::ForOfStatement(_)
                | Statement::SwitchStatement(_)
        ) {
            self.pending_labels = labels;
            self.stmt(body)
        } else {
            let end = self.ir.label();
            let depth = self.finalizers.len();
            self.controls.push(Control {
                labels,
                break_to: end,
                continue_to: None,
                break_finally_depth: depth,
                continue_finally_depth: depth,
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
        let (target, depth) = if is_continue {
            (
                control
                    .continue_to
                    .ok_or_else(|| CompileError::new("continue label does not name a loop"))?,
                control.continue_finally_depth,
            )
        } else {
            (control.break_to, control.break_finally_depth)
        };
        self.abrupt(Abrupt::Jump(target, depth), None)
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
            let (kind, saved, kind_slot, value_slot, entry) = {
                let f = &self.finalizers[index];
                (f.kind, f.value, f.kind_slot, f.value_slot, f.entry)
            };
            if let Some(value) = value {
                if let Some(slot) = value_slot {
                    self.store_spill(slot, value)?;
                } else {
                    self.mov(saved, value);
                }
            }
            if let Some(slot) = kind_slot {
                let mark = self.mark();
                let tmp = self.alloc()?;
                self.number(tmp, code as f64)?;
                self.store_spill(slot, tmp)?;
                self.release(mark);
            } else {
                self.number(kind, code as f64)?;
            }
            self.ir.jump(entry);
        } else {
            match action {
                Abrupt::Return => {
                    if self.analysis.is_derived_ctor(self.id) {
                        self.emit_derived_return(value.unwrap(), self.id)?;
                    } else if self.is_resumable() {
                        self.emit_resumable_return(value.unwrap())?;
                    } else {
                        self.emit(Opcode::Ret, &[value.unwrap()]);
                    }
                }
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
        let spill_mark = self.spill_mark();
        let disc_slot = if self.is_resumable()
            && statement
                .cases
                .iter()
                .any(|c| c.test.as_ref().is_some_and(expr_suspends))
        {
            Some(self.spill(discriminant)?)
        } else {
            None
        };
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
                let disc = if let Some(slot) = disc_slot {
                    let r = self.alloc()?;
                    self.load_spill(r, slot)?;
                    r
                } else {
                    discriminant
                };
                self.ir.branch(Opcode::JStrictEq, &[disc, test], label);
                self.release(mark);
            } else {
                default = label;
            }
        }
        self.release_spill(spill_mark);
        self.ir.jump(default);
        let names = std::mem::take(&mut self.pending_labels);
        let depth = self.finalizers.len();
        self.controls.push(Control {
            labels: names,
            break_to: end,
            continue_to: None,
            break_finally_depth: depth,
            continue_finally_depth: depth,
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
        let spill_mark = self.spill_mark();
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
            let (kind_slot, value_slot) = if self.is_resumable() {
                (Some(self.alloc_spill_slot()), Some(self.alloc_spill_slot()))
            } else {
                (None, None)
            };
            self.finalizers.push(Finally {
                entry: final_entry,
                kind,
                value,
                kind_slot,
                value_slot,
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
            let (kind, saved, kind_slot, value_slot) =
                (context.kind, context.value, context.kind_slot, context.value_slot);
            if let Some(slot) = value_slot {
                self.store_spill(slot, exception)?;
            } else {
                self.mov(saved, exception);
            }
            if let Some(slot) = kind_slot {
                let tmp = self.alloc()?;
                self.number(tmp, -1.0)?;
                self.store_spill(slot, tmp)?;
            } else {
                self.number(kind, -1.0)?;
            }
            self.ir.jump(final_entry);
            self.ir.bind(normal);
            if let Some(slot) = kind_slot {
                let tmp = self.alloc()?;
                self.number(tmp, 0.0)?;
                self.store_spill(slot, tmp)?;
            } else {
                self.number(kind, 0.0)?;
            }
            self.ir.jump(final_entry);
            self.ir.bind(final_entry);
            let context = self.finalizers.pop().unwrap();
            self.block(finalizer)?;
            let kind_val = if let Some(slot) = kind_slot {
                let r = self.alloc()?;
                self.load_spill(r, slot)?;
                r
            } else {
                kind
            };
            let tag = self.alloc()?;
            let rethrow = self.ir.label();
            self.number(tag, -1.0)?;
            self.ir.branch(Opcode::JStrictEq, &[kind_val, tag], rethrow);
            let action_labels = context
                .actions
                .iter()
                .map(|_| self.ir.label())
                .collect::<Vec<_>>();
            for (index, &label) in action_labels.iter().enumerate() {
                self.number(tag, (index + 1) as f64)?;
                self.ir.branch(Opcode::JStrictEq, &[kind_val, tag], label);
            }
            self.ir.jump(end);
            self.ir.bind(rethrow);
            let saved_val = if let Some(slot) = value_slot {
                let r = self.alloc()?;
                self.load_spill(r, slot)?;
                r
            } else {
                saved
            };
            self.emit(Opcode::Throw, &[saved_val]);
            for (action, label) in context.actions.into_iter().zip(action_labels) {
                self.ir.bind(label);
                let saved_action_val = if let Some(slot) = value_slot {
                    let r = self.alloc()?;
                    self.load_spill(r, slot)?;
                    r
                } else {
                    saved
                };
                self.abrupt(action, Some(saved_action_val))?;
            }
        } else {
            self.ir.bind(normal);
        }
        self.ir.bind(end);
        self.release(mark);
        self.release_spill(spill_mark);
        Ok(())
    }

    /// Direct AST/IR lowering of `for..of` with exact `IteratorClose` and
    /// no-close-on-`.value`-throw semantics, composable with `yield`/`await`.
    ///
    /// @ref LLP 0005.003#step-1--reverse-pipeline-direct-lowering-green-at-every-step — direct for..of IR lowering
    fn for_of(&mut self, statement: &ForOfStatement<'a>) -> Result<()> {
        let is_await = statement.r#await;
        if is_await {
            let ok = matches!(
                self.resumable.as_ref().map(|r| r.kind),
                Some(crate::scope::ResumableKind::Async)
            );
            if !ok {
                return Err(CompileError::new("for await requires an async function"));
            }
        }
        let spill_mark = self.spill_mark();
        let mark = self.mark();
        if let Some(scope) = statement.scope_id.get() {
            self.enter_scope(scope)?;
        }
        let iterable = self.expr(&statement.right)?;
        let (fast_arr, iterator, next, done, is_sync_wrap) = if is_await {
            let (iterator, next, done, is_sync) = self.open_async_iterator(iterable)?;
            (None, iterator, next, done, Some(is_sync))
        } else if !self.is_resumable() {
            let is_fast = self.alloc()?;
            self.call_builtin(is_fast, crate::class::BUILTIN_IS_FAST_ARRAY, &[iterable])?;
            let idx = self.alloc()?;
            let one = self.alloc()?;
            let iterator = self.alloc()?;
            let next = self.alloc()?;
            let done = self.alloc()?;
            let init_slow = self.ir.label();
            let init_done = self.ir.label();
            self.ir.branch(Opcode::JFalse, &[is_fast], init_slow);
            self.number(idx, 0.0)?;
            self.number(one, 1.0)?;
            self.emit(Opcode::LoadUndef, &[iterator]);
            self.emit(Opcode::LoadUndef, &[next]);
            self.emit(Opcode::LoadTrue, &[done]);
            self.ir.jump(init_done);
            self.ir.bind(init_slow);
            let init_mark = self.mark();
            let (it_r, nx_r, dn_r) = self.open_iterator(iterable)?;
            self.mov(iterator, it_r);
            self.mov(next, nx_r);
            self.mov(done, dn_r);
            self.release(init_mark);
            self.ir.bind(init_done);
            (Some((is_fast, idx, one)), iterator, next, done, None)
        } else {
            let (iterator, next, done) = self.open_iterator(iterable)?;
            (None, iterator, next, done, None)
        };
        let spilled_iter = if self.is_resumable() {
            let sync_s = match is_sync_wrap {
                Some(r) => Some(self.spill(r)?),
                None => None,
            };
            Some((
                self.spill(iterator)?,
                self.spill(next)?,
                self.spill(done)?,
                sync_s,
            ))
        } else {
            None
        };

        let try_start = self.ir.label();
        let top = self.ir.label();
        let try_end = self.ir.label();
        let exceptional = self.ir.label();
        let normal = self.ir.label();
        let final_entry = self.ir.label();
        let end = self.ir.label();

        let exception = self.alloc()?;
        let kind = self.alloc()?;
        let saved_val = self.alloc()?;
        let (kind_slot, value_slot) = if self.is_resumable() {
            (Some(self.alloc_spill_slot()), Some(self.alloc_spill_slot()))
        } else {
            (None, None)
        };

        let depth_before = self.finalizers.len();
        self.finalizers.push(Finally {
            entry: final_entry,
            kind,
            value: saved_val,
            kind_slot,
            value_slot,
            actions: Vec::new(),
        });
        let depth_after = self.finalizers.len();
        let labels = std::mem::take(&mut self.pending_labels);
        self.controls.push(Control {
            labels,
            break_to: end,
            continue_to: Some(top),
            break_finally_depth: depth_before,
            continue_finally_depth: depth_after,
            unlabeled_break: true,
        });

        self.ir.bind(try_start);
        self.ir.bind(top);
        let step_mark = self.mark();
        let value = self.alloc()?;
        if let Some((is_fast, idx, one)) = fast_arr {
            let slow_step = self.ir.label();
            let fast_in_bounds = self.ir.label();
            let bind_body = self.ir.label();
            self.ir.branch(Opcode::JFalse, &[is_fast], slow_step);
            let len = self.alloc()?;
            self.emit(Opcode::GetLength, &[len, iterable]);
            self.ir.branch(Opcode::JLessN, &[idx, len], fast_in_bounds);
            self.ir.jump(end);
            self.ir.bind(fast_in_bounds);
            self.emit(Opcode::GetByVal, &[value, iterable, idx]);
            self.emit(Opcode::AddN, &[idx, idx, one]);
            self.ir.jump(bind_body);
            self.ir.bind(slow_step);
            let t_flag = self.alloc()?;
            self.emit(Opcode::LoadTrue, &[t_flag]);
            self.mov(done, t_flag);
            let result = self.alloc()?;
            self.call_registers(result, next, Some(iterator), &[])?;
            self.require_object(result, "Iterator result is not an object")?;
            let is_done = self.alloc()?;
            self.get_id(is_done, result, "done")?;
            self.ir.branch(Opcode::JTrue, &[is_done], normal);
            self.get_id(value, result, "value")?;
            let f_flag = self.alloc()?;
            self.emit(Opcode::LoadFalse, &[f_flag]);
            self.mov(done, f_flag);
            self.ir.bind(bind_body);
        } else {
            // Mark done = true while calling next() and reading .done / .value;
            // errors there must NOT invoke IteratorClose.
            let t_flag = self.alloc()?;
            self.emit(Opcode::LoadTrue, &[t_flag]);
            if let Some((_, _, done_s, _)) = spilled_iter {
                self.store_spill(done_s, t_flag)?;
            } else {
                self.mov(done, t_flag);
            }
            let (cur_iter, cur_next, cur_sync_s) = if let Some((iter_s, next_s, _, sync_s)) = spilled_iter {
                let i = self.alloc()?;
                let n = self.alloc()?;
                self.load_spill(i, iter_s)?;
                self.load_spill(n, next_s)?;
                (i, n, sync_s)
            } else {
                (iterator, next, None)
            };
            let raw_result = self.alloc()?;
            self.call_registers(raw_result, cur_next, Some(cur_iter), &[])?;
            let result = if is_await {
                let res_r = self.alloc()?;
                let sync_flag = self.alloc()?;
                self.load_spill(sync_flag, cur_sync_s.unwrap())?;
                let skip_await_res = self.ir.label();
                let have_res = self.ir.label();
                self.ir.branch(Opcode::JTrue, &[sync_flag], skip_await_res);
                self.emit_suspend_reg(raw_result, res_r, statement.span.start)?;
                self.ir.jump(have_res);
                self.ir.bind(skip_await_res);
                self.mov(res_r, raw_result);
                self.ir.bind(have_res);
                res_r
            } else {
                raw_result
            };
            self.require_object(result, "Iterator result is not an object")?;
            let is_done = self.alloc()?;
            self.get_id(is_done, result, "done")?;
            self.ir.branch(Opcode::JTrue, &[is_done], normal);
            if is_await {
                let raw_val = self.alloc()?;
                self.get_id(raw_val, result, "value")?;
                let sync_flag = self.alloc()?;
                self.load_spill(sync_flag, cur_sync_s.unwrap())?;
                let no_await_val = self.ir.label();
                let have_val = self.ir.label();
                self.ir.branch(Opcode::JFalse, &[sync_flag], no_await_val);
                self.emit_suspend_reg(raw_val, value, statement.span.start)?;
                self.ir.jump(have_val);
                self.ir.bind(no_await_val);
                self.mov(value, raw_val);
                self.ir.bind(have_val);
            } else {
                self.get_id(value, result, "value")?;
            }

            // From here on, iterator is open; abrupt exit in binding or body must close it.
            let f_flag = self.alloc()?;
            self.emit(Opcode::LoadFalse, &[f_flag]);
            if let Some((_, _, done_s, _)) = spilled_iter {
                self.store_spill(done_s, f_flag)?;
            } else {
                self.mov(done, f_flag);
            }
        }
        match &statement.left {
            ForStatementLeft::VariableDeclaration(d) => {
                if let Some(scope) = statement.scope_id.get() {
                    self.enter_scope(scope)?;
                }
                self.bind_pattern(&d.declarations[0].id, value)?;
            }
            target => self.assign_pattern(target.to_assignment_target(), value)?,
        }
        self.release(step_mark);
        self.stmt(&statement.body)?;
        self.ir.jump(top);
        self.ir.bind(try_end);

        // Catch exceptions from next/value/binding/body.
        self.ir.bind(exceptional);
        self.ir.handler(try_start, try_end, exceptional, exception);
        if let Some(slot) = value_slot {
            self.store_spill(slot, exception)?;
        } else {
            self.mov(saved_val, exception);
        }
        if let Some(slot) = kind_slot {
            let tmp = self.alloc()?;
            self.number(tmp, -1.0)?;
            self.store_spill(slot, tmp)?;
        } else {
            self.number(kind, -1.0)?;
        }
        self.ir.jump(final_entry);

        // Normal exhaustion
        self.ir.bind(normal);
        if let Some(slot) = kind_slot {
            let tmp = self.alloc()?;
            self.number(tmp, 0.0)?;
            self.store_spill(slot, tmp)?;
        } else {
            self.number(kind, 0.0)?;
        }
        self.ir.jump(final_entry);

        // Cleanup pad (runs on exhaustion, break, return, continue-outer, and throw)
        self.ir.bind(final_entry);
        self.controls.pop();
        let context = self.finalizers.pop().unwrap();
        let (close_iter, close_done) = if let Some((iter_s, _, done_s, _)) = spilled_iter {
            let i = self.alloc()?;
            let d = self.alloc()?;
            self.load_spill(i, iter_s)?;
            self.load_spill(d, done_s)?;
            (i, d)
        } else {
            (iterator, done)
        };
        let kind_val = if let Some(slot) = kind_slot {
            let r = self.alloc()?;
            self.load_spill(r, slot)?;
            r
        } else {
            kind
        };
        let tag = self.alloc()?;
        let on_throw = self.ir.label();
        self.number(tag, -1.0)?;
        self.ir.branch(Opcode::JStrictEq, &[kind_val, tag], on_throw);

        // Non-throw completion (normal, break, return, continue-outer): close without suppressing close errors.
        if is_await {
            self.async_iterator_close(close_iter, close_done, false, statement.span.start)?;
        } else {
            self.iterator_close(close_iter, close_done, false)?;
        }
        let action_labels = context
            .actions
            .iter()
            .map(|_| self.ir.label())
            .collect::<Vec<_>>();
        let kind_val2 = if is_await && let Some(slot) = kind_slot {
            let r = self.alloc()?;
            self.load_spill(r, slot)?;
            r
        } else {
            kind_val
        };
        for (index, &label) in action_labels.iter().enumerate() {
            self.number(tag, (index + 1) as f64)?;
            self.ir.branch(Opcode::JStrictEq, &[kind_val2, tag], label);
        }
        self.ir.jump(end);

        // Throw completion: close suppressing close errors, then rethrow original exception.
        self.ir.bind(on_throw);
        if is_await {
            self.async_iterator_close(close_iter, close_done, true, statement.span.start)?;
        } else {
            self.iterator_close(close_iter, close_done, true)?;
        }
        let saved_exc = if let Some(slot) = value_slot {
            let r = self.alloc()?;
            self.load_spill(r, slot)?;
            r
        } else {
            saved_val
        };
        self.emit(Opcode::Throw, &[saved_exc]);

        for (action, label) in context.actions.into_iter().zip(action_labels) {
            self.ir.bind(label);
            let saved_action_val = if let Some(slot) = value_slot {
                let r = self.alloc()?;
                self.load_spill(r, slot)?;
                r
            } else {
                saved_val
            };
            self.abrupt(action, Some(saved_action_val))?;
        }

        self.ir.bind(end);
        self.release(mark);
        self.release_spill(spill_mark);
        Ok(())
    }

    fn for_in(&mut self, statement: &ForInStatement<'a>) -> Result<()> {
        if let Some(scope) = statement.scope_id.get() {
            self.enter_scope(scope)?;
        }
        let spill_mark = self.spill_mark();
        let object = self.expr(&statement.right)?;
        let end = self.ir.label();
        self.branch_nullish(object, end)?;
        let keys = self.enumerable_keys(object)?;
        let length = self.alloc()?;
        self.emit(Opcode::GetLength, &[length, keys]);
        let index = self.alloc()?;
        self.number(index, 0.0)?;
        let spilled = if self.is_resumable() {
            Some((
                self.spill(object)?,
                self.spill(keys)?,
                self.spill(length)?,
                self.spill(index)?,
            ))
        } else {
            None
        };
        let top = self.ir.label();
        let body = self.ir.label();
        let step = self.ir.label();
        let labels = std::mem::take(&mut self.pending_labels);
        self.push_loop(end, step, labels);
        self.ir.bind(top);
        if let Some((_, _, len_s, idx_s)) = spilled {
            let m = self.mark();
            let idx = self.alloc()?;
            let len = self.alloc()?;
            self.load_spill(idx, idx_s)?;
            self.load_spill(len, len_s)?;
            self.ir.branch(Opcode::JLessN, &[idx, len], body);
            self.release(m);
        } else {
            self.ir.branch(Opcode::JLessN, &[index, length], body);
        }
        self.ir.jump(end);
        self.ir.bind(body);
        let mark = self.mark();
        let key = self.alloc()?;
        if let Some((obj_s, keys_s, _, idx_s)) = spilled {
            let cur_obj = self.alloc()?;
            let cur_keys = self.alloc()?;
            let cur_idx = self.alloc()?;
            self.load_spill(cur_obj, obj_s)?;
            self.load_spill(cur_keys, keys_s)?;
            self.load_spill(cur_idx, idx_s)?;
            self.emit(Opcode::GetByVal, &[key, cur_keys, cur_idx]);
            let present = self.alloc()?;
            self.emit(Opcode::In, &[present, key, cur_obj]);
            self.ir.branch(Opcode::JFalse, &[present], step);
        } else {
            self.emit(Opcode::GetByVal, &[key, keys, index]);
            let present = self.alloc()?;
            self.emit(Opcode::In, &[present, key, object]);
            self.ir.branch(Opcode::JFalse, &[present], step);
        }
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
        if let Some((_, _, len_s, idx_s)) = spilled {
            let m = self.mark();
            let idx = self.alloc()?;
            let len = self.alloc()?;
            self.load_spill(idx, idx_s)?;
            self.load_spill(len, len_s)?;
            self.emit(Opcode::AddI8N, &[idx, idx, 1]);
            self.store_spill(idx_s, idx)?;
            self.ir.branch(Opcode::JLessN, &[idx, len], body);
            self.release(m);
        } else {
            self.ir.branch(Opcode::IncAndJLessN, &[index, length], body);
        }
        self.ir.bind(end);
        self.controls.pop();
        self.release_spill(spill_mark);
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
            ExportDefaultDeclarationKind::FunctionDeclaration(function) if function.id.is_some() => {
                Some(function)
            }
            _ => None,
        },
        _ => None,
    }
}
