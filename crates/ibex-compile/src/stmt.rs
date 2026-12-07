//! Structured statements become labeled control flow; abrupt completion crosses finally pads.

use ibex_bc::Opcode;
use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::{
    CompileError, Result,
    ir::Label,
    lower::{Abrupt, Control, Finally, Lower},
    opt,
    resumable::expr_suspends,
    scope::{ModuleExport, SynthId},
};

impl<'a> Lower<'_, '_, 'a> {
    /// Returns `true` if the current compilation unit executes in strict mode.
    pub(crate) fn is_strict_mode(&self) -> bool {
        if self.analysis.is_module {
            return true;
        }
        let mut cur = Some(self.id);
        while let Some(fid) = cur {
            if self.analysis.ctor_class.contains_key(&fid)
                || self.analysis.fn_class_ctx.contains_key(&fid)
            {
                return true;
            }
            let strict = match self.analysis.functions.get(fid as usize) {
                Some(crate::scope::Unit::ResumableDriver(outer_id)) => {
                    cur = Some(*outer_id);
                    continue;
                }
                Some(crate::scope::Unit::Script(p)) => {
                    p.directives.iter().any(|d| d.directive == "use strict")
                }
                Some(crate::scope::Unit::Function(f)) => {
                    f.scope_id
                        .get()
                        .is_some_and(|s| self.analysis.scoping.scope_flags(s).is_strict_mode())
                        || f.body
                            .as_ref()
                            .is_some_and(|b| b.directives.iter().any(|d| d.directive == "use strict"))
                }
                Some(crate::scope::Unit::Arrow(f)) => {
                    f.scope_id
                        .get()
                        .is_some_and(|s| self.analysis.scoping.scope_flags(s).is_strict_mode())
                        || matches!(
                            &f.body,
                            ArrowFunctionBody::FunctionBody(b)
                                if b.directives.iter().any(|d| d.directive == "use strict")
                        )
                }
                Some(
                    crate::scope::Unit::EmptyConstructor(_)
                    | crate::scope::Unit::DerivedEmptyConstructor(_)
                    | crate::scope::Unit::ClassFieldInit(_)
                    | crate::scope::Unit::ClassStaticField(_, _)
                    | crate::scope::Unit::ClassStaticBlock(_, _),
                ) => true,
                _ => false,
            };
            if strict {
                return true;
            }
            cur = self.analysis.parent_function(fid);
        }
        false
    }

    pub fn emit_script_var_hoists(&mut self) -> Result<()> {
        let root_scope = self.analysis.scoping.root_scope_id();
        // ES2024 GlobalDeclarationInstantiation step 5: reject root lexical declarations colliding
        // with restricted (non-configurable) global properties (`undefined`, `NaN`, `Infinity`).
        for (name, &sym) in self.analysis.scoping.get_bindings(root_scope) {
            let flags = self.analysis.scoping.symbol_flags(sym);
            let is_lex = !flags.is_function_scoped_declaration() && !flags.is_function();
            if is_lex && matches!(name.as_str(), "undefined" | "NaN" | "Infinity") {
                self.throw_error(
                    "SyntaxError",
                    &format!("Identifier '{name}' has already been declared"),
                )?;
                return Ok(());
            }
        }
        let mut names: Vec<String> = self
            .analysis
            .scoping
            .get_bindings(root_scope)
            .iter()
            .filter_map(|(name, &sym)| {
                let flags = self.analysis.scoping.symbol_flags(sym);
                if !self.analysis.owners.contains_key(&sym)
                    && flags.is_function_scoped_declaration()
                    && !flags.is_function()
                {
                    Some(name.to_string())
                } else {
                    None
                }
            })
            .collect();
        names.sort();
        if names.is_empty() {
            return Ok(());
        }
        let mark = self.mark();
        let g = self.alloc()?;
        let k = self.alloc()?;
        let has = self.alloc()?;
        let undef = self.alloc()?;
        self.emit(Opcode::LoadGlobal, &[g]);
        self.emit(Opcode::LoadUndef, &[undef]);
        let needs_non_cfg_global = names.iter().any(|n| n == "__proto__")
            || self.analysis.has_delete
            || self.analysis.atoms.iter().any(|s| {
                matches!(
                    s.as_str(),
                    "getOwnPropertyDescriptor"
                        | "getOwnPropertyDescriptors"
                        | "defineProperty"
                        | "defineProperties"
                )
            });
        if needs_non_cfg_global {
            let obj_c = self.alloc()?;
            let has_own = self.alloc()?;
            self.get_global(obj_c, "Object")?;
            self.get_id(has_own, obj_c, "hasOwn")?;
            for name in names {
                let skip = self.ir.label();
                self.string(k, &name);
                self.call_registers(has, has_own, Some(obj_c), &[g, k])?;
                self.ir.branch(Opcode::JTrue, &[has], skip);
                self.define_class_prop_cfg(g, k, "value", undef, true, false, Some(true))?;
                self.ir.bind(skip);
            }
        } else {
            for name in names {
                let skip = self.ir.label();
                self.string(k, &name);
                self.emit(Opcode::In, &[has, k, g]);
                self.ir.branch(Opcode::JTrue, &[has], skip);
                self.put_global(undef, &name)?;
                self.ir.bind(skip);
            }
        }
        self.release(mark);
        Ok(())
    }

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
            let sym = binding.symbol_id.get();
            let is_global_func = !self.analysis.is_module
                && self.id == 0
                && (binding.name.as_str() == "__proto__"
                    || self.analysis.has_delete
                    || self.analysis.atoms.iter().any(|s| {
                        matches!(
                            s.as_str(),
                            "getOwnPropertyDescriptor"
                                | "getOwnPropertyDescriptors"
                                | "defineProperty"
                                | "defineProperties"
                        )
                    }))
                && sym.is_none_or(|s| !self.analysis.owners.contains_key(&s));
            if is_global_func {
                let mark = self.mark();
                let g = self.alloc()?;
                let k = self.alloc()?;
                let obj_c = self.alloc()?;
                let has_own = self.alloc()?;
                let has = self.alloc()?;
                let exists = self.ir.label();
                let done = self.ir.label();
                self.emit(Opcode::LoadGlobal, &[g]);
                self.string(k, binding.name.as_str());
                self.get_global(obj_c, "Object")?;
                self.get_id(has_own, obj_c, "hasOwn")?;
                self.call_registers(has, has_own, Some(obj_c), &[g, k])?;
                self.ir.branch(Opcode::JTrue, &[has], exists);
                self.define_class_prop_cfg(g, k, "value", value, true, false, Some(true))?;
                self.ir.jump(done);
                self.ir.bind(exists);
                self.put_global(value, binding.name.as_str())?;
                self.ir.bind(done);
                self.release(mark);
            } else {
                self.init_binding(sym, binding.name.as_str(), value)?;
            }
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
                    let raw = self.expr(e)?;
                    if self
                        .resumable
                        .as_ref()
                        .is_some_and(|res| res.kind == crate::scope::ResumableKind::AsyncGenerator)
                    {
                        let awaited = self.alloc()?;
                        self.emit_suspend_reg_mode(raw, awaited, r.span.start, true)?;
                        awaited
                    } else {
                        raw
                    }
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
        self.statements_with_type_shadows(&block.body)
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
                    } else if let Some(epi) = &self.return_epilogue {
                        let (reg, lbl) = (epi.reg, epi.label);
                        self.mov(reg, value.unwrap());
                        self.ir.jump(lbl);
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
        let mut int_cases: Option<Vec<(i32, Label)>> =
            if disc_slot.is_none() && statement.cases.len() >= 6 {
                Some(Vec::with_capacity(statement.cases.len()))
            } else {
                None
            };
        if let Some(ref mut ic) = int_cases {
            let mut seen = std::collections::HashSet::with_capacity(statement.cases.len());
            for (case, &label) in statement.cases.iter().zip(&labels) {
                if let Some(test) = &case.test {
                    if let Some(n) = opt::numeric_constant(test, self.boundary.is_some())
                        && n.is_finite()
                        && n.fract() == 0.0
                        && n >= (i32::MIN as f64)
                        && n <= (i32::MAX as f64)
                    {
                        let iv = n as i32; // normalizes -0.0 to 0, matching ES2024 `===`
                        if seen.insert(iv) {
                            ic.push((iv, label));
                        }
                    } else {
                        int_cases = None;
                        break;
                    }
                } else {
                    default = label;
                }
            }
        }
        if let Some(mut sorted) = int_cases
            && sorted.len() >= 6
        {
            sorted.sort_by_key(|&(v, _)| v);
            // Sound ES2024 guard: non-numbers and NaN jump straight to `default` without
            // invoking `ToPrimitive`/`valueOf` or matching numeric coercions like `"5"`.
            let ty = self.alloc()?;
            let num_s = self.alloc()?;
            self.emit(Opcode::TypeOf, &[ty, discriminant]);
            self.string(num_s, "number");
            self.ir.branch(Opcode::JStrictNeq, &[ty, num_s], default);
            self.ir.branch(Opcode::JStrictNeq, &[discriminant, discriminant], default);
            self.release(mark);
            self.emit_switch_bsearch(discriminant, &sorted, default, mark)?;
        } else {
            default = end;
            for (case, &label) in statement.cases.iter().zip(&labels) {
                if let Some(test) = &case.test {
                    let disc = if let Some(slot) = disc_slot {
                        let r = self.alloc()?;
                        self.load_spill(r, slot)?;
                        r
                    } else {
                        discriminant
                    };
                    if let Some(imm) = crate::loops::i8_const_expr(test) {
                        self.ir.branch(Opcode::JStrictEqI8, &[disc, imm as u8], label);
                    } else {
                        let test = self.expr(test)?;
                        self.ir.branch(Opcode::JStrictEq, &[disc, test], label);
                    }
                    self.release(mark);
                } else {
                    default = label;
                }
            }
            self.ir.jump(default);
        }
        self.release_spill(spill_mark);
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
            self.statements_with_type_shadows(&case.consequent)?;
        }
        self.controls.pop();
        self.ir.bind(end);
        Ok(())
    }

    fn emit_switch_bsearch(
        &mut self,
        disc: u8,
        cases: &[(i32, Label)],
        default: Label,
        mark: u16,
    ) -> Result<()> {
        if cases.len() <= 3 {
            for &(val, lbl) in cases {
                if let Ok(imm) = i8::try_from(val) {
                    self.ir.branch(Opcode::JStrictEqI8, &[disc, imm as u8], lbl);
                } else {
                    let c = self.alloc()?;
                    self.number(c, val as f64)?;
                    self.ir.branch(Opcode::JStrictEq, &[disc, c], lbl);
                }
                self.release(mark);
            }
            self.ir.jump(default);
            return Ok(());
        }
        let mid = cases.len() / 2;
        let (mid_val, mid_lbl) = cases[mid];
        let pivot = self.alloc()?;
        self.number(pivot, mid_val as f64)?;
        self.ir.branch(Opcode::JStrictEq, &[disc, pivot], mid_lbl);
        let left_lbl = self.ir.label();
        self.ir.branch(Opcode::JLessN, &[disc, pivot], left_lbl);
        self.release(mark);
        self.emit_switch_bsearch(disc, &cases[mid + 1..], default, mark)?;
        self.ir.bind(left_lbl);
        self.emit_switch_bsearch(disc, &cases[..mid], default, mark)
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
            self.statements_with_type_shadows(&handler.body.body)?;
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
        if statement.r#await {
            return self.for_await(statement);
        }
        let spill_mark = self.spill_mark();
        let mark = self.mark();
        if let Some(scope) = statement.scope_id.get() {
            self.enter_scope(scope)?;
        }
        let iterable = self.expr(&statement.right)?;
        let (fast_arr, iterator, next, done) = if !self.is_resumable() {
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
            (Some((is_fast, idx, one)), iterator, next, done)
        } else {
            let (iterator, next, done) = self.open_iterator(iterable)?;
            (None, iterator, next, done)
        };
        let spilled_iter = if self.is_resumable() {
            Some((
                self.spill(iterator)?,
                self.spill(next)?,
                self.spill(done)?,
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
            if let Some((_, _, done_s)) = spilled_iter {
                self.store_spill(done_s, t_flag)?;
            } else {
                self.mov(done, t_flag);
            }
            let (cur_iter, cur_next) = if let Some((iter_s, next_s, _)) = spilled_iter {
                let i = self.alloc()?;
                let n = self.alloc()?;
                self.load_spill(i, iter_s)?;
                self.load_spill(n, next_s)?;
                (i, n)
            } else {
                (iterator, next)
            };
            let result = self.alloc()?;
            self.call_registers(result, cur_next, Some(cur_iter), &[])?;
            self.require_object(result, "Iterator result is not an object")?;
            let is_done = self.alloc()?;
            self.get_id(is_done, result, "done")?;
            self.ir.branch(Opcode::JTrue, &[is_done], normal);
            self.get_id(value, result, "value")?;

            // From here on, iterator is open; abrupt exit in binding or body must close it.
            let f_flag = self.alloc()?;
            self.emit(Opcode::LoadFalse, &[f_flag]);
            if let Some((_, _, done_s)) = spilled_iter {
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
        let (close_iter, close_done) = if let Some((iter_s, _, done_s)) = spilled_iter {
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
        self.iterator_close(close_iter, close_done, false)?;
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

        // Throw completion: close suppressing close errors, then rethrow original exception.
        self.ir.bind(on_throw);
        self.iterator_close(close_iter, close_done, true)?;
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
        self.call_builtin(keys, 568, &[object])?;
        Ok(keys)
    }

    pub(crate) fn emit_import_expr(&mut self, ie: &ImportExpression<'a>, dst: u8) -> Result<()> {
        if let Some(&target_mod_id) = self.analysis.module_dynamic_imports.get(&ie.span.start) {
            let mark = self.mark();
            let mods = self.synth_reg(SynthId::ModulesArray)?;
            let fn_idx = self.alloc()?;
            self.number(fn_idx, (self.analysis.num_modules + 1) as f64)?;
            let loader = self.alloc()?;
            self.emit(Opcode::GetByVal, &[loader, mods, fn_idx]);
            let id_reg = self.alloc()?;
            self.number(id_reg, target_mod_id as f64)?;
            self.emit(Opcode::Call1, &[dst, loader, id_reg]);
            self.release(mark);
            return Ok(());
        }
        // Non-literal or unbundled dynamic import(expr): evaluate specifier inside try/catch,
        // then reject with TypeError per capability-safe mode.
        let mark = self.mark();
        let try_start = self.ir.label();
        let try_end = self.ir.label();
        let catch_lbl = self.ir.label();
        let err_reg = self.alloc()?;

        self.ir.bind(try_start);
        let spec_reg = self.alloc()?;
        self.expr_into(&ie.source, spec_reg)?;
        self.throw_error(
            "TypeError",
            "dynamic runtime module loading is disabled in capability-safe mode",
        )?;
        self.ir.bind(try_end);

        self.ir.bind(catch_lbl);
        let p_ctor = self.alloc()?;
        self.get_global(p_ctor, "Promise")?;
        let rej_fn = self.alloc()?;
        self.get_id(rej_fn, p_ctor, "reject")?;
        self.call_registers(dst, rej_fn, Some(p_ctor), &[err_reg])?;
        self.ir.handler(try_start, try_end, catch_lbl, err_reg);
        self.release(mark);
        Ok(())
    }

    pub(crate) fn emit_module_export_defs(&mut self) -> Result<()> {
        if self.analysis.is_cjs {
            return Ok(());
        }
        let mark = self.mark();
        let mods = self.synth_reg(SynthId::ModulesArray)?;
        let idx = self.alloc()?;
        self.number(idx, self.analysis.module_id as f64)?;
        let ns = self.alloc()?;
        self.emit(Opcode::GetByVal, &[ns, mods, idx]);

        let exports = self.analysis.module_exports.clone();
        let item_mark = self.mark();
        for (exp, getter_fn) in exports {
            let exported_name = match &exp {
                ModuleExport::Local { exported_name, .. } => exported_name.as_str(),
                ModuleExport::DefaultExpr => "default",
                ModuleExport::Indirect { exported_name, .. } => exported_name.as_str(),
                ModuleExport::Namespace { exported_name, .. } => exported_name.as_str(),
                ModuleExport::CjsDefault { exported_name, .. } => exported_name.as_str(),
                ModuleExport::CjsNamed { exported_name, .. } => exported_name.as_str(),
            };
            let key = self.alloc()?;
            self.string(key, exported_name);
            let getter = self.alloc()?;
            self.closure(getter, getter_fn)?;
            let desc = self.alloc()?;
            self.emit(Opcode::NewObject, &[desc, 2]);
            let t = self.alloc()?;
            self.emit(Opcode::LoadTrue, &[t]);
            self.put_id(desc, "enumerable", t)?;
            self.put_id(desc, "get", getter)?;
            let ign = self.alloc()?;
            self.call_builtin(ign, crate::class::BUILTIN_OBJECT_DEFINE_PROP, &[ns, key, desc])?;
            self.release(item_mark);
        }
        // Freeze the ES module namespace exotic object so no importer can mutate or extend it
        // (e.g. planting a `.then` property for cross-package thenable hijacking). Live getter
        // accessors continue reading current bindings after freeze.
        let ign = self.alloc()?;
        self.call_builtin(ign, crate::class::BUILTIN_OBJECT_FREEZE, &[ns])?;
        self.release(mark);
        Ok(())
    }

    /// Transitively freeze all exported values (including class constructors, `.prototype`
    /// objects, methods, and nested exported records) after an ES module body finishes under
    /// `PackagePolicy::strict()`.
    pub(crate) fn emit_harden_module_exports(&mut self) -> Result<()> {
        if !self.analysis.is_module || !self.analysis.freeze_cjs_exports {
            return Ok(());
        }
        let mark = self.mark();
        let mods = self.synth_reg(SynthId::ModulesArray)?;
        let mod_idx = self.alloc()?;
        self.number(mod_idx, self.analysis.module_id as f64)?;
        let ns = self.alloc()?;
        self.emit(Opcode::GetByVal, &[ns, mods, mod_idx]);
        let ign = self.alloc()?;
        self.call_builtin(ign, crate::class::BUILTIN_HARDEN_EXPORT_GRAPH, &[ns])?;
        self.release(mark);
        Ok(())
    }

    pub(crate) fn compile_module_export_getter(&mut self, idx: u16) -> Result<()> {
        let exp = self.analysis.module_exports[idx as usize].0.clone();
        let dst = self.alloc()?;
        match exp {
            ModuleExport::Local { symbol, .. } => {
                let name = self.analysis.scoping.symbol_name(symbol).to_string();
                self.load_binding(dst, Some(symbol), &name)?;
            }
            ModuleExport::DefaultExpr => {
                self.load_synth(dst, SynthId::ModuleDefault)?;
            }
            ModuleExport::Indirect {
                dep_mod,
                remote_name,
                ..
            } => {
                let mods = self.synth_reg(SynthId::ModulesArray)?;
                let i = self.alloc()?;
                self.number(i, dep_mod as f64)?;
                let ns = self.alloc()?;
                self.emit(Opcode::GetByVal, &[ns, mods, i]);
                self.get_id(dst, ns, &remote_name)?;
            }
            ModuleExport::Namespace { dep_mod, .. } => {
                let mods = self.synth_reg(SynthId::ModulesArray)?;
                let i = self.alloc()?;
                self.number(i, dep_mod as f64)?;
                self.emit(Opcode::GetByVal, &[dst, mods, i]);
            }
            ModuleExport::CjsDefault { dep_mod, .. } | ModuleExport::CjsNamed { dep_mod, .. } => {
                let mods = self.synth_reg(SynthId::ModulesArray)?;
                let ci = self.alloc()?;
                self.number(ci, (self.analysis.num_modules + 2) as f64)?;
                let cjs_arr = self.alloc()?;
                self.emit(Opcode::GetByVal, &[cjs_arr, mods, ci]);
                let i = self.alloc()?;
                self.number(i, dep_mod as f64)?;
                let mod_obj = self.alloc()?;
                self.emit(Opcode::GetByVal, &[mod_obj, cjs_arr, i]);
                if let ModuleExport::CjsNamed { prop_name, .. } = exp {
                    let exports = self.alloc()?;
                    self.get_id(exports, mod_obj, "exports")?;
                    self.get_id(dst, exports, &prop_name)?;
                } else {
                    self.get_id(dst, mod_obj, "exports")?;
                }
            }
        }
        self.emit(Opcode::Ret, &[dst]);
        Ok(())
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
