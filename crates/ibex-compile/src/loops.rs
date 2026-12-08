//! Branch fusion and counted loops, including proven invariant array lengths.
//!
//! @ref LLP 0001#35-typescript-frontend-and-aot-compiler-ibex-compile — counted loop specialization

use ibex_bc::Opcode;
use oxc_ast::ast::*;
use oxc_semantic::SymbolId;
use oxc_span::{GetSpan, Span};

use crate::{
    Result,
    ir::Label,
    lower::{Control, Lower},
    opt,
};

impl<'a> Lower<'_, '_, 'a> {
    pub fn push_loop(&mut self, end: Label, step: Label, labels: Vec<String>) {
        let depth = self.finalizers.len();
        self.controls.push(Control {
            labels,
            break_to: end,
            continue_to: Some(step),
            break_finally_depth: depth,
            continue_finally_depth: depth,
            unlabeled_break: true,
        });
    }

    pub fn while_loop(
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
        if opt::static_truthiness(test) == Some(true) {
            self.push_loop(end, top, labels);
            self.ir.bind(top);
            self.stmt(body)?;
            self.ir.jump(top);
            self.ir.bind(end);
            self.controls.pop();
            self.release(mark);
            return Ok(());
        }
        self.push_loop(end, step, labels);
        if !do_first {
            self.ir.jump(step);
        }
        self.ir.bind(top);
        self.stmt(body)?;
        self.ir.bind(step);
        self.branch_condition(test, top, true)?;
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

    fn is_safe_int(n: f64) -> bool {
        n.is_finite() && n.fract() == 0.0 && n.abs() <= 4_503_599_627_370_495.0
    }

    fn has_safe_int_init(&self, statement: &ForStatement<'a>, symbol: SymbolId) -> bool {
        match statement.init.as_ref() {
            Some(ForStatementInit::VariableDeclaration(decl)) => decl.declarations.iter().any(|d| {
                matches!(&d.id, BindingPattern::BindingIdentifier(id) if id.symbol_id.get() == Some(symbol))
                    && d.init
                        .as_ref()
                        .and_then(opt::numeric_constant)
                        .is_some_and(Self::is_safe_int)
            }),
            Some(init) => {
                if let Some(Expression::AssignmentExpression(a)) = init.as_expression()
                    && a.operator.as_str() == "="
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                    && self.analysis.symbol(id) == Some(symbol)
                {
                    opt::numeric_constant(&a.right).is_some_and(Self::is_safe_int)
                } else {
                    false
                }
            }
            None => false,
        }
    }

    fn fusion<'b>(
        &self,
        statement: &'b ForStatement<'a>,
    ) -> Option<(u8, &'b Expression<'a>, bool, Option<f64>)> {
        let Expression::BinaryExpression(test) = statement.test.as_ref()? else {
            return None;
        };
        let is_le = match test.operator.as_str() {
            "<" => false,
            "<=" => true,
            _ => return None,
        };
        let Expression::Identifier(counter) = &test.left else {
            return None;
        };
        let symbol = self.analysis.symbol(counter)?;
        if !self.numbers.contains(&symbol)
            || self.analysis.is_cell(symbol)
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
        if is_le {
            if !self.has_safe_int_init(statement, symbol) {
                return None;
            }
            let n = opt::numeric_constant(&test.right)?;
            if !Self::is_safe_int(n) {
                return None;
            }
            return Some((*self.locals.get(&symbol)?, &test.right, true, Some(n + 1.0)));
        }
        let known_number = opt::is_number(&test.right, self.analysis, &self.numbers);
        if opt::numeric_constant(&test.right).is_none() {
            match &test.right {
                Expression::Identifier(limit) => {
                    let limit = self.analysis.symbol(limit)?;
                    if limit == symbol
                        || !self.locals.contains_key(&limit)
                        || self.analysis.is_cell(limit)
                        || self.writes_within(limit, statement.span)
                    {
                        return None;
                    }
                }
                Expression::StaticMemberExpression(length) if length.property.name == "length" => {
                    let Expression::Identifier(array) = &length.object else {
                        return None;
                    };
                    let array = self.analysis.symbol(array)?;
                    if !self
                        .analysis
                        .facts
                        .stable_length(array, statement.span, self.id)
                    {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        Some((*self.locals.get(&symbol)?, &test.right, known_number, None))
    }

    pub fn for_loop(&mut self, statement: &ForStatement<'a>) -> Result<()> {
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
        if let Some((counter, limit, known_number, inclusive_limit)) = self.fusion(statement)
            && (known_number || Self::is_small_loop_body(&statement.body))
        {
            let mut hoisted = None;
            if let Expression::StaticMemberExpression(length) = limit
                && let Expression::Identifier(array) = &length.object
                && let Some(symbol) = self.analysis.symbol(array)
                && !self.locals.contains_key(&symbol)
                && !self.bindings.contains_key(&symbol)
                && (!self.analysis.owners.contains_key(&symbol)
                    || self.analysis.writes.get(&symbol).is_none_or(|w| w.is_empty()))
            {
                let reg = self.expr(&length.object)?;
                hoisted = Some((symbol, self.bindings.insert(symbol, reg)));
            }
            let limit_reg = if let Some(lim_plus_one) = inclusive_limit {
                let r = self.alloc()?;
                self.number(r, lim_plus_one)?;
                r
            } else {
                self.expr(limit)?
            };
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
            self.fused_loop(statement, counter, limit_reg, limit, end, labels.clone())?;
            if !known_number {
                self.ir.bind(slow);
                self.generic_for(statement, end, labels)?;
            }
            if let Some((symbol, previous)) = hoisted {
                if let Some(reg) = previous {
                    self.bindings.insert(symbol, reg);
                } else {
                    self.bindings.remove(&symbol);
                }
            }
        } else {
            self.generic_for(statement, end, labels)?;
        }
        self.ir.bind(end);
        self.release(mark);
        Ok(())
    }

    /// Only duplicate a `!known_number` `for`-loop body (`fused_loop` + `generic_for` fallback)
    /// when the body is compact enough that bytecode bloat stays negligible.
    fn is_small_loop_body(body: &Statement<'_>) -> bool {
        fn count_stmts(s: &Statement<'_>, budget: &mut usize) -> bool {
            if *budget == 0 {
                return false;
            }
            match s {
                Statement::EmptyStatement(_) => true,
                Statement::BlockStatement(b) => b.body.iter().all(|st| count_stmts(st, budget)),
                Statement::IfStatement(i) => {
                    *budget -= 1;
                    count_stmts(&i.consequent, budget)
                        && i.alternate.as_ref().is_none_or(|a| count_stmts(a, budget))
                }
                Statement::ForStatement(_)
                | Statement::ForInStatement(_)
                | Statement::ForOfStatement(_)
                | Statement::WhileStatement(_)
                | Statement::DoWhileStatement(_)
                | Statement::SwitchStatement(_)
                | Statement::TryStatement(_)
                | Statement::ClassDeclaration(_)
                | Statement::FunctionDeclaration(_) => false,
                _ => {
                    *budget -= 1;
                    true
                }
            }
        }
        let mut budget = 10;
        count_stmts(body, &mut budget)
    }

    fn collect_const_globals(&self, statement: &Statement<'a>) -> Vec<(SymbolId, String)> {
        let mut out: Vec<(SymbolId, String)> = Vec::new();
        if self.id == 0 || self.analysis.facts.dynamic_globals {
            return out;
        }
        let span = statement.span();
        for (symbol, name) in &self.analysis.root_const_globals {
            if out.len() >= 4 {
                break;
            }
            if self.locals.contains_key(symbol) || self.bindings.contains_key(symbol) {
                continue;
            }
            let used_in_body = self.analysis.all_refs.get(symbol).is_some_and(|refs| {
                refs.iter()
                    .any(|r| r.start >= span.start && r.end <= span.end)
            });
            if used_in_body {
                out.push((*symbol, name.clone()));
            }
        }
        out
    }

    // @ref LLP 0019.000#2-settled-design-post-5-seat-panel — hoist unmutated const captured cells
    fn collect_const_cells(&self, statement: &Statement<'a>) -> Vec<(SymbolId, String)> {
        let mut out: Vec<(SymbolId, String)> = Vec::new();
        let uvs = &self.analysis.upvalues[self.id as usize];
        if self.next_reg >= 200 || uvs.is_empty() {
            return out;
        }
        let span = statement.span();
        let mut candidates: Vec<SymbolId> = uvs.clone();
        candidates.sort_by_key(|s| self.analysis.scoping.symbol_span(*s).start);
        for sym in candidates {
            if out.len() >= 4 {
                break;
            }
            if self.locals.contains_key(&sym)
                || self.bindings.contains_key(&sym)
                || self.frame_spill.binding_slot(sym).is_some()
                || self.analysis.resumable_boxed_lets.contains(&sym)
                || !self.analysis.is_cell(sym)
                || self.is_array_boxed(sym)
                || !self.analysis.scoping.symbol_flags(sym).is_const_variable()
                || self.analysis.owners.get(&sym) == Some(&self.id)
                || !self.analysis.writes.get(&sym).is_none_or(|w| w.is_empty())
            {
                continue;
            }
            let used_in_body = self.analysis.all_refs.get(&sym).is_some_and(|refs| {
                refs.iter()
                    .any(|r| r.start >= span.start && r.end <= span.end)
            });
            if !used_in_body {
                continue;
            }
            if !self.analysis.needs_tdz(sym) || self.stmt_unconditionally_reads_first(statement, sym)
            {
                let name = self.analysis.scoping.symbol_name(sym).to_string();
                out.push((sym, name));
            }
        }
        out
    }

    /// Returns `true` iff `target` is guaranteed to be read unconditionally before any branch,
    /// call, throw, or side effect when executing `stmt` (preserving exact TDZ error ordering).
    fn stmt_unconditionally_reads_first(&self, stmt: &Statement<'a>, target: SymbolId) -> bool {
        match stmt {
            Statement::BlockStatement(b) => b
                .body
                .first()
                .is_some_and(|s| self.stmt_unconditionally_reads_first(s, target)),
            Statement::ExpressionStatement(e) => {
                self.expr_unconditionally_reads_first(&e.expression, target) == Some(true)
            }
            Statement::VariableDeclaration(d) => d
                .declarations
                .first()
                .and_then(|decl| decl.init.as_ref())
                .is_some_and(|init| self.expr_unconditionally_reads_first(init, target) == Some(true)),
            _ => false,
        }
    }

    /// Three-valued pure left-to-right evaluator:
    /// - `Some(true)`: `target` is unconditionally read before any side effect / throw.
    /// - `Some(false)`: expression completed with zero side effects / throws and did not read `target`.
    /// - `None`: reached a branch, call, member access, or potentially-throwing op first.
    fn expr_unconditionally_reads_first(
        &self,
        expr: &Expression<'a>,
        target: SymbolId,
    ) -> Option<bool> {
        match expr.without_parentheses() {
            Expression::NumericLiteral(_)
            | Expression::BooleanLiteral(_)
            | Expression::NullLiteral(_)
            | Expression::StringLiteral(_) => Some(false),
            Expression::Identifier(id) => {
                let sym = self.analysis.symbol(id)?;
                if sym == target {
                    return Some(true);
                }
                if (self.locals.contains_key(&sym) || self.bindings.contains_key(&sym))
                    && !self.analysis.needs_tdz(sym)
                {
                    Some(false)
                } else {
                    None
                }
            }
            Expression::AssignmentExpression(a) => {
                match &a.left {
                    AssignmentTarget::AssignmentTargetIdentifier(id) => {
                        let sym = self.analysis.symbol(id)?;
                        if !(self.locals.contains_key(&sym) || self.bindings.contains_key(&sym))
                            || self.analysis.needs_tdz(sym)
                        {
                            return None;
                        }
                        self.expr_unconditionally_reads_first(&a.right, target)
                    }
                    _ => None,
                }
            }
            Expression::CallExpression(c) => {
                if self.expr_unconditionally_reads_first(&c.callee, target)? {
                    return Some(true);
                }
                for arg in &c.arguments {
                    let arg_e = arg.as_expression()?;
                    if self.expr_unconditionally_reads_first(arg_e, target)? {
                        return Some(true);
                    }
                }
                None
            }
            Expression::StaticMemberExpression(m) => {
                if self.expr_unconditionally_reads_first(&m.object, target)? {
                    return Some(true);
                }
                None
            }
            Expression::ComputedMemberExpression(m) => {
                if self.expr_unconditionally_reads_first(&m.object, target)? {
                    return Some(true);
                }
                if self.expr_unconditionally_reads_first(&m.expression, target)? {
                    return Some(true);
                }
                None
            }
            Expression::BinaryExpression(b) => {
                if self.expr_unconditionally_reads_first(&b.left, target)? {
                    return Some(true);
                }
                if self.expr_unconditionally_reads_first(&b.right, target)? {
                    return Some(true);
                }
                // After both operands evaluate, the binary op itself (e.g. ToPrimitive) may throw.
                None
            }
            Expression::UnaryExpression(u) if u.operator.as_str() != "delete" => {
                if self.expr_unconditionally_reads_first(&u.argument, target)? {
                    return Some(true);
                }
                None
            }
            _ => None,
        }
    }

    fn is_unrollable_pure_expr(&self, expr: &Expression<'a>) -> bool {
        match expr {
            Expression::NumericLiteral(_) => true,
            Expression::ParenthesizedExpression(p) => self.is_unrollable_pure_expr(&p.expression),
            Expression::Identifier(id) => self.analysis.symbol(id).is_some_and(|s| {
                (self.locals.contains_key(&s) || self.bindings.contains_key(&s))
                    && !self.analysis.is_cell(s)
            }),
            Expression::UnaryExpression(u) => {
                matches!(u.operator.as_str(), "-" | "~" | "+")
                    && self.is_unrollable_pure_expr(&u.argument)
            }
            Expression::BinaryExpression(b) => {
                matches!(
                    b.operator.as_str(),
                    "+" | "-" | "*" | "&" | "|" | "^" | "<<" | ">>" | ">>>"
                ) && self.is_unrollable_pure_expr(&b.left)
                    && self.is_unrollable_pure_expr(&b.right)
            }
            Expression::ComputedMemberExpression(m) => {
                let Expression::Identifier(obj) = &m.object else {
                    return false;
                };
                self.analysis.symbol(obj).is_some_and(|s| {
                    (self.locals.contains_key(&s) || self.bindings.contains_key(&s))
                        && !self.analysis.is_cell(s)
                }) && self.is_unrollable_pure_expr(&m.expression)
            }
            _ => false,
        }
    }

    fn can_unroll_4x(&self, statement: &ForStatement<'a>, limit_expr: &Expression<'a>) -> bool {
        let bounded = match limit_expr {
            Expression::StaticMemberExpression(m) if m.property.name == "length" => true,
            _ => opt::numeric_constant(limit_expr)
                .is_some_and(|n| n.fract() == 0.0 && (0.0..=1_000_000_000.0).contains(&n)),
        };
        if !bounded {
            return false;
        }
        // Must have no loop-header captured cells to clone.
        if let Some(ForStatementInit::VariableDeclaration(d)) = &statement.init
            && d.declarations.iter().any(|decl| {
                matches!(&decl.id, BindingPattern::BindingIdentifier(id) if id.symbol_id.get().is_some_and(|s| self.analysis.is_cell(s)))
            })
        {
            return false;
        }
        let Expression::BinaryExpression(test) = statement.test.as_ref().unwrap() else {
            return false;
        };
        let Expression::Identifier(counter_id) = &test.left else {
            return false;
        };
        let Some(counter_sym) = self.analysis.symbol(counter_id) else {
            return false;
        };
        let single_stmt = match &statement.body {
            Statement::BlockStatement(b) if b.body.len() == 1 => &b.body[0],
            other => other,
        };
        let Statement::ExpressionStatement(es) = single_stmt else {
            return false;
        };
        let Expression::AssignmentExpression(assign) = &es.expression else {
            return false;
        };
        if assign.operator.as_str() != "+=" {
            return false;
        }
        let AssignmentTarget::AssignmentTargetIdentifier(lhs) = &assign.left else {
            return false;
        };
        let Some(lhs_sym) = self.analysis.symbol(lhs) else {
            return false;
        };
        if lhs_sym == counter_sym
            || !self.locals.contains_key(&lhs_sym)
            || self.analysis.is_cell(lhs_sym)
            || !self.numbers.contains(&lhs_sym)
        {
            return false;
        }
        self.is_unrollable_pure_expr(&assign.right)
    }

    fn fused_loop(
        &mut self,
        statement: &ForStatement<'a>,
        counter: u8,
        limit: u8,
        limit_expr: &Expression<'a>,
        end: Label,
        labels: Vec<String>,
    ) -> Result<()> {
        let preheader = self.ir.label();
        let body = self.ir.label();
        let step = self.ir.label();
        let hoist_globals = self.collect_const_globals(&statement.body);
        let hoist_cells = self.collect_const_cells(&statement.body);
        let unroll4 = labels.is_empty() && self.can_unroll_4x(statement, limit_expr);
        let has_preheader = !hoist_globals.is_empty() || !hoist_cells.is_empty() || unroll4;
        self.ir.branch(
            Opcode::JLessN,
            &[counter, limit],
            if has_preheader { preheader } else { body },
        );
        self.ir.jump(end);
        let mark = self.mark();
        let mut saved_bindings = Vec::with_capacity(hoist_globals.len() + hoist_cells.len());
        if has_preheader {
            self.ir.bind(preheader);
            for (symbol, name) in hoist_globals {
                let reg = self.alloc()?;
                self.get_global(reg, &name)?;
                saved_bindings.push((symbol, self.bindings.insert(symbol, reg)));
            }
            for (symbol, name) in hoist_cells {
                let reg = self.alloc()?;
                self.load_binding(reg, Some(symbol), &name)?;
                saved_bindings.push((symbol, self.bindings.insert(symbol, reg)));
            }
        }
        if unroll4 {
            let body4 = self.ir.label();
            let tail_check = self.ir.label();
            let limit4 = self.alloc()?;
            self.emit(Opcode::AddI8N, &[limit4, limit, (-3i8) as u8]);
            self.ir.branch(Opcode::JLessN, &[counter, limit4], body4);
            self.ir.jump(tail_check);
            self.ir.bind(body4);
            self.push_loop(end, step, Vec::new());
            self.stmt(&statement.body)?;
            self.emit(Opcode::AddI8N, &[counter, counter, 1]);
            self.stmt(&statement.body)?;
            self.emit(Opcode::AddI8N, &[counter, counter, 1]);
            self.stmt(&statement.body)?;
            self.emit(Opcode::AddI8N, &[counter, counter, 1]);
            self.stmt(&statement.body)?;
            self.ir
                .branch(Opcode::IncAndJLessN, &[counter, limit4], body4);
            self.controls.pop();
            self.ir.bind(tail_check);
            self.ir.branch(Opcode::JLessN, &[counter, limit], body);
            self.ir.jump(end);
        }
        self.ir.bind(body);
        self.push_loop(end, step, labels);
        self.stmt(&statement.body)?;
        self.ir.bind(step);
        // Other header bindings may still need fresh cells even when the counter
        // itself is unboxed (for example `let i = 0, j = 0` with captured j).
        self.clone_loop_cells(statement)?;
        self.ir
            .branch(Opcode::IncAndJLessN, &[counter, limit], body);
        self.ir.jump(end);
        self.controls.pop();
        for (symbol, prev) in saved_bindings.into_iter().rev() {
            if let Some(reg) = prev {
                self.bindings.insert(symbol, reg);
            } else {
                self.bindings.remove(&symbol);
            }
        }
        self.release(mark);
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
        if let Some(truthy) = opt::static_truthiness(condition) {
            self.ir.jump(if truthy { yes } else { no });
            return Ok(());
        }
        self.branch_condition(condition, yes, true)?;
        self.ir.jump(no);
        Ok(())
    }

    pub fn branch_condition(
        &mut self,
        condition: &Expression<'a>,
        target: Label,
        when_true: bool,
    ) -> Result<()> {
        let condition = condition.without_parentheses();
        if let Some(truthy) = opt::static_truthiness(condition) {
            if truthy == when_true {
                self.ir.jump(target);
            }
            return Ok(());
        }
        if let Expression::UnaryExpression(e) = condition
            && e.operator.as_str() == "!"
        {
            return self.branch_condition(&e.argument, target, !when_true);
        }
        if let Expression::LogicalExpression(e) = condition {
            let op = e.operator.as_str();
            if matches!(op, "&&" | "||") {
                let mark = self.mark();
                if (op == "&&") == when_true {
                    let skip = self.ir.label();
                    self.branch_condition(&e.left, skip, !when_true)?;
                    self.release(mark);
                    self.branch_condition(&e.right, target, when_true)?;
                    self.ir.bind(skip);
                } else {
                    self.branch_condition(&e.left, target, when_true)?;
                    self.release(mark);
                    self.branch_condition(&e.right, target, when_true)?;
                }
                return Ok(());
            }
        }
        if let Expression::BinaryExpression(test) = condition {
            let numeric = opt::is_number(&test.left, self.analysis, &self.numbers)
                && opt::is_number(&test.right, self.analysis, &self.numbers);
            let opcode = match test.operator.as_str() {
                "<" => Some(if numeric {
                    Opcode::JLessN
                } else {
                    Opcode::JLess
                }),
                "<=" if numeric => Some(Opcode::JLeN),
                ">" if numeric => Some(Opcode::JLessN),
                ">=" if numeric => Some(Opcode::JLeN),
                "===" => Some(if when_true {
                    Opcode::JStrictEq
                } else {
                    Opcode::JStrictNeq
                }),
                "!==" => Some(if when_true {
                    Opcode::JStrictNeq
                } else {
                    Opcode::JStrictEq
                }),
                _ => None,
            };
            if let Some(opcode) = opcode {
                let a = self.expr(&test.left)?;
                let b = self.expr(&test.right)?;
                let regs = if matches!(test.operator.as_str(), ">" | ">=") {
                    [b, a]
                } else {
                    [a, b]
                };
                if when_true || matches!(test.operator.as_str(), "===" | "!==") {
                    self.ir.branch(opcode, &regs, target);
                } else {
                    // Reversing < to >= would change NaN behavior. Branch around the
                    // false edge instead; operand evaluation order stays left to right.
                    let skip = self.ir.label();
                    self.ir.branch(opcode, &regs, skip);
                    self.ir.jump(target);
                    self.ir.bind(skip);
                }
                return Ok(());
            }
        }
        let value = self.expr(condition)?;
        self.ir.branch(
            if when_true {
                Opcode::JTrue
            } else {
                Opcode::JFalse
            },
            &[value],
            target,
        );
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
                if self.analysis.is_cell(symbol) && self.locals.contains_key(&symbol) {
                    let cell = self.cell(symbol)?;
                    let boxed = self.is_array_boxed(symbol);
                    let value = self.alloc()?;
                    self.emit_cell_load(value, cell, boxed)?;
                    self.emit_cell_new(cell, value, boxed)?;
                    self.release(mark);
                } else if self.analysis.is_cell(symbol)
                    && let Some(&slot) = self.frame_spill.locals.get(&symbol)
                {
                    self.clone_loop_cell_spilled(symbol, slot)?;
                } else if self.is_resumable()
                    && self.analysis.resumable_boxed_lets.contains(&symbol)
                {
                    let cell = self.load_cell_or_spilled(symbol)?;
                    let boxed = self.is_array_boxed(symbol);
                    let old_box = self.alloc()?;
                    let zero = self.alloc()?;
                    let value = self.alloc()?;
                    let new_box = self.alloc()?;
                    self.emit_cell_load(old_box, cell, boxed)?;
                    self.emit(Opcode::LoadZero, &[zero]);
                    self.emit(Opcode::GetByVal, &[value, old_box, zero]);
                    self.emit_u16(Opcode::NewArray, new_box, 1);
                    self.emit(Opcode::PutByVal, &[new_box, zero, value]);
                    self.emit_cell_store(cell, new_box, boxed)?;
                    self.release(mark);
                }
            }
        }
        Ok(())
    }
}
