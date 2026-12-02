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
        self.controls.push(Control {
            labels,
            break_to: end,
            continue_to: Some(step),
            finally_depth: self.finalizers.len(),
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
        Some((*self.locals.get(&symbol)?, &test.right, known_number))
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
        if let Some((counter, limit, known_number)) = self.fusion(statement) {
            let mut hoisted = None;
            if let Expression::StaticMemberExpression(length) = limit
                && let Expression::Identifier(array) = &length.object
                && let Some(symbol) = self.analysis.symbol(array)
                && !self.locals.contains_key(&symbol)
                && !self.bindings.contains_key(&symbol)
                && !self.analysis.owners.contains_key(&symbol)
            {
                let reg = self.expr(&length.object)?;
                hoisted = Some((symbol, self.bindings.insert(symbol, reg)));
            }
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

    fn collect_const_globals(&self, statement: &Statement<'a>) -> Vec<(SymbolId, String)> {
        let mut out: Vec<(SymbolId, String)> = Vec::new();
        if self.id == 0 || self.analysis.facts.dynamic_globals {
            return out;
        }
        let root_scope = self.analysis.scoping.root_scope_id();
        let span = statement.span();
        for symbol in self.analysis.scoping.symbol_ids() {
            if out.len() >= 4 {
                break;
            }
            if self.analysis.scoping.symbol_scope_id(symbol) != root_scope
                || self.locals.contains_key(&symbol)
                || self.bindings.contains_key(&symbol)
                || self.analysis.owners.contains_key(&symbol)
                || !self.analysis.scoping.symbol_flags(symbol).is_const_variable()
                || self
                    .analysis
                    .writes
                    .get(&symbol)
                    .is_some_and(|w| !w.is_empty())
            {
                continue;
            }
            let used_in_body = self.analysis.all_refs.get(&symbol).is_some_and(|refs| {
                refs.iter()
                    .any(|r| r.start >= span.start && r.end <= span.end)
            });
            if used_in_body {
                out.push((symbol, self.analysis.scoping.symbol_name(symbol).to_string()));
            }
        }
        out
    }

    fn fused_loop(
        &mut self,
        statement: &ForStatement<'a>,
        counter: u8,
        limit: u8,
        end: Label,
        labels: Vec<String>,
    ) -> Result<()> {
        let preheader = self.ir.label();
        let body = self.ir.label();
        let step = self.ir.label();
        let hoist_globals = self.collect_const_globals(&statement.body);
        self.ir.branch(
            Opcode::JLessN,
            &[counter, limit],
            if hoist_globals.is_empty() {
                body
            } else {
                preheader
            },
        );
        self.ir.jump(end);
        let mark = self.mark();
        let mut saved_bindings = Vec::with_capacity(hoist_globals.len());
        if !hoist_globals.is_empty() {
            self.ir.bind(preheader);
            for (symbol, name) in hoist_globals {
                let reg = self.alloc()?;
                self.get_global(reg, &name)?;
                saved_bindings.push((symbol, self.bindings.insert(symbol, reg)));
            }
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
                    let value = self.alloc()?;
                    self.emit(Opcode::LoadCell, &[value, cell]);
                    self.emit(Opcode::NewCell, &[cell, value]);
                    self.release(mark);
                }
            }
        }
        Ok(())
    }
}
