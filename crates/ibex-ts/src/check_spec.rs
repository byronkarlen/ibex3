//! Executable valid-TS specification intrinsic checking (`LLP 0017.005` Milestone 3).
//!
//! Checks `requires`, `ensures`, `invariant`, `decreases`, `assert`, `old`, `result`,
//! `forall(lo, hi, (i) => pred)`, and `exists(lo, hi, (i) => pred)` directly on Oxc AST
//! into pure `TypedIR` nodes — zero separate spec grammar, 100% valid TypeScript.

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx};
use crate::check_expr::err_expr;
use crate::ir::*;
use crate::types::*;

impl Checker {
    /// Check statement-position specification intrinsics:
    /// `requires(cond, label?)`, `ensures(cond, label?)`, `invariant(cond)`,
    /// `decreases(measure)`, `assert(cond, label?)`.
    pub(crate) fn try_check_contract_stmt(
        &mut self,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let Expression::Identifier(id) = &c.callee else {
            return false;
        };
        let kind = match id.name.as_str() {
            "requires" => ContractKind::Requires,
            "ensures" => ContractKind::Ensures,
            "invariant" => ContractKind::Invariant,
            "decreases" => ContractKind::Decreases,
            "assert" => ContractKind::Assert,
            _ => return false,
        };
        let span = c.span.start;
        if c.arguments.is_empty() || c.arguments.len() > 2 {
            self.diags.error(
                "IBX1010",
                span,
                format!("`{}(...)` expects 1 or 2 arguments", id.name),
                "Pass a boolean predicate (or integer measure for `decreases`) and an optional string label.",
                format!("Call `{}(cond)`.", id.name),
            );
            return true;
        }
        let label = if let Some(arg1) = c.arguments.get(1) {
            match arg1.as_expression() {
                Some(Expression::StringLiteral(s)) => Some(s.value.as_str().unwrap_or("").to_owned()),
                _ => {
                    self.diags.error(
                        "IBX1010",
                        arg1.span().start,
                        format!("Optional second argument to `{}` must be a string literal label", id.name),
                        "Contract labels appear verbatim in counterexamples and `.cert.json` obligations.",
                        "Pass a string literal such as `\"non-negative index\"`.",
                    );
                    None
                }
            }
        } else {
            None
        };

        let Some(arg0) = c.arguments[0].as_expression() else {
            return true;
        };
        let prev_in_spec = ctx.in_spec;
        let prev_allow_old = ctx.allow_old_result;
        ctx.in_spec = true;
        ctx.allow_old_result = matches!(kind, ContractKind::Ensures | ContractKind::Invariant);

        let cond = if kind == ContractKind::Decreases {
            let e = self.check_expr(arg0, Some(Ty::I32), ctx);
            if !e.ty.is_int() && e.ty != Ty::Error {
                self.diags.error(
                    "IBX1003",
                    e.span,
                    format!(
                        "`decreases(...)` measure must have integer type (`i32`, `u32`, or `i53`), found `{}`",
                        e.ty.display(&self.types)
                    ),
                    "Termination measures must strictly decrease toward 0 over integers.",
                    "Pass an `i32`, `u32`, or `i53` expression such as `hi - lo` or `buf.length - pos`.",
                );
            }
            e
        } else {
            let e = self.check_expr(arg0, Some(Ty::Bool), ctx);
            self.expect_type(Ty::Bool, e.ty, e.span, id.name.as_str());
            e
        };

        ctx.in_spec = prev_in_spec;
        ctx.allow_old_result = prev_allow_old;

        out.push(Stmt::Contract {
            kind,
            cond,
            label,
            span,
        });
        true
    }

    /// Check expression-position spec intrinsics: `old(expr)`, `result()`,
    /// `forall(lo, hi, (i) => pred)`, and `exists(lo, hi, (i) => pred)`.
    pub(crate) fn try_check_spec_expr(
        &mut self,
        c: &CallExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        let Expression::Identifier(id) = &c.callee else {
            return None;
        };
        let span = c.span.start;
        match id.name.as_str() {
            "old" => {
                if !ctx.allow_old_result {
                    self.diags.error(
                        "IBX1042",
                        span,
                        "`old(...)` is only valid inside `ensures(...)` or `invariant(...)`",
                        "`old(expr)` captures the function entry value of `expr` for postcondition/invariant checks.",
                        "Move `old(...)` inside an `ensures(...)` or loop `invariant(...)` statement.",
                    );
                    return Some(err_expr(span));
                }
                if c.arguments.len() != 1 {
                    self.diags.error(
                        "IBX1010",
                        span,
                        "`old(expr)` expects exactly 1 argument",
                        "Pass the expression whose entry value should be snapshotted.",
                        "Call `old(x)`.",
                    );
                    return Some(err_expr(span));
                }
                let inner = c.arguments[0]
                    .as_expression()
                    .map(|e| self.check_expr(e, expected, ctx))
                    .unwrap_or_else(|| err_expr(span));
                Some(Expr {
                    ty: inner.ty,
                    span,
                    kind: ExprKind::Old(Box::new(inner)),
                })
            }
            "result" => {
                if !ctx.allow_old_result {
                    self.diags.error(
                        "IBX1042",
                        span,
                        "`result()` is only valid inside `ensures(...)`",
                        "`result()` refers to the function's return value in a postcondition.",
                        "Use `result()` inside `ensures(...)`.",
                    );
                    return Some(err_expr(span));
                }
                if !c.arguments.is_empty() {
                    self.diags.error(
                        "IBX1010",
                        span,
                        "`result()` takes no arguments",
                        "`result()` evaluates to the enclosing function's return value.",
                        "Call `result()`.",
                    );
                    return Some(err_expr(span));
                }
                if ctx.ret_ty == Ty::Void {
                    self.diags.error(
                        "IBX1042",
                        span,
                        "`result()` cannot be used in a `void`-returning function",
                        "Functions returning `void` have no return value.",
                        "State postconditions over `Out`/`InOut` buffers instead.",
                    );
                    return Some(err_expr(span));
                }
                Some(Expr {
                    ty: ctx.ret_ty,
                    span,
                    kind: ExprKind::ResultVal,
                })
            }
            "forall" | "exists" => {
                let is_forall = id.name == "forall";
                if !ctx.in_spec {
                    self.diags.error(
                        "IBX1042",
                        span,
                        format!("`{}(lo, hi, pred)` is only valid inside specification contracts", id.name),
                        "Bounded quantifiers are erased in release builds and executed only in `--contracts=check`.",
                        "Place `forall`/`exists` inside `requires`, `ensures`, `invariant`, or `assert`.",
                    );
                    return Some(err_expr(span));
                }
                if c.arguments.len() != 3 {
                    self.diags.error(
                        "IBX1010",
                        span,
                        format!("`{}(lo, hi, (i) => pred)` expects exactly 3 arguments", id.name),
                        "Every quantifier in Ibex TS must carry explicit finite bounds `[lo, hi)` to stay decidable.",
                        format!("Call `{}(0, n, (i) => ...)`.", id.name),
                    );
                    return Some(err_expr(span));
                }
                let lo = c.arguments[0]
                    .as_expression()
                    .map(|e| self.check_expr(e, Some(Ty::I32), ctx))
                    .unwrap_or_else(|| err_expr(span));
                let hi = c.arguments[1]
                    .as_expression()
                    .map(|e| self.check_expr(e, Some(Ty::I32), ctx))
                    .unwrap_or_else(|| err_expr(span));
                self.expect_type(Ty::I32, lo.ty, lo.span, "quantifier lower bound");
                self.expect_type(Ty::I32, hi.ty, hi.span, "quantifier upper bound");

                let Some(Expression::ArrowFunctionExpression(arrow)) = c.arguments[2].as_expression() else {
                    self.diags.error(
                        "IBX1042",
                        c.arguments[2].span().start,
                        format!("Third argument to `{}` must be an inline arrow predicate `(i) => cond`", id.name),
                        "Bounded array-property quantifiers require a statically known pure expression body.",
                        "Write `(i) => arr[i] >= 0`.",
                    );
                    return Some(err_expr(span));
                };
                if arrow.params.items.len() != 1 {
                    self.diags.error(
                        "IBX1042",
                        arrow.span.start,
                        "Quantifier predicate must take exactly 1 integer index parameter",
                        "Nest `forall(0, n, (i) => forall(i, n, (j) => ...))` for multi-index properties.",
                        "Use a single parameter `(i) => ...`.",
                    );
                    return Some(err_expr(span));
                }
                let BindingPattern::BindingIdentifier(pid) = &arrow.params.items[0].pattern else {
                    return Some(err_expr(span));
                };
                let pname = pid.name.to_string();
                let psym = self.interner.intern(&pname);
                ctx.push_scope();
                let var = ctx.add_local(pname, psym, Ty::I32, true, false);
                let body_expr = match &arrow.body {
                    ArrowFunctionBody::FunctionBody(fb) => match fb.statements.first() {
                        Some(Statement::ReturnStatement(r)) => r
                            .argument
                            .as_ref()
                            .map(|e| self.check_expr(e, Some(Ty::Bool), ctx))
                            .unwrap_or_else(|| err_expr(arrow.span.start)),
                        Some(Statement::ExpressionStatement(es)) => {
                            self.check_expr(&es.expression, Some(Ty::Bool), ctx)
                        }
                        _ => {
                            self.diags.error(
                                "IBX1042",
                                arrow.span.start,
                                "Quantifier arrow body must be a single boolean expression",
                                "Spec predicates must be pure expressions.",
                                "Rewrite as `(i) => <boolean expr>`.",
                            );
                            err_expr(arrow.span.start)
                        }
                    },
                    expr_body => self.check_expr(expr_body.to_expression(), Some(Ty::Bool), ctx),
                };
                ctx.pop_scope();
                self.expect_type(Ty::Bool, body_expr.ty, body_expr.span, "quantifier body");
                Some(Expr {
                    ty: Ty::Bool,
                    span,
                    kind: ExprKind::Quantifier {
                        is_forall,
                        var,
                        lo: Box::new(lo),
                        hi: Box::new(hi),
                        body: Box::new(body_expr),
                    },
                })
            }
            _ => None,
        }
    }
}
