//! Executable valid-TS specification intrinsic checking (`LLP 0020.005` Milestone 3).
//!
//! Checks `requires`, `ensures`, `invariant`, `decreases`, `assert`, `old`, `result`,
//! `forall(lo, hi, (i) => pred)`, and `exists(lo, hi, (i) => pred)` directly on Oxc AST
//! into pure `TypedIR` nodes — zero separate spec grammar, 100% valid TypeScript.

use rustc_hash::FxHashMap as HashMap;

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
        if id.name.as_str() == "fail" {
            let span = c.span.start;
            if c.arguments.is_empty() || c.arguments.len() > 2 {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`fail(code, msg?)` expects 1 or 2 arguments",
                    "`fail(code, msg?)` exits the kernel with `IBX_TRAP_USER` / `RangeError`.",
                    "Call `fail(1, \"invalid frame\")`.",
                );
                return true;
            }
            let code = c.arguments[0]
                .as_expression()
                .map(|e| self.check_expr(e, Some(Ty::I32), ctx))
                .unwrap_or_else(|| err_expr(span));
            self.expect_type(Ty::I32, code.ty, code.span, "`fail` error code");
            let msg = if let Some(arg1) = c.arguments.get(1) {
                match arg1.as_expression() {
                    Some(Expression::StringLiteral(s)) => {
                        Some(s.value.as_str().unwrap_or("").to_owned())
                    }
                    _ => {
                        self.diags.error(
                            "IBX1010",
                            arg1.span().start,
                            "Optional second argument to `fail(...)` must be a string literal message",
                            "Static trap messages require zero heap allocation in C11.",
                            "Pass a string literal such as `\"invalid header\"`.",
                        );
                        None
                    }
                }
            } else {
                None
            };
            out.push(Stmt::Fail { code, msg, span });
            return true;
        }
        if id.name.as_str() == "certify" {
            let span = c.span.start;
            if c.arguments.is_empty() {
                self.diags.error(
                    "IBX1043",
                    span,
                    "`certify(...)` expects at least one certification property string literal",
                    "List one or more verified properties such as `\"no-alloc\"`, `\"bounds-eliminated\"`, `\"terminates\"`, `\"no-trap\"`, `\"pure\"`, `\"finite\"`, `\"trap-atomic\"`.",
                    "Call `certify(\"no-alloc\", \"bounds-eliminated\")`.",
                );
                return true;
            }
            let mut req = CertReq::default();
            for a in &c.arguments {
                match a.as_expression() {
                    Some(Expression::StringLiteral(sl)) => {
                        let tok = sl.value.as_str().unwrap_or("");
                        if !apply_cert_token(&mut req, tok) {
                            self.diags.error(
                                "IBX1043",
                                sl.span.start,
                                format!("Unknown or unsupported certification property `{tok}` in `certify(...)`"),
                                "Every `certify(...)` property must be a compiler-enforced certification guarantee.",
                                "Use supported properties: `no-alloc`, `bounds-eliminated`, `no-indirect-call`, `disjoint-buffers`, `no-vm-boundary`, `no-mutable-global`, `terminates`/`total`, `no-trap`, `pure`, `bit-exact`, `trap-atomic`, `finite`.",
                            );
                        }
                    }
                    _ => {
                        self.diags.error(
                            "IBX1043",
                            a.span().start,
                            "`certify(...)` arguments must be string literal property names",
                            "Certification obligations are checked statically at compile time.",
                            "Pass string literals such as `certify(\"no-alloc\", \"bounds-eliminated\")`.",
                        );
                    }
                }
            }
            if let Some(loop_req) = ctx.loop_req_stack.last_mut() {
                loop_req.merge_from(req);
            } else {
                ctx.fn_req.merge_from(req);
            }
            return true;
        }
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
        let prev_allow_old = ctx.allow_old;
        let prev_allow_result = ctx.allow_result;
        ctx.in_spec = true;
        ctx.allow_old = matches!(kind, ContractKind::Ensures | ContractKind::Invariant);
        ctx.allow_result = kind == ContractKind::Ensures;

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
        } else if kind == ContractKind::Ensures
            && let Expression::ArrowFunctionExpression(arrow) = arg0
        {
            if ctx.ret_ty == Ty::Void {
                self.diags.error(
                    "IBX1042",
                    arrow.span.start,
                    "`ensures` arrow predicate cannot be used on a `void`-returning function",
                    "Functions returning `void` have no return value.",
                    "Use `ensures(cond)` over `Out`/`InOut` buffers instead.",
                );
                err_expr(span)
            } else if arrow.params.items.len() != 1 {
                self.diags.error(
                    "IBX1042",
                    arrow.span.start,
                    "`ensures((r) => cond)` arrow predicate must take exactly 1 return-value parameter",
                    "The single parameter binds the function's return value (replacing `result()`).",
                    "Write `ensures((r) => r >= 0)`.",
                );
                err_expr(span)
            } else if let BindingPattern::BindingIdentifier(pid) = &arrow.params.items[0].pattern {
                if let Some(ann) = &arrow.params.items[0].type_annotation {
                    let pty = self.resolve_type(&ann.type_annotation);
                    self.expect_type(ctx.ret_ty, pty, ann.span.start, "`ensures` binder type");
                }
                let rsym = self.interner.intern(pid.name.as_str());
                let prev_alias = ctx.result_alias.replace(rsym);
                let body_e = match &arrow.body {
                    ArrowFunctionBody::FunctionBody(fb) => {
                        if fb.statements.len() == 1 {
                            match fb.statements.first() {
                                Some(Statement::ReturnStatement(r)) => r
                                    .argument
                                    .as_ref()
                                    .map(|e| self.check_expr(e, Some(Ty::Bool), ctx))
                                    .unwrap_or_else(|| err_expr(span)),
                                Some(Statement::ExpressionStatement(es)) => {
                                    self.check_expr(&es.expression, Some(Ty::Bool), ctx)
                                }
                                _ => {
                                    self.diags.error(
                                        "IBX1042",
                                        arrow.span.start,
                                        "`ensures((r) => ...)` body must be a single boolean expression",
                                        "Postcondition predicates must be pure side-effect-free expressions.",
                                        "Write `ensures((r) => r >= 0 && r <= n)`.",
                                    );
                                    err_expr(span)
                                }
                            }
                        } else {
                            self.diags.error(
                                "IBX1042",
                                arrow.span.start,
                                "`ensures((r) => ...)` body must be a single boolean expression",
                                "Postcondition predicates must be pure side-effect-free expressions.",
                                "Write `ensures((r) => r >= 0 && r <= n)`.",
                            );
                            err_expr(span)
                        }
                    }
                    other => other
                        .as_expression()
                        .map(|e| self.check_expr(e, Some(Ty::Bool), ctx))
                        .unwrap_or_else(|| err_expr(span)),
                };
                ctx.result_alias = prev_alias;
                self.expect_type(Ty::Bool, body_e.ty, body_e.span, "ensures");
                body_e
            } else {
                err_expr(span)
            }
        } else {
            let e = self.check_expr(arg0, Some(Ty::Bool), ctx);
            self.expect_type(Ty::Bool, e.ty, e.span, id.name.as_str());
            e
        };

        ctx.in_spec = prev_in_spec;
        ctx.allow_old = prev_allow_old;
        ctx.allow_result = prev_allow_result;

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
                if !ctx.allow_old {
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
                let inner_brand = inner.brand;
                Some(Expr {
                    ty: inner.ty,
                    span,
                    brand: inner_brand,
                    kind: ExprKind::Old(Box::new(inner)),
                })
            }
            "result" => {
                if !ctx.allow_result {
                    self.diags.error(
                        "IBX1042",
                        span,
                        "`result()` is only valid inside `ensures(...)`",
                        "`result()` refers to the function's return value in a postcondition and cannot appear inside `invariant(...)`.",
                        "Use `result()` only inside top-level `ensures(...)`.",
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
                    brand: ctx.ret_brand,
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
                    ArrowFunctionBody::FunctionBody(fb) => {
                        if fb.statements.len() != 1 {
                            self.diags.error(
                                "IBX1042",
                                arrow.span.start,
                                "Quantifier arrow block must contain exactly one `return <bool>` statement",
                                "Spec predicates must be single pure boolean expressions with no side effects.",
                                "Rewrite as `(i) => <boolean expr>`.",
                            );
                            err_expr(arrow.span.start)
                        } else {
                            match fb.statements.first() {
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
                            }
                        }
                    }
                    expr_body => self.check_expr(expr_body.to_expression(), Some(Ty::Bool), ctx),
                };
                ctx.pop_scope();
                self.expect_type(Ty::Bool, body_expr.ty, body_expr.span, "quantifier body");
                Some(Expr {
                    ty: Ty::Bool,
                    span,
                    brand: None,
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

    /// Enforce canonical contract placement and entry-state `old(...)` hygiene (v0.5.1 soundness):
    /// - `requires`/`ensures` may only appear in the leading contract prologue of a function body.
    /// - `invariant`/`decreases` may only appear in the leading contract prologue of a loop body.
    /// - `old(...)` may only reference entry-available values (parameters, globals, constants, or quantifier binders).
    /// - Contract expressions cannot allocate or push to value arrays.
    pub(crate) fn validate_contract_placement(&mut self, body: &[Stmt], locals: &[LocalDecl]) {
        self.validate_contract_block(body, locals, ContractScope::FnTop);
    }

    fn validate_contract_block(&mut self, stmts: &[Stmt], locals: &[LocalDecl], scope: ContractScope) {
        let mut seen_executable = false;
        for s in stmts {
            match s {
                Stmt::Contract {
                    kind, cond, span, ..
                } => {
                    match (scope, kind) {
                        (ContractScope::FnTop, ContractKind::Requires | ContractKind::Ensures) => {
                            if seen_executable {
                                self.diags.error(
                                    "IBX1042",
                                    *span,
                                    "`requires`/`ensures` must appear at the very top of the function body",
                                    "Function preconditions and postconditions define the entry/exit contract and cannot follow executable statements.",
                                    "Move all `requires(...)` and `ensures(...)` calls to the start of the function before any `let` or control flow.",
                                );
                            }
                        }
                        (ContractScope::LoopTop, ContractKind::Invariant | ContractKind::Decreases) => {
                            if seen_executable {
                                self.diags.error(
                                    "IBX1042",
                                    *span,
                                    "`invariant`/`decreases` must appear at the very top of the loop body",
                                    "Loop invariants and termination measures are checked at loop-head entry and backedges.",
                                    "Move `invariant(...)` and `decreases(...)` to the first statements inside the loop.",
                                );
                            }
                        }
                        (_, ContractKind::Assert) => {
                            seen_executable = true;
                        }
                        (ContractScope::FnTop, ContractKind::Invariant | ContractKind::Decreases) => {
                            self.diags.error(
                                "IBX1042",
                                *span,
                                "`invariant`/`decreases` is only valid at the top of a `for` or `while` loop",
                                "Function-level specifications use `requires(...)`, `ensures(...)`, or `assert(...)`.",
                                "Move this inside a loop or replace with `assert(...)`.",
                            );
                        }
                        (_, ContractKind::Requires | ContractKind::Ensures) => {
                            self.diags.error(
                                "IBX1042",
                                *span,
                                "`requires`/`ensures` cannot be nested inside branches or loops",
                                "Preconditions and postconditions govern the entire function boundary.",
                                "Move `requires`/`ensures` to the top of the function (or use `assert`/`invariant`).",
                            );
                        }
                        (ContractScope::Nested, ContractKind::Invariant | ContractKind::Decreases) => {
                            self.diags.error(
                                "IBX1042",
                                *span,
                                "`invariant`/`decreases` cannot be nested inside `if` or `switch` blocks",
                                "Loop specifications must sit unconditionally at the top of the loop body.",
                                "Move this to the top of the enclosing loop.",
                            );
                        }
                    }
                    let mut binders = Vec::new();
                    self.validate_spec_expr(cond, locals, false, &mut binders);
                }
                Stmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    seen_executable = true;
                    self.validate_contract_block(then_body, locals, ContractScope::Nested);
                    self.validate_contract_block(else_body, locals, ContractScope::Nested);
                }
                Stmt::While { body, .. } => {
                    seen_executable = true;
                    self.validate_contract_block(body, locals, ContractScope::LoopTop);
                }
                Stmt::ForCounted(cf) => {
                    seen_executable = true;
                    self.validate_contract_block(&cf.body, locals, ContractScope::LoopTop);
                }
                Stmt::SwitchUnion {
                    arms, default_body, ..
                } => {
                    seen_executable = true;
                    for a in arms {
                        self.validate_contract_block(&a.body, locals, ContractScope::Nested);
                    }
                    self.validate_contract_block(default_body, locals, ContractScope::Nested);
                }
                Stmt::SwitchInt {
                    arms, default_body, ..
                } => {
                    seen_executable = true;
                    for (_, b) in arms {
                        self.validate_contract_block(b, locals, ContractScope::Nested);
                    }
                    self.validate_contract_block(default_body, locals, ContractScope::Nested);
                }
                _ => {
                    seen_executable = true;
                }
            }
        }
    }

    fn validate_spec_expr(
        &mut self,
        e: &Expr,
        locals: &[LocalDecl],
        inside_old: bool,
        binders: &mut Vec<LocalId>,
    ) {
        match &e.kind {
            ExprKind::Old(inner) => {
                if inside_old {
                    self.diags.error(
                        "IBX1042",
                        e.span,
                        "Nested `old(old(...))` is not permitted",
                        "`old(...)` already evaluates in the function entry state.",
                        "Remove the inner `old(...)`.",
                    );
                }
                self.validate_spec_expr(inner, locals, true, binders);
            }
            ExprKind::Local(l) => {
                if inside_old {
                    let decl = &locals[l.0 as usize];
                    if !decl.is_param && !binders.contains(l) {
                        self.diags.error(
                            "IBX1042",
                            e.span,
                            format!("`old(...)` cannot reference local variable `{}` declared inside the function body", decl.name),
                            "`old(...)` evaluates in the function entry state where only parameters and globals exist.",
                            "Reference a function parameter or global inside `old(...)`.",
                        );
                    }
                }
            }
            ExprKind::NewTypedArray { .. }
            | ExprKind::NewValueArray { .. }
            | ExprKind::ValueArrayPush { .. }
            | ExprKind::ValueArrayPop { .. }
            | ExprKind::ValueArrayClear { .. }
            | ExprKind::BufFormatWrite { .. } => {
                self.diags.error(
                    "IBX1042",
                    e.span,
                    "Specification expressions must be pure and allocation-free",
                    "Allocating or mutating inside `requires`/`ensures`/`invariant`/`assert` alters runtime state.",
                    "Remove allocation and `.push(...)` from specification predicates.",
                );
            }
            ExprKind::Quantifier {
                var, lo, hi, body, ..
            } => {
                self.validate_spec_expr(lo, locals, inside_old, binders);
                self.validate_spec_expr(hi, locals, inside_old, binders);
                binders.push(*var);
                self.validate_spec_expr(body, locals, inside_old, binders);
                binders.pop();
            }
            ExprKind::Bin { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::IndexGet {
                buf: left,
                index: right,
                ..
            }
            | ExprKind::SlabAtField {
                slab: left,
                index: right,
                ..
            }
            | ExprKind::SlabRowRev {
                slab: left,
                index: right,
                ..
            }
            | ExprKind::BinaryRead {
                buf: left,
                offset: right,
                ..
            } => {
                self.validate_spec_expr(left, locals, inside_old, binders);
                self.validate_spec_expr(right, locals, inside_old, binders);
            }
            ExprKind::Un { arg, .. }
            | ExprKind::Cast { arg, .. }
            | ExprKind::FieldGet { base: arg, .. }
            | ExprKind::UnionTag { base: arg, .. }
            | ExprKind::UnionFieldGet { base: arg, .. }
            | ExprKind::LengthGet { buf: arg }
            | ExprKind::OpenSlab { bytes: arg, .. }
            | ExprKind::RangedCheck { expr: arg, .. } => {
                self.validate_spec_expr(arg, locals, inside_old, binders);
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.validate_spec_expr(cond, locals, inside_old, binders);
                self.validate_spec_expr(then_expr, locals, inside_old, binders);
                self.validate_spec_expr(else_expr, locals, inside_old, binders);
            }
            ExprKind::StrSlice { base, start, end, .. }
            | ExprKind::Subarray {
                base, start, end, ..
            }
            | ExprKind::Clamp {
                val: base,
                lo: start,
                hi: end,
                ..
            } => {
                self.validate_spec_expr(base, locals, inside_old, binders);
                self.validate_spec_expr(start, locals, inside_old, binders);
                self.validate_spec_expr(end, locals, inside_old, binders);
            }
            ExprKind::Call { args, .. }
            | ExprKind::Math { args, .. }
            | ExprKind::StrOp { args, .. }
            | ExprKind::StructLit { fields: args, .. }
            | ExprKind::UnionLit { fields: args, .. } => {
                for a in args {
                    self.validate_spec_expr(a, locals, inside_old, binders);
                }
            }
            _ => {}
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq)]
enum ContractScope {
    FnTop,
    LoopTop,
    Nested,
}

/// Scan line comments for `// @ibx:require(...)` pragmas and forbidden `// @ibx:allow`.
/// Preserves attachment across `/** JSDoc */` block comments and rejects unknown/malformed tokens!
#[allow(clippy::type_complexity)]
pub(crate) fn scan_pragmas(
    src: &str,
) -> (HashMap<u32, CertReq>, Vec<(u32, u32)>, Vec<(u32, u32, String)>) {
    let mut reqs: HashMap<u32, CertReq> = HashMap::default();
    let mut allows = Vec::new();
    let mut errors = Vec::new();
    let mut pending: Option<CertReq> = None;
    let mut in_block_comment = false;

    for (idx, line) in src.lines().enumerate() {
        let line_no = (idx + 1) as u32;
        let trimmed = line.trim();
        if let Some(pos) = trimmed.find("@ibx:allow") {
            let col = line.find("@ibx:allow").unwrap_or(pos) as u32 + 1;
            allows.push((line_no, col));
        }
        if in_block_comment {
            if trimmed.contains("*/") {
                in_block_comment = false;
            }
            continue;
        }
        if trimmed.starts_with("/*") {
            if !trimmed.contains("*/") {
                in_block_comment = true;
            }
            continue;
        }
        if let Some(rest) = trimmed
            .strip_prefix("//")
            .map(str::trim)
            .and_then(|c| c.strip_prefix("@ibx:require"))
        {
            let mut req = pending.unwrap_or_default();
            let trimmed_rest = rest.trim();
            let Some(inner) = trimmed_rest
                .strip_prefix('(')
                .and_then(|s| s.strip_suffix(')'))
            else {
                let col = line.find("@ibx:require").unwrap_or(0) as u32 + 1;
                errors.push((
                    line_no,
                    col,
                    format!("Malformed `@ibx:require` pragma: `{trimmed}`"),
                ));
                continue;
            };
            let mut count = 0usize;
            for tok in inner.split(',') {
                let t = tok.trim();
                if t.is_empty() {
                    continue;
                }
                count += 1;
                if !apply_cert_token(&mut req, t) {
                    let col = line.find(t).unwrap_or(0) as u32 + 1;
                    errors.push((
                        line_no,
                        col,
                        format!("Unknown or unsupported certification property `{t}` in `@ibx:require(...)`"),
                    ));
                }
            }
            if count == 0 {
                let col = line.find("@ibx:require").unwrap_or(0) as u32 + 1;
                errors.push((
                    line_no,
                    col,
                    "Empty `@ibx:require()` pragma has no certification properties".to_owned(),
                ));
            }
            pending = Some(req);
        } else if !trimmed.is_empty()
            && !trimmed.starts_with("//")
            && let Some(req) = pending.take()
        {
            reqs.insert(line_no, req);
        }
    }
    (reqs, allows, errors)
}

pub(crate) fn apply_cert_token(req: &mut CertReq, tok: &str) -> bool {
    match tok {
        "no-alloc" => req.no_alloc = true,
        "bounds-eliminated" => req.bounds_eliminated = true,
        "no-indirect-call" => req.no_indirect_call = true,
        "disjoint-buffers" => req.disjoint_buffers = true,
        "no-vm-boundary" => req.no_vm_boundary = true,
        "no-mutable-global" => req.no_mutable_global = true,
        "total" | "terminates" => req.total = true,
        "no-trap" => req.no_trap = true,
        "pure" => req.pure = true,
        "bit-exact" => req.bit_exact = true,
        "trap-atomic" => req.trap_atomic = true,
        "finite" => req.finite = true,
        "recursion-free" => req.recursion_free = true,
        "no-io" => req.no_io = true,
        "max-stack" => {
            req.recursion_free = true;
            let cap = crate::stack_promote::CALL_DAG_STACK_MAX_BYTES;
            req.max_stack_bytes = Some(req.max_stack_bytes.map_or(cap, |p| p.min(cap)));
        }
        "realtime-audio" => {
            req.no_alloc = true;
            req.no_trap = true;
            req.bounds_eliminated = true;
            req.total = true;
            req.no_mutable_global = true;
            req.no_io = true;
            req.recursion_free = true;
            let cap = crate::stack_promote::CALL_DAG_STACK_MAX_BYTES;
            req.max_stack_bytes = Some(req.max_stack_bytes.map_or(cap, |p| p.min(cap)));
        }
        "rollback-deterministic" => {
            req.no_alloc = true;
            req.no_trap = true;
            req.bit_exact = true;
            req.no_mutable_global = true;
            req.no_io = true;
            req.total = true;
        }
        _ => {
            if let Some(inner) = tok
                .strip_prefix("max-stack(")
                .and_then(|s| s.strip_suffix(')'))
                && let Ok(cap) = inner.trim().parse::<u32>()
                && cap > 0
            {
                req.recursion_free = true;
                req.max_stack_bytes = Some(req.max_stack_bytes.map_or(cap, |p| p.min(cap)));
                return true;
            }
            return false;
        }
    }
    true
}
