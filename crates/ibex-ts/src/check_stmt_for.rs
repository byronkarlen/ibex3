//! Counted `for` loop lowering factored from `check_stmt.rs`.

use rustc_hash::FxHashSet as HashSet;

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx, is_integer_literal};
use crate::check_stmt::{ast_stmt_mutates_any, collect_ast_expr_idents};
use crate::ir::*;
use crate::types::*;

impl Checker {
    pub(crate) fn try_lower_counted_for(
        &mut self,
        f: &ForStatement<'_>,
        req: CertReq,
        ctx: &mut FnCtx,
    ) -> Option<CountedFor> {
        let Some(ForStatementInit::VariableDeclaration(vd)) = &f.init else {
            return None;
        };
        if vd.kind != VariableDeclarationKind::Let || vd.declarations.len() != 1 {
            return None;
        }
        let decl = &vd.declarations[0];
        let BindingPattern::BindingIdentifier(iv_id) = &decl.id else {
            return None;
        };
        let init_ast = decl.init.as_ref()?;
        let test_ast = f.test.as_ref()?;
        let upd_ast = f.update.as_ref()?;

        let Expression::BinaryExpression(test_bin) = test_ast else {
            return None;
        };
        let (inclusive, downward) = match test_bin.operator {
            BinaryOperator::LessThan => (false, false),
            BinaryOperator::LessEqualThan => (true, false),
            BinaryOperator::GreaterThan => (false, true),
            BinaryOperator::GreaterEqualThan => (true, true),
            _ => return None,
        };
        let Expression::Identifier(lhs_id) = &test_bin.left else {
            return None;
        };
        if lhs_id.name != iv_id.name {
            return None;
        }
        let step = if !downward {
            match upd_ast {
                Expression::UpdateExpression(u) if u.operator == UpdateOperator::Increment => {
                    match &u.argument {
                        SimpleAssignmentTarget::AssignmentTargetIdentifier(id)
                            if id.name == iv_id.name =>
                        {
                            1i32
                        }
                        _ => return None,
                    }
                }
                Expression::AssignmentExpression(a)
                    if a.operator == AssignmentOperator::Addition =>
                {
                    match (&a.left, &a.right) {
                        (
                            AssignmentTarget::AssignmentTargetIdentifier(id),
                            Expression::NumericLiteral(n),
                        ) if id.name == iv_id.name
                            && n.value.fract() == 0.0
                            && n.value >= 1.0
                            && n.value <= 1024.0 =>
                        {
                            n.value as i32
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        } else {
            match upd_ast {
                Expression::UpdateExpression(u) if u.operator == UpdateOperator::Decrement => {
                    match &u.argument {
                        SimpleAssignmentTarget::AssignmentTargetIdentifier(id)
                            if id.name == iv_id.name =>
                        {
                            -1i32
                        }
                        _ => return None,
                    }
                }
                Expression::AssignmentExpression(a)
                    if a.operator == AssignmentOperator::Subtraction =>
                {
                    match (&a.left, &a.right) {
                        (
                            AssignmentTarget::AssignmentTargetIdentifier(id),
                            Expression::NumericLiteral(n),
                        ) if id.name == iv_id.name
                            && n.value.fract() == 0.0
                            && n.value >= 1.0
                            && n.value <= 1024.0 =>
                        {
                            -(n.value as i32)
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        };

        // If the IV has a `Ranged` or `Brand` annotation, fall back to the general `for` checker
        // so refinement and brand rules are enforced uniformly!
        if decl.type_annotation.as_ref().is_some_and(|a| {
            self.extract_type_range(&a.type_annotation).is_some()
                || self.extract_type_brand(&a.type_annotation).is_some()
        }) {
            return None;
        }
        // Determine iv type: downward loops require signed `i32` (never unsigned underflow).
        let declared_ty = decl
            .type_annotation
            .as_ref()
            .map(|a| self.resolve_type(&a.type_annotation));
        let iv_ty = match declared_ty {
            Some(Ty::I32) => Ty::I32,
            Some(Ty::U32) if !downward => Ty::U32,
            Some(_) => return None,
            None => {
                if downward || is_integer_literal(init_ast) {
                    Ty::I32
                } else {
                    return None;
                }
            }
        };

        let init = self.check_expr(init_ast, Some(iv_ty), ctx);
        if self.infer_expr_brand(&init, ctx).is_some() {
            return None;
        }
        self.expect_type(iv_ty, init.ty, init_ast.span().start, "counted `for` init");

        // Evaluate limit expression (`.length` is now `i32` everywhere — no special-case cast!).
        let limit = self.check_expr(&test_bin.right, Some(iv_ty), ctx);
        let limit_buf = match &limit.kind {
            ExprKind::LengthGet { buf } => match &buf.kind {
                ExprKind::Local(lid) => Some(BufRef::Local(*lid)),
                ExprKind::Global(gid) => Some(BufRef::Global(*gid)),
                _ => None,
            },
            _ => None,
        };
        self.expect_type(iv_ty, limit.ty, test_bin.right.span().start, "counted `for` limit");

        let iv_name = iv_id.name.to_string();
        let iv_sym = self.interner.intern(&iv_name);
        // Semantic correspondence: counted-`for` snapshots `limit` once at loop entry.
        // If the AST body mutates any identifier referenced by `limit` (or `iv`), fall back to `While`
        // BEFORE checking `f.body` (zero duplicate diagnostics) so compiled C11 and TypeScript agree 100%!
        let limit_is_va = matches!(limit_buf, Some(BufRef::Local(l)) if matches!(ctx.locals[l.0 as usize].ty, Ty::ValueArray(_)))
            || matches!(limit_buf, Some(BufRef::Global(g)) if matches!(self.globals[g.0 as usize].ty, Ty::ValueArray(_)));
        let mut lim_names: HashSet<String> = HashSet::default();
        collect_ast_expr_idents(&test_bin.right, &mut lim_names);
        lim_names.insert(iv_name.clone());
        if ast_stmt_mutates_any(&f.body, &lim_names, limit_is_va) {
            return None;
        }
        ctx.push_scope();
        let iv = ctx.add_local(iv_name, iv_sym, iv_ty, false, false);
        let mut body = Vec::new();
        let mut req = req;
        ctx.loop_depth += 1;
        ctx.loop_req_stack.push(CertReq::default());
        ctx.immutable_ivs.insert(iv);
        self.check_stmt(&f.body, ctx, &mut body);
        ctx.immutable_ivs.remove(&iv);
        if let Some(lreq) = ctx.loop_req_stack.pop() {
            req.merge_from(lreq);
        }
        ctx.loop_depth -= 1;
        ctx.pop_scope();

        let body_open_brace_end = if let Statement::BlockStatement(b) = &f.body {
            Some(b.span.start.saturating_add(1))
        } else {
            None
        };
        Some(CountedFor {
            iv,
            iv_ty,
            init,
            limit,
            limit_buf,
            inclusive,
            step,
            body,
            req,
            cert: LoopCert::default(),
            body_open_brace_end,
            span: f.span.start,
        })
    }
}
