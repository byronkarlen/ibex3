//! Statement type-checking and counted-loop / union-switch lowering (split from `check.rs`).
//!
//! @ref LLP 0020#1-settled-language-design-v01-typed-kernel-core — statement checking

use rustc_hash::FxHashSet as HashSet;

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx, SlabRowCursor, extract_const_i32_expr, is_integer_literal};
use crate::ir::*;
use crate::types::*;

impl Checker {
    pub fn check_stmt(&mut self, stmt: &Statement<'_>, ctx: &mut FnCtx, out: &mut Vec<Stmt>) {
        match stmt {
            Statement::BlockStatement(b) => {
                let saved_narrowed = ctx.narrowed.clone();
                ctx.push_scope();
                for s in &b.body {
                    self.check_stmt(s, ctx, out);
                }
                ctx.pop_scope();
                ctx.narrowed = saved_narrowed;
            }
            Statement::VariableDeclaration(vdecl) => {
                if vdecl.kind == VariableDeclarationKind::Var {
                    self.diags.error(
                        "IBX1005",
                        vdecl.span.start,
                        "`var` is forbidden in Ibex TS",
                        "Use block-scoped `let` or `const`.",
                        "Replace `var` with `let` or `const`.",
                    );
                }
                let is_const = vdecl.kind == VariableDeclarationKind::Const;
                for d in &vdecl.declarations {
                    let Some(init_ast) = &d.init else {
                        self.diags.error(
                            "IBX1002",
                            d.span.start,
                            "Local variable declaration must have an initializer",
                            "Definite initialization prevents uninitialized reads.",
                            "Initialize the variable at declaration (e.g. `let x: i32 = 0;`).",
                        );
                        continue;
                    };
                    match &d.id {
                        BindingPattern::ObjectPattern(obj_pat) => {
                            self.check_object_pattern_decl(obj_pat, init_ast, is_const, vdecl.span.start, ctx, out);
                        }
                        BindingPattern::BindingIdentifier(id) => {
                            let name = id.name.to_string();
                            let sym = self.interner.intern(&name);
                            // Compile-time `const LAYOUT = [...] as const` slab layout descriptor (LLP 0020.007 §2.5).
                            if is_const
                                && crate::check_v010::is_slab_layout_type_ann(d.type_annotation.as_deref())
                                && let Some(entries) = crate::check_v010::try_parse_slab_layout_literal(init_ast)
                            {
                                if let Some(scope) = ctx.slab_layouts.last_mut() {
                                    scope.insert(sym, entries);
                                }
                                continue;
                            }
                            let declared = d
                                .type_annotation
                                .as_ref()
                                .map(|a| self.resolve_type(&a.type_annotation));
                            let decl_range = d
                                .type_annotation
                                .as_ref()
                                .and_then(|a| self.extract_type_range(&a.type_annotation));
                            let decl_brand = d
                                .type_annotation
                                .as_ref()
                                .and_then(|a| self.extract_type_brand(&a.type_annotation));
                            // Zero-copy bindable `SlabView` row cursor: `const row = slab.at(i)` or `const row = slab[i]`!
                            if let Some(cursor) = self.try_match_slab_row_expr(init_ast, ctx, out) {
                                if let Some(dt) = declared {
                                    self.expect_type(
                                        dt,
                                        Ty::Struct(cursor.struct_id),
                                        d.span.start,
                                        "SlabView row cursor",
                                    );
                                }
                                if let Some(scope) = ctx.slab_cursors.last_mut() {
                                    scope.insert(sym, cursor);
                                }
                                continue;
                            }
                            let init = self.check_expr(init_ast, declared, ctx);
                            let ty = declared.unwrap_or(init.ty);
                            if matches!(ty, Ty::Fn(_)) {
                                self.diags.error(
                                    "IBX1005",
                                    d.span.start,
                                    format!("Local variable `{name}` cannot hold a function value"),
                                    "Ibex TS callbacks are strictly downward-only and cannot be stored in locals (`LLP 0020.009 M1.3`).",
                                    "Pass the arrow or named function directly as a call argument.",
                                );
                            }
                            if matches!(ty, Ty::ValueArray(_))
                                && !crate::check_v010::va_expr_is_fresh_owned(&init)
                            {
                                self.diags.error(
                                    "IBX1044",
                                    d.span.start,
                                    "`ValueArray<T>` cannot be aliased to another local variable",
                                    "Aliasing a growable `ValueArray<T>` would risk dangling pointers across reallocations in C11.",
                                    "Use the original `ValueArray<T>` variable directly or pass it as a parameter to a helper function.",
                                );
                            }
                            let init_brand = self.infer_expr_brand(&init, ctx);
                            if let Some(dt) = declared {
                                self.expect_type(dt, init.ty, d.span.start, "variable initializer");
                                self.expect_brand(
                                    decl_brand,
                                    init_brand,
                                    dt,
                                    d.span.start,
                                    "variable initializer",
                                );
                            }
                            let eff_brand = if declared.is_some() { decl_brand } else { init_brand };
                            let eff_range = decl_range.or_else(|| {
                                if !is_const {
                                    return None;
                                }
                                match &init.kind {
                                    ExprKind::RangedCheck { lo, hi, .. } => Some((*lo, *hi)),
                                    ExprKind::Call { callee, .. } => self
                                        .fn_sigs
                                        .get(callee.0 as usize)
                                        .and_then(|s| s.ret_range),
                                    _ => None,
                                }
                            });
                            let is_ro = ty.is_buffer() && self.is_readonly_buf(&init, ctx);
                            let lid = ctx.add_local_with_mode(
                                name,
                                sym,
                                ty,
                                is_const,
                                false,
                                ParamMode::InOut,
                                is_ro,
                            );
                            ctx.locals[lid.0 as usize].range = eff_range;
                            ctx.locals[lid.0 as usize].brand = eff_brand;
                            if let Some(b) = eff_brand {
                                ctx.local_brands.insert(lid, b);
                            }
                            out.push(Stmt::Let {
                                local: lid,
                                init,
                                span: vdecl.span.start,
                            });
                        }
                        _ => {
                            self.diags.error(
                                "IBX1005",
                                d.span.start,
                                "Array destructuring `let`/`const` is not supported in Ibex TS",
                                "Use object destructuring `const { a, b } = s` or explicit indexed reads `a[0]`.",
                                "Index array elements explicitly.",
                            );
                        }
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                // Support `if (u.kind === TAG)` and `if (u.kind !== TAG)` + early-exit narrowing!
                let narrow = self.detect_union_tag_check(&ifs.test, ctx);
                let cond = self.check_expr(&ifs.test, Some(Ty::Bool), ctx);
                self.expect_type(Ty::Bool, cond.ty, ifs.test.span().start, "`if` condition");

                let other_arm = narrow.and_then(|(_, uid, tag, _, _)| {
                    let udef = self.types.union_def(uid);
                    if udef.arms.len() == 2 {
                        udef.arms
                            .iter()
                            .find(|a| a.tag != tag)
                            .map(|a| (a.tag, a.struct_id))
                    } else {
                        None
                    }
                });

                let mut then_body = Vec::new();
                let saved_before_then = ctx.narrowed.clone();
                ctx.push_scope();
                if let Some((lid, uid, tag, sid, is_eq)) = narrow {
                    if is_eq {
                        ctx.narrowed.insert(lid, (uid, tag, sid));
                    } else if let Some((otag, osid)) = other_arm {
                        ctx.narrowed.insert(lid, (uid, otag, osid));
                    }
                }
                self.check_stmt(&ifs.consequent, ctx, &mut then_body);
                ctx.pop_scope();
                ctx.narrowed = saved_before_then.clone();

                let mut else_body = Vec::new();
                if let Some(alt) = &ifs.alternate {
                    ctx.push_scope();
                    if let Some((lid, uid, tag, sid, is_eq)) = narrow {
                        if !is_eq {
                            ctx.narrowed.insert(lid, (uid, tag, sid));
                        } else if let Some((otag, osid)) = other_arm {
                            ctx.narrowed.insert(lid, (uid, otag, osid));
                        }
                    }
                    self.check_stmt(alt, ctx, &mut else_body);
                    ctx.pop_scope();
                    ctx.narrowed = saved_before_then;
                } else if stmts_end_with_terminator(&then_body)
                    && let Some((lid, uid, tag, sid, is_eq)) = narrow
                {
                    // Early-exit narrowing: `if (u.kind !== "credit") return 0;` narrows `u` after the `if`!
                    if !is_eq {
                        ctx.narrowed.insert(lid, (uid, tag, sid));
                    } else if let Some((otag, osid)) = other_arm {
                        ctx.narrowed.insert(lid, (uid, otag, osid));
                    }
                }
                invalidate_reassigned_narrowed(&then_body, &mut ctx.narrowed);
                invalidate_reassigned_narrowed(&else_body, &mut ctx.narrowed);
                let then_braced = matches!(ifs.consequent, Statement::BlockStatement(_));
                let else_braced = ifs
                    .alternate
                    .as_ref()
                    .is_some_and(|a| matches!(a, Statement::BlockStatement(_)));
                out.push(Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    then_braced,
                    else_braced,
                    span: ifs.span.start,
                });
            }
            Statement::WhileStatement(w) => {
                let mut req = self.req_for_span(w.span.start);
                let cond = self.check_expr(&w.test, Some(Ty::Bool), ctx);
                self.expect_type(Ty::Bool, cond.ty, w.test.span().start, "`while` condition");
                let body_open_brace_end = if let Statement::BlockStatement(b) = &w.body {
                    Some(b.span.start.saturating_add(1))
                } else {
                    None
                };
                let mut body = Vec::new();
                ctx.loop_depth += 1;
                ctx.loop_req_stack.push(CertReq::default());
                ctx.push_scope();
                self.check_stmt(&w.body, ctx, &mut body);
                ctx.pop_scope();
                invalidate_reassigned_narrowed(&body, &mut ctx.narrowed);
                if let Some(lreq) = ctx.loop_req_stack.pop() {
                    req.merge_from(lreq);
                }
                ctx.loop_depth -= 1;
                out.push(Stmt::While {
                    cond,
                    body,
                    req,
                    body_open_brace_end,
                    span: w.span.start,
                });
            }
            Statement::ForStatement(for_s) => {
                let start_len = out.len();
                self.check_for_stmt(for_s, ctx, out);
                invalidate_reassigned_narrowed(&out[start_len..], &mut ctx.narrowed);
            }
            Statement::SwitchStatement(sw) => {
                let start_len = out.len();
                self.check_switch_stmt(sw, ctx, out);
                invalidate_reassigned_narrowed(&out[start_len..], &mut ctx.narrowed);
            }
            Statement::ReturnStatement(ret) => {
                let value = if let Some(arg) = &ret.argument {
                    let e = self.check_expr(arg, Some(ctx.ret_ty), ctx);
                    self.check_va_return_ownership(&e, ret.span.start, ctx);
                    self.expect_type(ctx.ret_ty, e.ty, ret.span.start, "`return` value");
                    self.expect_brand(
                        ctx.ret_brand,
                        self.infer_expr_brand(&e, ctx),
                        ctx.ret_ty,
                        ret.span.start,
                        "`return` value",
                    );
                    Some(e)
                } else {
                    if ctx.ret_ty != Ty::Void && ctx.ret_ty != Ty::Error {
                        self.expect_type(ctx.ret_ty, Ty::Void, ret.span.start, "`return` value");
                    }
                    None
                };
                out.push(Stmt::Return {
                    value,
                    span: ret.span.start,
                });
            }
            Statement::BreakStatement(b) => {
                out.push(Stmt::Break { span: b.span.start });
            }
            Statement::ContinueStatement(c) => {
                if ctx.loop_depth == 0 {
                    self.diags.error(
                        "IBX1005",
                        c.span.start,
                        "`continue` outside of a loop",
                        "`continue` is only valid inside `for` or `while` loops.",
                        "Remove or move `continue` inside a loop.",
                    );
                }
                out.push(Stmt::Continue { span: c.span.start });
            }
            Statement::ExpressionStatement(es) => {
                self.check_expr_stmt(&es.expression, ctx, out);
            }
            Statement::EmptyStatement(_) => {}
            Statement::TryStatement(t) => {
                self.diags.error(
                    "IBX1005",
                    t.span.start,
                    "`try`/`catch` is outside the v0.1 zero-runtime Ibex TS kernel core",
                    "Exceptions require unwind tables and inhibit register allocation across loops.",
                    "Return an explicit tagged `Value` union (`{ kind: 0, value } | { kind: 1, code }`) for error handling.",
                );
            }
            other => {
                self.diags.error(
                    "IBX1005",
                    other.span().start,
                    "Unsupported statement in `.ibx.ts` v0.1",
                    "Admitted statements: `let`/`const`, assignments, `if`/`else`, `for`, `while`, `switch`, `return`, `break`, `continue`.",
                    "Rewrite using standard structured control flow (`for`/`while`/`if`/`switch`).",
                );
            }
        }
    }

    fn check_for_stmt(&mut self, f: &ForStatement<'_>, ctx: &mut FnCtx, out: &mut Vec<Stmt>) {
        let req = self.req_for_span(f.span.start);
        // Attempt canonical counted-for match: `for (let i[: i32|u32] = init; i < lim; i++ | i += k)`
        if let Some(counted) = self.try_lower_counted_for(f, req, ctx) {
            out.push(Stmt::ForCounted(counted));
            return;
        }
        // Fallback: lower general `for (init; test; update) body` into block + `while`.
        ctx.push_scope();
        if let Some(init) = &f.init {
            match init {
                ForStatementInit::VariableDeclaration(vd) => {
                    // Reuse variable declaration handling via inline check.
                    if vd.kind == VariableDeclarationKind::Var {
                        self.diags.error(
                            "IBX1005",
                            vd.span.start,
                            "`var` is forbidden in `for` loop",
                            "Use `let`.",
                            "Replace `var` with `let`.",
                        );
                    }
                    for d in &vd.declarations {
                        if let (BindingPattern::BindingIdentifier(id), Some(init_ast)) = (&d.id, &d.init) {
                            let name = id.name.to_string();
                            let sym = self.interner.intern(&name);
                            let declared = d
                                .type_annotation
                                .as_ref()
                                .map(|a| self.resolve_type(&a.type_annotation));
                            let decl_range = d
                                .type_annotation
                                .as_ref()
                                .and_then(|a| self.extract_type_range(&a.type_annotation));
                            let decl_brand = d
                                .type_annotation
                                .as_ref()
                                .and_then(|a| self.extract_type_brand(&a.type_annotation));
                            let hint = declared.or_else(|| is_integer_literal(init_ast).then_some(Ty::I32));
                            let init_e = self.check_expr(init_ast, hint, ctx);
                            let ty = declared.unwrap_or(init_e.ty);
                            let init_brand = self.infer_expr_brand(&init_e, ctx);
                            if let Some(dt) = declared {
                                self.expect_type(dt, init_e.ty, d.span.start, "`for` initializer");
                                self.expect_brand(decl_brand, init_brand, dt, d.span.start, "`for` initializer");
                            }
                            let eff_brand = if declared.is_some() { decl_brand } else { init_brand };
                            let lid = ctx.add_local(name, sym, ty, false, false);
                            ctx.locals[lid.0 as usize].range = decl_range;
                            ctx.locals[lid.0 as usize].brand = eff_brand;
                            if let Some(b) = eff_brand {
                                ctx.local_brands.insert(lid, b);
                            }
                            out.push(Stmt::Let {
                                local: lid,
                                init: init_e,
                                span: d.span.start,
                            });
                        }
                    }
                }
                init_expr => {
                    if let Some(e) = init_expr.as_expression() {
                        self.check_expr_stmt(e, ctx, out);
                    }
                }
            }
        }
        let cond = match &f.test {
            Some(t) => {
                let e = self.check_expr(t, Some(Ty::Bool), ctx);
                self.expect_type(Ty::Bool, e.ty, t.span().start, "`for` condition");
                e
            }
            None => Expr::unbranded(Ty::Bool, f.span.start, ExprKind::LitBool(true)),
        };
        let mut body = Vec::new();
        ctx.loop_depth += 1;
        self.check_stmt(&f.body, ctx, &mut body);
        let mut upd_stmts = Vec::new();
        if let Some(upd) = &f.update {
            self.check_expr_stmt(upd, ctx, &mut upd_stmts);
        }
        ctx.loop_depth -= 1;
        ctx.pop_scope();
        if !upd_stmts.is_empty() {
            // Preserve JS/C `for` semantics: every `continue` targeting THIS loop runs `update` first!
            rewrite_continues_with_update(&mut body, &upd_stmts);
            body.extend(upd_stmts);
        }
        let body_open_brace_end = if let Statement::BlockStatement(b) = &f.body {
            Some(b.span.start.saturating_add(1))
        } else {
            None
        };
        out.push(Stmt::While {
            cond,
            body,
            req,
            body_open_brace_end,
            span: f.span.start,
        });
    }

    fn try_lower_counted_for(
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

    fn check_switch_stmt(&mut self, sw: &SwitchStatement<'_>, ctx: &mut FnCtx, out: &mut Vec<Stmt>) {
        // Check for discriminated union `switch (u.kind)`!
        if let Expression::StaticMemberExpression(m) = &sw.discriminant
            && m.property.name == "kind"
                && let Expression::Identifier(id) = &m.object
                    && let Some(sym) = self.interner.get(id.name.as_str())
                        && let Some(lid) = ctx.lookup(sym)
                            && let Ty::Union(uid) = ctx.local(lid).ty {
                                self.check_union_switch(sw, lid, uid, ctx, out);
                                return;
                            }

        // Ordinary integer `switch (expr)`.
        let disc = self.check_expr(&sw.discriminant, Some(Ty::I32), ctx);
        if !disc.ty.is_int() && disc.ty != Ty::Error {
            self.diags.error(
                "IBX1003",
                sw.discriminant.span().start,
                format!("`switch` discriminant must be `i32`/`u32` or `<union>.kind`, found `{}`", disc.ty.display(&self.types)),
                "Ibex TS lowers `switch` to dense C integer jump tables.",
                "Switch on an `i32`/`u32` expression or a discriminated union's `.kind` tag.",
            );
        }
        let mut arms = Vec::new();
        let mut seen_cases = HashSet::default();
        let mut default_body = Vec::new();
        let n_cases = sw.cases.len();
        for (idx, case) in sw.cases.iter().enumerate() {
            ctx.push_scope();
            let mut body = Vec::new();
            for s in &case.consequent {
                self.check_stmt(s, ctx, &mut body);
            }
            ctx.pop_scope();
            let is_last = idx + 1 == n_cases;
            if let Some(test) = &case.test {
                if !body.is_empty() && !is_last && !stmts_end_with_terminator(&body) {
                    self.diags.error(
                        "IBX1011",
                        case.span.start,
                        "Implicit fallthrough in non-empty `switch` case is forbidden",
                        "Matches TypeScript `noFallthroughCasesInSwitch` and prevents accidental cross-case execution.",
                        "End this `case` with `break;`, `return`, or `continue;`.",
                    );
                }
                let const_val = match self.eval_const_scalar_ast(test, true) {
                    Some(crate::check_v011::ConstScalar::I32(v)) => Some(v),
                    Some(crate::check_v011::ConstScalar::U32(v)) if v <= i32::MAX as u32 => {
                        Some(v as i32)
                    }
                    _ => extract_const_i32_expr(test),
                };
                if let Some(v) = const_val {
                    if disc.ty == Ty::U32 && v < 0 {
                        self.diags.error(
                            "IBX1005",
                            test.span().start,
                            format!("Negative `switch` case label `{v}` is out of range for `u32` discriminant"),
                            "C converts negative case labels to large unsigned values while JavaScript never matches them.",
                            "Use non-negative `u32` case labels (`0..2147483647`) or switch on an `i32`.",
                        );
                    } else if !seen_cases.insert(v) {
                        self.diags.error(
                            "IBX1005",
                            test.span().start,
                            format!("Duplicate `switch` case label `{v}`"),
                            "Duplicate case labels are a compile error in C11 and dead code in JavaScript.",
                            "Remove or merge the duplicate `case` branch.",
                        );
                    } else {
                        arms.push((v, body));
                    }
                } else {
                    self.diags.error(
                        "IBX1005",
                        test.span().start,
                        "`switch` case labels must be integer literals or `const i32` globals",
                        "C `switch` requires compile-time integer constants.",
                        "Use a literal integer or a top-level `const OP: i32 = ...`.",
                    );
                }
            } else {
                if !is_last {
                    self.diags.error(
                        "IBX1005",
                        case.span.start,
                        "`default:` clause in `switch` must appear last",
                        "Reordering a middle `default:` changes fallthrough behavior relative to TypeScript.",
                        "Move `default:` to the end of the `switch` statement.",
                    );
                }
                default_body = body;
            }
        }
        out.push(Stmt::SwitchInt {
            scrutinee: disc,
            arms,
            default_body,
            exhaustive_proved: false,
            span: sw.span.start,
        });
    }

    fn check_union_switch(
        &mut self,
        sw: &SwitchStatement<'_>,
        lid: LocalId,
        uid: UnionId,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        let mut arms = Vec::new();
        let mut default_body = Vec::new();
        let mut covered = HashSet::default();
        let mut has_default = false;

        let n_cases = sw.cases.len();
        for (idx, case) in sw.cases.iter().enumerate() {
            let is_last = idx + 1 == n_cases;
            if let Some(test) = &case.test {
                let (tag_opt, tag_disp) = if let Expression::StringLiteral(sl) = test {
                    let s = sl.value.as_str().unwrap_or("");
                    (
                        self.types
                            .union_def(uid)
                            .find_arm_by_str(s)
                            .map(|a| a.tag),
                        format!("\"{s}\""),
                    )
                } else {
                    let v = extract_const_i32_expr(test).or_else(|| {
                        if let Expression::Identifier(id) = test
                            && let Some(sym) = self.interner.get(id.name.as_str())
                        {
                            self.const_i32_globals.get(&sym).copied()
                        } else {
                            None
                        }
                    });
                    (v, v.map_or_else(|| "?".to_owned(), |n| n.to_string()))
                };
                let Some(tag) = tag_opt else {
                    self.diags.error(
                        "IBX1005",
                        test.span().start,
                        "Union `switch` case must match a declared `kind` string literal, integer literal, or `const i32` global",
                        "Union arms are discriminated by compile-time tags.",
                        "Match one of the union's declared `kind` values (e.g. `case \"credit\":` or `case 0:`).",
                    );
                    continue;
                };
                let Some(arm_sid) = self.types.union_def(uid).find_arm(tag).map(|a| a.struct_id) else {
                    self.diags.error(
                        "IBX1009",
                        test.span().start,
                        format!("Union `{}` has no arm with `kind: {tag}`", self.types.union_def(uid).name),
                        "Every case tag must correspond to a declared union variant.",
                        "Check the `kind` values declared on this union.",
                    );
                    continue;
                };
                if !covered.insert(tag) {
                    self.diags.error(
                        "IBX1005",
                        test.span().start,
                        format!("Duplicate union `switch` case for tag `{tag_disp}`"),
                        "Duplicate case labels are a compile error in C11 and unreachable in JavaScript.",
                        "Remove or merge the duplicate `case` branch.",
                    );
                    continue;
                }
                ctx.push_scope();
                let prev = ctx.narrowed.insert(lid, (uid, tag, arm_sid));
                let mut body = Vec::new();
                for s in &case.consequent {
                    self.check_stmt(s, ctx, &mut body);
                }
                if let Some(p) = prev {
                    ctx.narrowed.insert(lid, p);
                } else {
                    ctx.narrowed.remove(&lid);
                }
                ctx.pop_scope();
                // Soundness: union `switch` narrows each case to a distinct union variant, so falling
                // through into the next case would execute arm-B field reads on an arm-A value!
                if !is_last && !stmts_end_with_terminator(&body) {
                    self.diags.error(
                        "IBX1011",
                        case.span.start,
                        "Fallthrough in discriminated union `switch` case is forbidden for type soundness",
                        "Each union `case` narrows the scrutinee to a distinct variant layout; falling through reads wrong union fields.",
                        "End this `case` with `break;`, `return`, or `continue;`.",
                    );
                }
                arms.push(UnionSwitchArm {
                    tag,
                    struct_id: arm_sid,
                    body,
                });
            } else {
                if !is_last {
                    self.diags.error(
                        "IBX1005",
                        case.span.start,
                        "`default:` clause in union `switch` must appear last",
                        "Reordering a middle `default:` changes fallthrough behavior relative to TypeScript.",
                        "Move `default:` to the end of the `switch` statement.",
                    );
                }
                has_default = true;
                ctx.push_scope();
                for s in &case.consequent {
                    self.check_stmt(s, ctx, &mut default_body);
                }
                ctx.pop_scope();
            }
        }

        if !has_default {
            let missing: Vec<String> = self
                .types
                .union_def(uid)
                .arms
                .iter()
                .filter(|a| !covered.contains(&a.tag))
                .map(|a| {
                    a.tag_str
                        .as_ref()
                        .map_or_else(|| a.tag.to_string(), |s| format!("\"{s}\""))
                })
                .collect();
            if !missing.is_empty() {
                self.diags.error(
                    "IBX1011",
                    sw.span.start,
                    format!(
                        "Non-exhaustive `switch` on union `{}`: missing `kind` case(s) {}",
                        self.types.union_def(uid).name,
                        missing.join(", ")
                    ),
                    "Exhaustive union matching ensures every variant is statically handled with no missing fallthrough.",
                    format!("Add `case {}:` or a `default:` arm.", missing[0]),
                );
            }
        }

        out.push(Stmt::SwitchUnion {
            scrutinee: lid,
            union_id: uid,
            arms,
            default_body,
            has_default,
            span: sw.span.start,
        });
    }

    fn detect_union_tag_check(
        &self,
        expr: &Expression<'_>,
        ctx: &FnCtx,
    ) -> Option<(LocalId, UnionId, i32, StructId, bool)> {
        let Expression::BinaryExpression(b) = expr else {
            return None;
        };
        let is_eq = match b.operator {
            BinaryOperator::StrictEquality => true,
            BinaryOperator::StrictInequality => false,
            _ => return None,
        };
        let (member_expr, tag_expr) = match (&b.left, &b.right) {
            (Expression::StaticMemberExpression(m), r) => (m, r),
            (l, Expression::StaticMemberExpression(m)) => (m, l),
            _ => return None,
        };
        if member_expr.property.name != "kind" {
            return None;
        }
        let Expression::Identifier(id) = &member_expr.object else {
            return None;
        };
        let sym = self.interner.get(id.name.as_str())?;
        let lid = ctx.lookup(sym)?;
        let Ty::Union(uid) = ctx.local(lid).ty else {
            return None;
        };
        let arm = if let Expression::StringLiteral(sl) = tag_expr {
            self.types
                .union_def(uid)
                .find_arm_by_str(sl.value.as_str()?)?
        } else {
            let tag = extract_const_i32_expr(tag_expr).or_else(|| {
                if let Expression::Identifier(tid) = tag_expr
                    && let Some(tsym) = self.interner.get(tid.name.as_str())
                {
                    self.const_i32_globals.get(&tsym).copied()
                } else {
                    None
                }
            })?;
            self.types.union_def(uid).find_arm(tag)?
        };
        Some((lid, uid, arm.tag, arm.struct_id, is_eq))
    }

    /// Match zero-copy `slab.at(i)` or `slab[i]` for bindable row cursors & destructuring.
    fn try_match_slab_row_expr(
        &mut self,
        expr: &Expression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> Option<SlabRowCursor> {
        let (slab_ast, idx_ast) = match expr {
            Expression::CallExpression(call) => {
                let Expression::StaticMemberExpression(callee_m) = &call.callee else {
                    return None;
                };
                if callee_m.property.name != "at" || call.arguments.len() != 1 {
                    return None;
                }
                (&callee_m.object, call.arguments[0].as_expression()?)
            }
            Expression::ComputedMemberExpression(cm) => (&cm.object, &cm.expression),
            _ => return None,
        };
        // Peek whether `slab_ast` resolves to a `SlabView<Row>` without emitting duplicate diagnostics.
        if let Expression::Identifier(sid_id) = slab_ast {
            let ssym = self.interner.get(sid_id.name.as_str())?;
            let (_, sty, _) = self.lookup_binding(ssym, ctx)?;
            if !matches!(sty, Ty::SlabView(_)) {
                return None;
            }
        } else {
            return None;
        }
        let slab = self.check_expr(slab_ast, None, ctx);
        let Ty::SlabView(sid) = slab.ty else {
            return None;
        };
        let idx = self.check_index_expr(idx_ast, ctx);
        // Preserve direct `Local(iv)` inside counted `for` loops (and `const` locals) for full T0 hoisting;
        // snapshot any mutable local or compound expression once into a hidden `const` local!
        let index = match idx.kind {
            ExprKind::Local(l) if ctx.local(l).is_const || ctx.immutable_ivs.contains(&l) => idx,
            ExprKind::LitI32(_) | ExprKind::LitU32(_) => idx,
            _ => {
                let tname = format!("__ridx_{}", ctx.locals.len());
                let tsym = self.interner.intern(&tname);
                let tid = ctx.add_local(tname, tsym, idx.ty, true, false);
                let span = idx.span;
                out.push(Stmt::Let {
                    local: tid,
                    init: idx,
                    span,
                });
                Expr::unbranded(ctx.local(tid).ty, span, ExprKind::Local(tid))
            }
        };
        Some(SlabRowCursor {
            slab,
            struct_id: sid,
            index,
        })
    }

    fn check_object_pattern_decl(
        &mut self,
        pat: &ObjectPattern<'_>,
        init_ast: &Expression<'_>,
        is_const: bool,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        if pat.rest.is_some() {
            self.diags.error(
                "IBX1005",
                span,
                "Rest (`...rest`) in object destructuring is not supported in Ibex TS",
                "POD structs have fixed nominal layouts.",
                "Destructure the specific fields you need.",
            );
        }
        // Fast path 1: destructuring a `SlabView` row (`const { title, priceCents } = slab.at(i)` or `slab[i]`)!
        let slab_cursor = self.try_match_slab_row_expr(init_ast, ctx, out).or_else(|| {
            if let Expression::Identifier(id) = init_ast
                && let Some(sym) = self.interner.get(id.name.as_str())
            {
                ctx.lookup_slab_cursor(sym).cloned()
            } else {
                None
            }
        });
        if let Some(cursor) = slab_cursor {
            for prop in &pat.properties {
                let Some((fname, bind_name, pspan)) = extract_obj_pat_prop(prop) else {
                    self.diags.error(
                        "IBX1005",
                        prop.span.start,
                        "Unsupported destructuring property pattern",
                        "Use plain identifier patterns `const { a, b: alias } = row;`.",
                        "Remove default values and nested patterns.",
                    );
                    continue;
                };
                let fsym = self.interner.intern(&fname);
                let Some((fidx, fty, fbrand, frange)) = self
                    .types
                    .struct_def(cursor.struct_id)
                    .find_field(fsym)
                    .map(|(i, f)| (i, f.ty, f.brand, f.range))
                else {
                    self.diags.error(
                        "IBX1009",
                        pspan,
                        format!(
                            "Row type `{}` has no field `{fname}`",
                            self.types.struct_def(cursor.struct_id).name
                        ),
                        "Destructured field names must match the declared `SlabView<Row>` schema.",
                        "Check the row struct field names.",
                    );
                    continue;
                };
                let bsym = self.interner.intern(&bind_name);
                let lid = ctx.add_local(bind_name, bsym, fty, is_const, false);
                ctx.locals[lid.0 as usize].range = frange;
                ctx.locals[lid.0 as usize].brand = fbrand;
                if let Some(b) = fbrand {
                    ctx.local_brands.insert(lid, b);
                }
                out.push(Stmt::Let {
                    local: lid,
                    init: Expr {
                        ty: fty,
                        span: pspan,
                        brand: fbrand,
                        kind: ExprKind::SlabAtField {
                            slab: Box::new(cursor.slab.clone()),
                            struct_id: cursor.struct_id,
                            index: Box::new(cursor.index.clone()),
                            field_idx: fidx,
                            unchecked: false,
                            range: frange,
                        },
                    },
                    span: pspan,
                });
            }
            return;
        }

        // Path 2: destructuring a `Value<T>` struct or narrowed discriminated union!
        let init = self.check_expr(init_ast, None, ctx);
        let (base_expr, sid, union_narrow) = match init.ty {
            Ty::Struct(sid) => {
                let base = if matches!(init.kind, ExprKind::Local(_) | ExprKind::Global(_)) {
                    init
                } else {
                    let tname = format!("__destr_{}", ctx.locals.len());
                    let tsym = self.interner.intern(&tname);
                    let tid = ctx.add_local(tname, tsym, Ty::Struct(sid), true, false);
                    out.push(Stmt::Let {
                        local: tid,
                        init,
                        span,
                    });
                    Expr::unbranded(Ty::Struct(sid), span, ExprKind::Local(tid))
                };
                (base, sid, None)
            }
            Ty::Union(uid) => {
                if let ExprKind::Local(lid) = init.kind
                    && let Some(&(n_uid, tag, arm_sid)) = ctx.narrowed.get(&lid)
                    && n_uid == uid
                {
                    (init, arm_sid, Some((uid, tag)))
                } else {
                    self.diags.error(
                        "IBX1003",
                        span,
                        format!(
                            "Cannot destructure un-narrowed union `{}`",
                            self.types.union_def(uid).name
                        ),
                        "Narrow the union with `switch (u.kind)` or `if (u.kind === ...)` first.",
                        "Narrow the union before destructuring its fields.",
                    );
                    return;
                }
            }
            Ty::Error => return,
            other => {
                self.diags.error(
                    "IBX1005",
                    span,
                    format!(
                        "Cannot object-destructure `{}`",
                        other.display(&self.types)
                    ),
                    "Object destructuring works on `Value<T>` structs, narrowed union arms, and `SlabView<Row>` rows.",
                    "Bind the value to a plain identifier.",
                );
                return;
            }
        };

        for prop in &pat.properties {
            let Some((fname, bind_name, pspan)) = extract_obj_pat_prop(prop) else {
                self.diags.error(
                    "IBX1005",
                    prop.span.start,
                    "Unsupported destructuring property pattern",
                    "Use plain identifier patterns `const { a, b: alias } = s;`.",
                    "Remove default values and nested patterns.",
                );
                continue;
            };
            let fsym = self.interner.intern(&fname);
            let Some((fidx, fty, fbrand, frange)) = self
                .types
                .struct_def(sid)
                .find_field(fsym)
                .map(|(i, f)| (i, f.ty, f.brand, f.range))
            else {
                self.diags.error(
                    "IBX1009",
                    pspan,
                    format!("Struct `{}` has no field `{fname}`", self.types.struct_def(sid).name),
                    "Destructured fields must exist on the declared `Value<T>` struct.",
                    "Check the struct field names.",
                );
                continue;
            };
            let bsym = self.interner.intern(&bind_name);
            let lid = ctx.add_local(bind_name, bsym, fty, is_const, false);
            ctx.locals[lid.0 as usize].range = frange;
            ctx.locals[lid.0 as usize].brand = fbrand;
            if let Some(b) = fbrand {
                ctx.local_brands.insert(lid, b);
            }
            let field_expr = if let Some((uid, tag)) = union_narrow {
                if fsym == self.kind_sym {
                    Expr {
                        ty: Ty::I32,
                        span: pspan,
                        brand: None,
                        kind: ExprKind::UnionTag {
                            base: Box::new(base_expr.clone()),
                            union_id: uid,
                        },
                    }
                } else {
                    Expr {
                        ty: fty,
                        span: pspan,
                        brand: fbrand,
                        kind: ExprKind::UnionFieldGet {
                            base: Box::new(base_expr.clone()),
                            union_id: uid,
                            arm_tag: tag,
                            struct_id: sid,
                            field_idx: fidx,
                        },
                    }
                }
            } else {
                Expr {
                    ty: fty,
                    span: pspan,
                    brand: fbrand,
                    kind: ExprKind::FieldGet {
                        base: Box::new(base_expr.clone()),
                        struct_id: sid,
                        field_idx: fidx,
                    },
                }
            };
            out.push(Stmt::Let {
                local: lid,
                init: field_expr,
                span: pspan,
            });
        }
    }
}

fn extract_obj_pat_prop(prop: &BindingProperty<'_>) -> Option<(String, String, u32)> {
    if prop.computed {
        return None;
    }
    let PropertyKey::StaticIdentifier(key_id) = &prop.key else {
        return None;
    };
    let BindingPattern::BindingIdentifier(val_id) = &prop.value else {
        return None;
    };
    Some((
        key_id.name.to_string(),
        val_id.name.to_string(),
        prop.span.start,
    ))
}

fn stmts_end_with_terminator(stmts: &[Stmt]) -> bool {
    let Some(last) = stmts.last() else {
        return false;
    };
    match last {
        Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::Return { .. } | Stmt::Fail { .. } => true,
        Stmt::If {
            then_body,
            else_body,
            ..
        } => {
            !else_body.is_empty()
                && stmts_end_with_terminator(then_body)
                && stmts_end_with_terminator(else_body)
        }
        _ => false,
    }
}

/// Insert `update` before every `continue` targeting the enclosing fallback `for` loop (not inner loops).
fn rewrite_continues_with_update(stmts: &mut Vec<Stmt>, upd: &[Stmt]) {
    let mut out = Vec::with_capacity(stmts.len());
    for mut s in std::mem::take(stmts) {
        match &mut s {
            Stmt::Continue { .. } => {
                out.extend(upd.iter().cloned());
                out.push(s);
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                rewrite_continues_with_update(then_body, upd);
                rewrite_continues_with_update(else_body, upd);
                out.push(s);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    rewrite_continues_with_update(&mut a.body, upd);
                }
                rewrite_continues_with_update(default_body, upd);
                out.push(s);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    rewrite_continues_with_update(b, upd);
                }
                rewrite_continues_with_update(default_body, upd);
                out.push(s);
            }
            // Do NOT descend into nested loops: their `continue` targets the inner loop!
            Stmt::ForCounted(_) | Stmt::While { .. } => out.push(s),
            _ => out.push(s),
        }
    }
    *stmts = out;
}

fn collect_ast_expr_idents(e: &Expression<'_>, out: &mut HashSet<String>) {
    match e {
        Expression::Identifier(id) => {
            out.insert(id.name.to_string());
        }
        Expression::ParenthesizedExpression(p) => collect_ast_expr_idents(&p.expression, out),
        Expression::UnaryExpression(u) => collect_ast_expr_idents(&u.argument, out),
        Expression::BinaryExpression(b) => {
            collect_ast_expr_idents(&b.left, out);
            collect_ast_expr_idents(&b.right, out);
        }
        Expression::StaticMemberExpression(m) => collect_ast_expr_idents(&m.object, out),
        Expression::ComputedMemberExpression(m) => {
            collect_ast_expr_idents(&m.object, out);
            collect_ast_expr_idents(&m.expression, out);
        }
        Expression::CallExpression(c) => {
            for a in &c.arguments {
                if let Some(ae) = a.as_expression() {
                    collect_ast_expr_idents(ae, out);
                }
            }
        }
        _ => {}
    }
}

fn ast_stmt_mutates_any(stmt: &Statement<'_>, names: &HashSet<String>, limit_is_va: bool) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(|s| ast_stmt_mutates_any(s, names, limit_is_va)),
        Statement::IfStatement(i) => {
            ast_expr_mutates_any(&i.test, names, limit_is_va)
                || ast_stmt_mutates_any(&i.consequent, names, limit_is_va)
                || i.alternate
                    .as_ref()
                    .is_some_and(|a| ast_stmt_mutates_any(a, names, limit_is_va))
        }
        Statement::WhileStatement(w) => {
            ast_expr_mutates_any(&w.test, names, limit_is_va)
                || ast_stmt_mutates_any(&w.body, names, limit_is_va)
        }
        Statement::ForStatement(f) => ast_stmt_mutates_any(&f.body, names, limit_is_va),
        Statement::SwitchStatement(sw) => sw
            .cases
            .iter()
            .any(|c| c.consequent.iter().any(|s| ast_stmt_mutates_any(s, names, limit_is_va))),
        Statement::ExpressionStatement(es) => ast_expr_mutates_any(&es.expression, names, limit_is_va),
        Statement::VariableDeclaration(vd) => vd.declarations.iter().any(|d| {
            d.init
                .as_ref()
                .is_some_and(|e| ast_expr_mutates_any(e, names, limit_is_va))
        }),
        Statement::ReturnStatement(r) => r
            .argument
            .as_ref()
            .is_some_and(|e| ast_expr_mutates_any(e, names, limit_is_va)),
        _ => false,
    }
}

fn ast_expr_mutates_any(e: &Expression<'_>, names: &HashSet<String>, limit_is_va: bool) -> bool {
    match e {
        Expression::AssignmentExpression(a) => {
            let lhs_hit = matches!(
                &a.left,
                AssignmentTarget::AssignmentTargetIdentifier(id) if names.contains(id.name.as_str())
            );
            lhs_hit || ast_expr_mutates_any(&a.right, names, limit_is_va)
        }
        Expression::UpdateExpression(u) => matches!(
            &u.argument,
            SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if names.contains(id.name.as_str())
        ),
        Expression::CallExpression(c) => {
            let va_mut_hit = matches!(
                &c.callee,
                Expression::StaticMemberExpression(m)
                    if matches!(m.property.name.as_str(), "push" | "pop" | "clear")
                        && (limit_is_va
                            || matches!(&m.object, Expression::Identifier(id) if names.contains(id.name.as_str())))
            );
            let call_may_mut_va = limit_is_va
                && matches!(&c.callee, Expression::Identifier(id) if !crate::check_v010::is_reserved_intrinsic_name(id.name.as_str()));
            va_mut_hit
                || call_may_mut_va
                || c.arguments
                    .iter()
                    .any(|a| a.as_expression().is_some_and(|ae| ast_expr_mutates_any(ae, names, limit_is_va)))
        }
        Expression::ParenthesizedExpression(p) => ast_expr_mutates_any(&p.expression, names, limit_is_va),
        Expression::BinaryExpression(b) => {
            ast_expr_mutates_any(&b.left, names, limit_is_va) || ast_expr_mutates_any(&b.right, names, limit_is_va)
        }
        Expression::LogicalExpression(l) => {
            ast_expr_mutates_any(&l.left, names, limit_is_va) || ast_expr_mutates_any(&l.right, names, limit_is_va)
        }
        Expression::ConditionalExpression(c) => {
            ast_expr_mutates_any(&c.test, names, limit_is_va)
                || ast_expr_mutates_any(&c.consequent, names, limit_is_va)
                || ast_expr_mutates_any(&c.alternate, names, limit_is_va)
        }
        _ => false,
    }
}

/// Remove any local reassigned inside `stmts` from `narrowed` so union reassignments in
/// branches or loops can never leave a stale variant narrowing active downstream.
fn invalidate_reassigned_narrowed(
    stmts: &[Stmt],
    narrowed: &mut rustc_hash::FxHashMap<LocalId, (UnionId, i32, StructId)>,
) {
    if narrowed.is_empty() {
        return;
    }
    for s in stmts {
        match s {
            Stmt::Assign { local, .. } => {
                narrowed.remove(local);
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                invalidate_reassigned_narrowed(then_body, narrowed);
                invalidate_reassigned_narrowed(else_body, narrowed);
            }
            Stmt::While { body, .. } => invalidate_reassigned_narrowed(body, narrowed),
            Stmt::ForCounted(cf) => invalidate_reassigned_narrowed(&cf.body, narrowed),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    invalidate_reassigned_narrowed(&a.body, narrowed);
                }
                invalidate_reassigned_narrowed(default_body, narrowed);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    invalidate_reassigned_narrowed(b, narrowed);
                }
                invalidate_reassigned_narrowed(default_body, narrowed);
            }
            _ => {}
        }
    }
}
