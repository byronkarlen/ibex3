//! Continuation-passing `TypedIR` lowering for Zero-Alloc Compiled State Machines (`LLP 0020.022`).
//!
//! Lowers each `PendingGenSm` into:
//! - Private per-state resume helpers `<name>__state_1..K` (fresh `MAX_DBM_VARS = 128` budget each,
//!   reloading spilled scalars from `frame` and auto-emitting non-trapping resume guards),
//! - Exported `<name>_start(frame, ...env, ...scalars): <name>_Step`,
//! - Exported `<name>_next(frame, [input], ...env): <name>_Step` (header/hash/pc validation,
//!   sticky completed `R` replay on `__pc === -1`, non-trapping `status = -1` on corrupt frames),
//! - `GenSmMeta` for JS / SEAM `function*` wrappers, C11 `.h`, Rust `.rs`, and `.d.ts`.
//!
//! @ref LLP 0020.022#3-verified-cross-yield-soundness--continuation-lowering

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx};
use crate::check_gen_sm::{LoopIvGuard, PendingGenSm, unwrap_direct_yield};
use crate::check_gen_sm_frame::{
    clone_fn_ctx, parse_yielding_counted_for, restore_ctx_scopes,
};
use crate::ir::{Function, *};
use crate::types::*;

/// Continuation describing what runs when a statement slice falls through without returning/yielding.
#[derive(Clone)]
enum Cont<'a> {
    ImplicitReturn,
    ExitScope {
        saved_sp_len: usize,
        next: Box<Cont<'a>>,
    },
    Seq {
        rest: &'a [Statement<'a>],
        next: Box<Cont<'a>>,
    },
    ForNext {
        iv_sym: SymId,
        limit_ast: &'a Expression<'a>,
        inclusive: bool,
        step: i32,
        body: &'a Statement<'a>,
        after: Box<Cont<'a>>,
    },
    WhileNext {
        cond_ast: &'a Expression<'a>,
        body: &'a Statement<'a>,
        after: Box<Cont<'a>>,
    },
}

/// Active state shared across `foo_start` and `foo__state_1..K` lowering.
struct LowerEnv<'a> {
    plan: &'a PendingGenSm<'a>,
    state_started: Vec<bool>,
    state_funcs: Vec<Option<Function>>,
}

impl Checker {
    /// Lower a prepared `PendingGenSm` into `TypedIR` functions + `GenSmMeta` (`LLP 0020.022`).
    pub(crate) fn lower_gen_sm<'a>(
        &mut self,
        plan: &'a PendingGenSm<'a>,
        out_fns: &mut Vec<Function>,
    ) {
        if plan.has_errors {
            return;
        }
        let body_stmts: &'a [Statement<'a>] = plan
            .func
            .body
            .as_ref()
            .map(|b| &b.statements[plan.body_start_idx..])
            .unwrap_or(&[]);

        let mut env = LowerEnv {
            plan,
            state_started: vec![false; plan.yield_spans.len()],
            state_funcs: vec![None; plan.yield_spans.len()],
        };

        // 1. Lower `<name>_start(frame, ...env, ...scalars): <name>_Step` (and lazily build all `__state_k`!).
        let start_fn = self.lower_gen_start_fn(&mut env, body_stmts);

        // 2. Ensure any unreachable yield states still have a valid stub function.
        for k in 0..plan.yield_spans.len() {
            if env.state_funcs[k].is_none() {
                let fn_id = plan.state_fn_ids[k];
                let sig = self.fn_sigs[fn_id.0 as usize].clone();
                let (ctx, param_ids) = self.init_fn_ctx_from_sig(&sig);
                let span = plan.decl_span;
                let invalid = self.make_invalid_step_expr(plan, span);
                env.state_funcs[k] = Some(self.finish_synth_fn(
                    sig,
                    param_ids,
                    ctx,
                    vec![Stmt::Return {
                        value: Some(invalid),
                        span,
                    }],
                    plan.cert_req,
                ));
            }
        }

        // 3. Lower `<name>_next(frame, [input], ...env): <name>_Step`.
        let next_fn = self.lower_gen_next_fn(plan);

        // Push state helpers + start + next.
        for sf in env.state_funcs.into_iter().flatten() {
            out_fns.push(sf);
        }
        out_fns.push(start_fn);
        out_fns.push(next_fn);

        // Record `GenSmMeta` for JS/SEAM/C11/Rust/DTS target wrappers.
        let mut env_param_names = Vec::new();
        let mut scalar_param_names = Vec::new();
        for (pname, is_env) in &plan.orig_param_order {
            if *is_env {
                env_param_names.push(pname.clone());
            } else {
                scalar_param_names.push(pname.clone());
            }
        }
        self.gen_sms.push(GenSmMeta {
            name: plan.name.clone(),
            exported: plan.exported,
            frame_bytes: plan.frame_bytes,
            start_fn: format!("{}_start", plan.name),
            next_fn: format!("{}_next", plan.name),
            step_struct: plan.step_sid,
            yield_ty: plan.yield_ty,
            ret_ty: plan.ret_ty,
            next_ty: plan.next_ty,
            env_param_names,
            scalar_param_names,
            orig_param_order: plan.orig_param_order.clone(),
        });
    }

    fn init_fn_ctx_from_sig(&mut self, sig: &crate::check::FnSig) -> (FnCtx, Vec<LocalId>) {
        let mut ctx = FnCtx::new(sig.ret_ty);
        ctx.ret_brand = sig.ret_brand;
        let mut param_ids = Vec::with_capacity(sig.params.len());
        for (idx, (pname, psym, pty, pmode, _)) in sig.params.iter().enumerate() {
            let is_ro = pty.is_buffer() && *pmode == ParamMode::In;
            let lid = ctx.add_local_with_mode(
                pname.clone(),
                *psym,
                *pty,
                false,
                true,
                *pmode,
                is_ro,
            );
            if let Some(r) = sig.param_ranges.get(idx).copied().flatten() {
                ctx.locals[lid.0 as usize].range = Some(r);
            }
            if let Some(b) = sig.param_brands.get(idx).copied().flatten() {
                ctx.locals[lid.0 as usize].brand = Some(b);
                ctx.local_brands.insert(lid, b);
            }
            param_ids.push(lid);
        }
        self.bind_bundle_params_in_ctx(sig, &param_ids, &mut ctx);
        (ctx, param_ids)
    }

    fn finish_synth_fn(
        &mut self,
        sig: crate::check::FnSig,
        params: Vec<LocalId>,
        ctx: FnCtx,
        body: Vec<Stmt>,
        req: CertReq,
    ) -> Function {
        self.validate_contract_placement(&body, &ctx.locals);
        Function {
            id: sig.id,
            name: sig.name,
            sym: sig.sym,
            exported: sig.exported,
            params,
            ret_ty: sig.ret_ty,
            ret_range: sig.ret_range,
            ret_brand: sig.ret_brand,
            body_open_brace_end: sig.span,
            locals: ctx.locals,
            body,
            req,
            entry_exclusivity_pairs: Vec::new(),
            guaranteed_disjoint_pairs: Vec::new(),
            written_params: Vec::new(),
            unchecked_depends_on_requires: false,
            unchecked_ok_under_boundary: false,
            is_monomorph_clone: false,
            is_synthetic_cb: false,
            is_comptime_only: false,
            max_out_specs: Vec::new(),
            bundle_params: sig.bundle_params,
            source_template_sym: None,
            span: sig.span,
        }
    }

    fn lower_gen_start_fn<'a>(
        &mut self,
        env: &mut LowerEnv<'a>,
        body_stmts: &'a [Statement<'a>],
    ) -> Function {
        let plan = env.plan;
        let sig = self.fn_sigs[plan.start_fn_id.0 as usize].clone();
        let prev_fn_name = std::mem::replace(&mut self.cur_fn_name, sig.name.clone());
        let (mut ctx, param_ids) = self.init_fn_ctx_from_sig(&sig);
        let frame_lid = param_ids[0];
        let span = plan.decl_span;
        let mut body = Vec::new();

        // Emit entry `requires(...)` contracts (env + scalar clauses).
        self.emit_gen_requires_contracts(plan.env_requires.iter().copied(), &mut ctx, &mut body);
        self.emit_gen_requires_contracts(plan.scalar_requires.iter().copied(), &mut ctx, &mut body);

        // Non-trapping frame capacity check: `if (frame.length < FRAME_BYTES) return invalidStep;`
        self.emit_frame_len_guard(plan, frame_lid, span, &mut body);

        // Deterministically zero `frame[4..frame_bytes]` so C11 stack-allocated frames never leak
        // uninitialized bytes into inactive spilled slots or stored `R`.
        self.emit_gen_frame_zero_init(plan, frame_lid, span, &mut ctx, &mut body);

        // Stamp deterministic `__layout_hash` at offset `0..4`.
        body.push(Stmt::BinaryWrite {
            kind: BinaryKind::U32,
            buf: Expr::unbranded(Ty::TypedArray(TaKind::U8), span, ExprKind::Local(frame_lid)),
            offset: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0)),
            value: Expr::unbranded(Ty::U32, span, ExprKind::LitU32(plan.layout_hash)),
            unchecked: false,
            span,
        });

        let mut active_spilled: Vec<SymId> = plan.scalar_params.iter().map(|s| s.1).collect();
        let mut active_iv_guards: Vec<LoopIvGuard<'a>> = Vec::new();
        self.lower_stmts_cps(
            env,
            body_stmts,
            Cont::ImplicitReturn,
            frame_lid,
            &mut ctx,
            &mut active_spilled,
            &mut active_iv_guards,
            &mut body,
        );

        self.cur_fn_name = prev_fn_name;
        self.finish_synth_fn(sig, param_ids, ctx, body, plan.cert_req)
    }

    fn lower_gen_next_fn(&mut self, plan: &PendingGenSm<'_>) -> Function {
        let sig = self.fn_sigs[plan.next_fn_id.0 as usize].clone();
        let prev_fn_name = std::mem::replace(&mut self.cur_fn_name, sig.name.clone());
        let (mut ctx, param_ids) = self.init_fn_ctx_from_sig(&sig);
        let frame_lid = param_ids[0];
        let span = plan.decl_span;
        let mut body = Vec::new();

        // Emit entry `requires(...)` on re-borrowed `env` buffers.
        self.emit_gen_requires_contracts(plan.env_requires.iter().copied(), &mut ctx, &mut body);

        // 1. Non-trapping frame length check.
        self.emit_frame_len_guard(plan, frame_lid, span, &mut body);

        // 2. Non-trapping `__layout_hash` check at offset `0..4`.
        let hash_read = Expr::unbranded(
            Ty::U32,
            span,
            ExprKind::BinaryRead {
                kind: BinaryKind::U32,
                buf: Box::new(Expr::unbranded(Ty::TypedArray(TaKind::U8), span, ExprKind::Local(frame_lid))),
                offset: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0))),
                unchecked: false,
            },
        );
        let bad_hash = Expr::unbranded(
            Ty::Bool,
            span,
            ExprKind::Bin {
                op: BinOp::Neq,
                left: Box::new(hash_read),
                right: Box::new(Expr::unbranded(Ty::U32, span, ExprKind::LitU32(plan.layout_hash))),
            },
        );
        body.push(Stmt::If {
            cond: bad_hash,
            then_body: vec![Stmt::Return {
                value: Some(self.make_invalid_step_expr(plan, span)),
                span,
            }],
            else_body: Vec::new(),
            then_braced: true,
            else_braced: false,
            span,
        });

        // 3. Read `__pc` at offset `4..8`.
        let pc_sym = self.interner.intern("__ibx_pc");
        let pc_lid = ctx.add_local_with_mode("__ibx_pc".to_owned(), pc_sym, Ty::I32, true, false, ParamMode::In, false);
        body.push(Stmt::Let {
            local: pc_lid,
            init: Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::BinaryRead {
                    kind: BinaryKind::I32,
                    buf: Box::new(Expr::unbranded(Ty::TypedArray(TaKind::U8), span, ExprKind::Local(frame_lid))),
                    offset: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(4))),
                    unchecked: false,
                },
            ),
            span,
        });

        // 4. Sticky completion: `if (__pc === -1) return doneStep(readStoredR(frame));`
        let is_done = Expr::unbranded(
            Ty::Bool,
            span,
            ExprKind::Bin {
                op: BinOp::Eq,
                left: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::Local(pc_lid))),
                right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(-1))),
            },
        );
        let mut done_branch = Vec::new();
        let stored_r_expr = self.emit_reload_stored_r(plan, frame_lid, span, &mut ctx, &mut done_branch);
        let done_step = self.make_done_step_expr(plan, stored_r_expr, span, &mut ctx, &mut done_branch);
        done_branch.push(Stmt::Return {
            value: Some(done_step),
            span,
        });
        body.push(Stmt::If {
            cond: is_done,
            then_body: done_branch,
            else_body: Vec::new(),
            then_braced: true,
            else_braced: false,
            span,
        });

        // 5. Dispatch `pc === 1..K` to private per-state helper `<name>__state_k(frame, [input], ...env)`.
        let forward_args: Vec<Expr> = param_ids
            .iter()
            .map(|&pid| Expr::unbranded(ctx.local(pid).ty, span, ExprKind::Local(pid)))
            .collect();
        for (idx, &state_fn_id) in plan.state_fn_ids.iter().enumerate() {
            let state_num = (idx + 1) as i32;
            let cond = Expr::unbranded(
                Ty::Bool,
                span,
                ExprKind::Bin {
                    op: BinOp::Eq,
                    left: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::Local(pc_lid))),
                    right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(state_num))),
                },
            );
            body.push(Stmt::If {
                cond,
                then_body: vec![Stmt::Return {
                    value: Some(Expr::unbranded(
                        Ty::Struct(plan.step_sid),
                        span,
                        ExprKind::Call {
                            callee: state_fn_id,
                            args: forward_args.clone(),
                        },
                    )),
                    span,
                }],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            });
        }

        // 6. Invalid / forged `__pc` returns non-trapping `{ status: -1, ... }`.
        body.push(Stmt::Return {
            value: Some(self.make_invalid_step_expr(plan, span)),
            span,
        });

        self.cur_fn_name = prev_fn_name;
        self.finish_synth_fn(sig, param_ids, ctx, body, plan.cert_req)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_stmts_cps<'a>(
        &mut self,
        env: &mut LowerEnv<'a>,
        stmts: &'a [Statement<'a>],
        cont: Cont<'a>,
        frame_lid: LocalId,
        ctx: &mut FnCtx,
        active_spilled: &mut Vec<SymId>,
        active_iv_guards: &mut Vec<LoopIvGuard<'a>>,
        out: &mut Vec<Stmt>,
    ) {
        let Some((first, rest)) = stmts.split_first() else {
            self.invoke_cont(env, cont, frame_lid, ctx, active_spilled, active_iv_guards, out);
            return;
        };
        let next_cont = || {
            if rest.is_empty() {
                cont.clone()
            } else {
                Cont::Seq {
                    rest,
                    next: Box::new(cont.clone()),
                }
            }
        };

        match first {
            Statement::BlockStatement(b) => {
                let saved_ctx = clone_fn_ctx(ctx);
                let saved_sp = active_spilled.len();
                let nc = Cont::ExitScope {
                    saved_sp_len: saved_sp,
                    next: Box::new(next_cont()),
                };
                ctx.push_scope();
                self.lower_stmts_cps(
                    env,
                    &b.body,
                    nc,
                    frame_lid,
                    ctx,
                    active_spilled,
                    active_iv_guards,
                    out,
                );
                active_spilled.truncate(saved_sp);
                restore_ctx_scopes(ctx, &saved_ctx);
            }

            // 1. Direct `const x = yield expr;` or `let x = yield expr;`
            Statement::VariableDeclaration(vd)
                if vd.declarations.len() == 1
                    && vd.declarations[0]
                        .init
                        .as_ref()
                        .is_some_and(|e| unwrap_direct_yield(e).is_some()) =>
            {
                let d = &vd.declarations[0];
                let y = unwrap_direct_yield(d.init.as_ref().unwrap()).unwrap();
                let is_const = vd.kind == VariableDeclarationKind::Const;
                let annot_ty = d
                    .type_annotation
                    .as_ref()
                    .map(|a| self.resolve_type(&a.type_annotation));
                let bind = d.id.get_binding_identifier().map(|id| {
                    let sym = self.interner.intern(id.name.as_str());
                    (id.name.to_string(), sym, is_const, annot_ty, d.span.start)
                });
                self.lower_yield_point(
                    env,
                    y,
                    YieldTarget::Decl(bind),
                    next_cont(),
                    frame_lid,
                    ctx,
                    active_spilled,
                    active_iv_guards,
                    out,
                );
            }

            // 2. Standalone `yield expr;` or `x = yield expr;`
            Statement::ExpressionStatement(es)
                if unwrap_direct_yield(&es.expression).is_some() =>
            {
                let y = unwrap_direct_yield(&es.expression).unwrap();
                self.lower_yield_point(
                    env,
                    y,
                    YieldTarget::Discard,
                    next_cont(),
                    frame_lid,
                    ctx,
                    active_spilled,
                    active_iv_guards,
                    out,
                );
            }
            Statement::ExpressionStatement(es)
                if matches!(&es.expression, Expression::AssignmentExpression(ae)
                    if ae.operator == AssignmentOperator::Assign
                        && matches!(ae.left, AssignmentTarget::AssignmentTargetIdentifier(_))
                        && unwrap_direct_yield(&ae.right).is_some()) =>
            {
                let Expression::AssignmentExpression(ae) = &es.expression else {
                    unreachable!()
                };
                let AssignmentTarget::AssignmentTargetIdentifier(id) = &ae.left else {
                    unreachable!()
                };
                let y = unwrap_direct_yield(&ae.right).unwrap();
                let sym = self.interner.intern(id.name.as_str());
                self.lower_yield_point(
                    env,
                    y,
                    YieldTarget::Assign(sym, id.span.start),
                    next_cont(),
                    frame_lid,
                    ctx,
                    active_spilled,
                    active_iv_guards,
                    out,
                );
            }

            // 3. `return expr;` -> write `__pc = -1` & stored `R` into `frame`, return `doneStep(expr)`.
            Statement::ReturnStatement(ret) => {
                self.emit_gen_done_return_ast(env.plan, frame_lid, ret.argument.as_ref(), ret.span.start, ctx, out);
            }

            // 4. `break;` targeting an enclosing yielding loop -> jump to loop's `after` continuation.
            Statement::BreakStatement(bs) => {
                if let Some((after_c, is_for)) = find_loop_break_cont(&cont) {
                    let mut popped_guards = active_iv_guards.clone();
                    if is_for {
                        popped_guards.pop();
                    }
                    self.invoke_cont(env, after_c, frame_lid, ctx, active_spilled, &mut popped_guards, out);
                } else {
                    self.diags.error(
                        "IBX1005",
                        bs.span.start,
                        "`break` statement outside of a loop or `switch`",
                        "`break` may only appear inside a loop or `switch` body.",
                        "Remove the stray `break` statement.",
                    );
                }
            }

            // 5. `continue;` after yield inside a yielding loop -> jump straight to loop's `ForNext`/`WhileNext`.
            Statement::ContinueStatement(cs) => {
                if let Some(loop_c) = find_loop_continue_cont(&cont) {
                    self.invoke_cont(env, loop_c, frame_lid, ctx, active_spilled, active_iv_guards, out);
                } else {
                    self.diags.error(
                        "IBX1005",
                        cs.span.start,
                        "`continue` statement outside of a loop",
                        "`continue` may only appear inside a loop body.",
                        "Remove the stray `continue` statement.",
                    );
                }
            }

            // 6. `if (cond) { then } else { alt }` containing a yield OR return.
            Statement::IfStatement(ifs)
                if crate::check_gen_sm::stmt_contains_yield(first)
                    || stmt_contains_return_or_loop_jump(first) =>
            {
                let cond = self.check_expr(&ifs.test, Some(Ty::Bool), ctx);
                self.expect_type(Ty::Bool, cond.ty, ifs.test.span().start, "`if` condition");
                let has_yield = crate::check_gen_sm::stmt_contains_yield(first);

                if has_yield {
                    // Both branches carry `next_cont()`, wrapped in `ExitScope` so branch-local
                    // bindings are popped BEFORE lowering statements after the `if`!
                    let nc = next_cont();
                    let pre_sp_len = active_spilled.len();
                    let scoped_nc = Cont::ExitScope {
                        saved_sp_len: pre_sp_len,
                        next: Box::new(nc.clone()),
                    };
                    let mut then_body = Vec::new();
                    let saved_ctx = clone_fn_ctx(ctx);
                    let mut then_sp = active_spilled.clone();
                    let mut then_iv = active_iv_guards.clone();
                    ctx.push_scope();
                    self.lower_stmts_cps(
                        env,
                        std::slice::from_ref(&ifs.consequent),
                        scoped_nc.clone(),
                        frame_lid,
                        ctx,
                        &mut then_sp,
                        &mut then_iv,
                        &mut then_body,
                    );
                    restore_ctx_scopes(ctx, &saved_ctx);

                    let mut else_body = Vec::new();
                    let mut else_sp = active_spilled.clone();
                    let mut else_iv = active_iv_guards.clone();
                    if let Some(alt) = &ifs.alternate {
                        ctx.push_scope();
                        self.lower_stmts_cps(
                            env,
                            std::slice::from_ref(alt),
                            scoped_nc,
                            frame_lid,
                            ctx,
                            &mut else_sp,
                            &mut else_iv,
                            &mut else_body,
                        );
                        restore_ctx_scopes(ctx, &saved_ctx);
                    } else {
                        self.invoke_cont(env, nc, frame_lid, ctx, &mut else_sp, &mut else_iv, &mut else_body);
                        restore_ctx_scopes(ctx, &saved_ctx);
                    }
                    out.push(Stmt::If {
                        cond,
                        then_body,
                        else_body,
                        then_braced: true,
                        else_braced: true,
                        span: ifs.span.start,
                    });
                } else {
                    // Yield-free `if` that contains `return`/`break`/`continue`: lower branches locally,
                    // then continue with `rest` on fall-through (unless BOTH arms definitely terminate)!
                    let mut then_body = Vec::new();
                    ctx.push_scope();
                    self.lower_yield_free_stmt(
                        env,
                        &ifs.consequent,
                        &cont,
                        frame_lid,
                        ctx,
                        active_spilled,
                        active_iv_guards,
                        &mut then_body,
                    );
                    ctx.pop_scope();
                    let mut else_body = Vec::new();
                    if let Some(alt) = &ifs.alternate {
                        ctx.push_scope();
                        self.lower_yield_free_stmt(
                            env,
                            alt,
                            &cont,
                            frame_lid,
                            ctx,
                            active_spilled,
                            active_iv_guards,
                            &mut else_body,
                        );
                        ctx.pop_scope();
                    }
                    let both_term = ifs.alternate.is_some()
                        && crate::check_stmt::stmts_end_with_terminator(&then_body)
                        && crate::check_stmt::stmts_end_with_terminator(&else_body);
                    out.push(Stmt::If {
                        cond,
                        then_body,
                        else_body,
                        then_braced: true,
                        else_braced: ifs.alternate.is_some(),
                        span: ifs.span.start,
                    });
                    if !both_term {
                        self.lower_stmts_cps(env, rest, cont, frame_lid, ctx, active_spilled, active_iv_guards, out);
                    }
                }
            }

            // 7. Yielding counted `for (let iv = init; iv < limit; iv += step)` loop!
            Statement::ForStatement(fs) if crate::check_gen_sm::stmt_contains_yield(&fs.body) => {
                let Some((iv_name, iv_sym, init_ast, limit_ast, inclusive, step)) =
                    parse_yielding_counted_for(fs, &mut self.interner, &env.plan.mutated_idents)
                else {
                    self.diags.error(
                        "IBX1171",
                        fs.span.start,
                        format!("Yielding `for` loop in `{}` must use canonical `i32` counted form `for (let i: i32 = a; i < b; i++)` with immutable bounds", env.plan.name),
                        "Counted `for` loop headers require `i32` IV and loop-invariant bounds for non-trapping resume guards (`LLP 0020.022 §3.1`).",
                        "Write `for (let i: i32 = 0; i < N; i++) { ... }` (without mutating `i` or `N`) or use a `while` loop.",
                    );
                    return;
                };
                ctx.push_scope();
                let init_expr = self.check_expr(init_ast, Some(Ty::I32), ctx);
                let iv_lid = ctx.add_local_with_mode(iv_name, iv_sym, Ty::I32, false, false, ParamMode::In, false);
                out.push(Stmt::Let {
                    local: iv_lid,
                    init: init_expr,
                    span: fs.span.start,
                });
                let saved_sp = active_spilled.len();
                if !active_spilled.contains(&iv_sym) {
                    active_spilled.push(iv_sym);
                }
                let limit_expr = self.check_expr(limit_ast, Some(Ty::I32), ctx);
                let cond_op = if inclusive { BinOp::Le } else { BinOp::Lt };
                let cond = Expr::unbranded(
                    Ty::Bool,
                    fs.span.start,
                    ExprKind::Bin {
                        op: cond_op,
                        left: Box::new(Expr::unbranded(Ty::I32, fs.span.start, ExprKind::Local(iv_lid))),
                        right: Box::new(limit_expr),
                    },
                );
                let after = next_cont();
                let for_cont = Cont::ForNext {
                    iv_sym,
                    limit_ast,
                    inclusive,
                    step,
                    body: &fs.body,
                    after: Box::new(after.clone()),
                };
                active_iv_guards.push(LoopIvGuard {
                    iv_sym,
                    init_ast,
                    limit_ast,
                    inclusive,
                    step,
                });
                let saved_ctx = clone_fn_ctx(ctx);
                let mut then_body = Vec::new();
                self.lower_stmts_cps(
                    env,
                    std::slice::from_ref(&fs.body),
                    for_cont,
                    frame_lid,
                    ctx,
                    active_spilled,
                    active_iv_guards,
                    &mut then_body,
                );
                active_iv_guards.pop();
                active_spilled.truncate(saved_sp);
                restore_ctx_scopes(ctx, &saved_ctx);

                // Avoid emitting unreachable dead `else` when `init < limit` is statically true (e.g. `0 < 3`)!
                let init_always_true = matches!(
                    (&out.last(), &cond.kind),
                    (
                        Some(Stmt::Let { init: Expr { kind: ExprKind::LitI32(a), .. }, .. }),
                        ExprKind::Bin { right, .. },
                    ) if matches!(right.kind, ExprKind::LitI32(b) if if inclusive { *a <= b } else { *a < b })
                );
                if init_always_true {
                    out.extend(then_body);
                    ctx.pop_scope();
                } else {
                    ctx.pop_scope();
                    let mut else_body = Vec::new();
                    self.invoke_cont(env, after, frame_lid, ctx, active_spilled, active_iv_guards, &mut else_body);

                    out.push(Stmt::If {
                        cond,
                        then_body,
                        else_body,
                        then_braced: true,
                        else_braced: true,
                        span: fs.span.start,
                    });
                }
            }

            // 8. Yielding `while (cond)` loop (including `while (true) { yield ...; }` under `step-bounded`!).
            Statement::WhileStatement(ws) if crate::check_gen_sm::stmt_contains_yield(&ws.body) => {
                let after = next_cont();
                let while_cont = Cont::WhileNext {
                    cond_ast: &ws.test,
                    body: &ws.body,
                    after: Box::new(after.clone()),
                };
                if matches!(ws.test, Expression::BooleanLiteral(ref b) if b.value) {
                    // `while (true)` enters the body unconditionally on step 0!
                    self.lower_stmts_cps(
                        env,
                        std::slice::from_ref(&ws.body),
                        while_cont,
                        frame_lid,
                        ctx,
                        active_spilled,
                        active_iv_guards,
                        out,
                    );
                } else {
                    let cond = self.check_expr(&ws.test, Some(Ty::Bool), ctx);
                    let saved_ctx = clone_fn_ctx(ctx);
                    let mut then_body = Vec::new();
                    ctx.push_scope();
                    self.lower_stmts_cps(
                        env,
                        std::slice::from_ref(&ws.body),
                        while_cont,
                        frame_lid,
                        ctx,
                        active_spilled,
                        active_iv_guards,
                        &mut then_body,
                    );
                    ctx.pop_scope();
                    restore_ctx_scopes(ctx, &saved_ctx);
                    let mut else_body = Vec::new();
                    self.invoke_cont(env, after, frame_lid, ctx, active_spilled, active_iv_guards, &mut else_body);
                    out.push(Stmt::If {
                        cond,
                        then_body,
                        else_body,
                        then_braced: true,
                        else_braced: true,
                        span: ws.span.start,
                    });
                }
            }

            // 9. Any ordinary yield-free statement (including yield-free `for`/`while`/`switch`
            //    that may contain `return` statements!): check with `ctx.ret_ty = plan.ret_ty`
            //    and rewrite any `Stmt::Return` into generator done-step returns!
            _ => {
                if let Statement::VariableDeclaration(vd) = first {
                    for d in &vd.declarations {
                        if let Some(id) = d.id.get_binding_identifier() {
                            let sym = self.interner.intern(id.name.as_str());
                            if env.plan.spilled.iter().any(|s| s.sym == sym)
                                && !active_spilled.contains(&sym)
                            {
                                active_spilled.push(sym);
                            }
                        }
                    }
                }
                let prev_ret = ctx.ret_ty;
                ctx.ret_ty = env.plan.ret_ty;
                let mut tmp = Vec::new();
                self.check_stmt(first, ctx, &mut tmp);
                ctx.ret_ty = prev_ret;
                self.rewrite_gen_returns_in_stmts(env.plan, frame_lid, tmp, ctx, out);
                self.lower_stmts_cps(env, rest, cont, frame_lid, ctx, active_spilled, active_iv_guards, out);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_yield_free_stmt<'a>(
        &mut self,
        env: &mut LowerEnv<'a>,
        stmt: &'a Statement<'a>,
        enclosing_cont: &Cont<'a>,
        frame_lid: LocalId,
        ctx: &mut FnCtx,
        active_spilled: &mut Vec<SymId>,
        active_iv_guards: &mut Vec<LoopIvGuard<'a>>,
        out: &mut Vec<Stmt>,
    ) {
        match stmt {
            Statement::BlockStatement(b) => {
                ctx.push_scope();
                for s in &b.body {
                    self.lower_yield_free_stmt(
                        env,
                        s,
                        enclosing_cont,
                        frame_lid,
                        ctx,
                        active_spilled,
                        active_iv_guards,
                        out,
                    );
                }
                ctx.pop_scope();
            }
            Statement::ReturnStatement(ret) => {
                self.emit_gen_done_return_ast(env.plan, frame_lid, ret.argument.as_ref(), ret.span.start, ctx, out);
            }
            Statement::BreakStatement(bs) => {
                if let Some((after_c, is_for)) = find_loop_break_cont(enclosing_cont) {
                    let mut popped = active_iv_guards.clone();
                    if is_for {
                        popped.pop();
                    }
                    self.invoke_cont(env, after_c, frame_lid, ctx, active_spilled, &mut popped, out);
                } else {
                    self.diags.error(
                        "IBX1005",
                        bs.span.start,
                        "`break` statement outside of a loop or `switch`",
                        "`break` may only appear inside a loop or `switch` body.",
                        "Remove the stray `break` statement.",
                    );
                }
            }
            Statement::ContinueStatement(cs) => {
                if let Some(loop_c) = find_loop_continue_cont(enclosing_cont) {
                    self.invoke_cont(env, loop_c, frame_lid, ctx, active_spilled, active_iv_guards, out);
                } else {
                    self.diags.error(
                        "IBX1005",
                        cs.span.start,
                        "`continue` statement outside of a loop",
                        "`continue` may only appear inside a loop body.",
                        "Remove the stray `continue` statement.",
                    );
                }
            }
            Statement::IfStatement(ifs) if stmt_contains_return_or_loop_jump(stmt) => {
                let cond = self.check_expr(&ifs.test, Some(Ty::Bool), ctx);
                let mut then_body = Vec::new();
                ctx.push_scope();
                self.lower_yield_free_stmt(
                    env,
                    &ifs.consequent,
                    enclosing_cont,
                    frame_lid,
                    ctx,
                    active_spilled,
                    active_iv_guards,
                    &mut then_body,
                );
                ctx.pop_scope();
                let mut else_body = Vec::new();
                if let Some(alt) = &ifs.alternate {
                    ctx.push_scope();
                    self.lower_yield_free_stmt(
                        env,
                        alt,
                        enclosing_cont,
                        frame_lid,
                        ctx,
                        active_spilled,
                        active_iv_guards,
                        &mut else_body,
                    );
                    ctx.pop_scope();
                }
                out.push(Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    then_braced: true,
                    else_braced: ifs.alternate.is_some(),
                    span: ifs.span.start,
                });
            }
            other => {
                let prev_ret = ctx.ret_ty;
                ctx.ret_ty = env.plan.ret_ty;
                let mut tmp = Vec::new();
                self.check_stmt(other, ctx, &mut tmp);
                ctx.ret_ty = prev_ret;
                self.rewrite_gen_returns_in_stmts(env.plan, frame_lid, tmp, ctx, out);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn invoke_cont<'a>(
        &mut self,
        env: &mut LowerEnv<'a>,
        cont: Cont<'a>,
        frame_lid: LocalId,
        ctx: &mut FnCtx,
        active_spilled: &mut Vec<SymId>,
        active_iv_guards: &mut Vec<LoopIvGuard<'a>>,
        out: &mut Vec<Stmt>,
    ) {
        match cont {
            Cont::ImplicitReturn => {
                self.emit_gen_done_return_ast(env.plan, frame_lid, None, env.plan.decl_span, ctx, out);
            }
            Cont::ExitScope { saved_sp_len, next } => {
                if ctx.scopes.len() > 1 {
                    ctx.pop_scope();
                }
                active_spilled.truncate(saved_sp_len);
                self.invoke_cont(env, *next, frame_lid, ctx, active_spilled, active_iv_guards, out);
            }
            Cont::Seq { rest, next } => {
                self.lower_stmts_cps(env, rest, *next, frame_lid, ctx, active_spilled, active_iv_guards, out);
            }
            Cont::ForNext {
                iv_sym,
                limit_ast,
                inclusive,
                step,
                body,
                after,
            } => {
                let span = body.span().start;
                if let Some(iv_lid) = ctx.lookup(iv_sym) {
                    // `iv = iv + step` (non-overflowing because resume guard proved `iv < limit`!).
                    let next_iv = Expr::unbranded(
                        Ty::I32,
                        span,
                        ExprKind::I53Bin {
                            op: BinOp::Add,
                            left: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::Local(iv_lid))),
                            right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(step))),
                            unchecked: false,
                            spec_exact: false,
                        },
                    );
                    out.push(Stmt::Assign {
                        local: iv_lid,
                        value: next_iv,
                        span,
                    });
                    let limit_expr = self.check_expr(limit_ast, Some(Ty::I32), ctx);
                    let cond = Expr::unbranded(
                        Ty::Bool,
                        span,
                        ExprKind::Bin {
                            op: if inclusive { BinOp::Le } else { BinOp::Lt },
                            left: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::Local(iv_lid))),
                            right: Box::new(limit_expr),
                        },
                    );
                    let loop_cont = Cont::ForNext {
                        iv_sym,
                        limit_ast,
                        inclusive,
                        step,
                        body,
                        after: after.clone(),
                    };
                    let saved_ctx = clone_fn_ctx(ctx);
                    let mut then_body = Vec::new();
                    ctx.push_scope();
                    self.lower_stmts_cps(
                        env,
                        std::slice::from_ref(body),
                        loop_cont,
                        frame_lid,
                        ctx,
                        active_spilled,
                        active_iv_guards,
                        &mut then_body,
                    );
                    ctx.pop_scope();
                    restore_ctx_scopes(ctx, &saved_ctx);

                    let mut else_body = Vec::new();
                    let mut popped_guards = active_iv_guards.clone();
                    popped_guards.pop();
                    let mut else_sp = active_spilled.clone();
                    else_sp.retain(|&s| s != iv_sym);
                    let saved_else_ctx = clone_fn_ctx(ctx);
                    for sc in &mut ctx.scopes {
                        sc.remove(&iv_sym);
                    }
                    self.invoke_cont(env, *after, frame_lid, ctx, &mut else_sp, &mut popped_guards, &mut else_body);
                    restore_ctx_scopes(ctx, &saved_else_ctx);
                    out.push(Stmt::If {
                        cond,
                        then_body,
                        else_body,
                        then_braced: true,
                        else_braced: true,
                        span,
                    });
                }
            }
            Cont::WhileNext { cond_ast, body, after } => {
                let span = body.span().start;
                let loop_cont = Cont::WhileNext {
                    cond_ast,
                    body,
                    after: after.clone(),
                };
                if matches!(cond_ast, Expression::BooleanLiteral(b) if b.value) {
                    ctx.push_scope();
                    self.lower_stmts_cps(
                        env,
                        std::slice::from_ref(body),
                        loop_cont,
                        frame_lid,
                        ctx,
                        active_spilled,
                        active_iv_guards,
                        out,
                    );
                    ctx.pop_scope();
                } else {
                    let cond = self.check_expr(cond_ast, Some(Ty::Bool), ctx);
                    let saved_ctx = clone_fn_ctx(ctx);
                    let mut then_body = Vec::new();
                    ctx.push_scope();
                    self.lower_stmts_cps(
                        env,
                        std::slice::from_ref(body),
                        loop_cont,
                        frame_lid,
                        ctx,
                        active_spilled,
                        active_iv_guards,
                        &mut then_body,
                    );
                    ctx.pop_scope();
                    restore_ctx_scopes(ctx, &saved_ctx);
                    let mut else_body = Vec::new();
                    self.invoke_cont(env, *after, frame_lid, ctx, active_spilled, active_iv_guards, &mut else_body);
                    out.push(Stmt::If {
                        cond,
                        then_body,
                        else_body,
                        then_braced: true,
                        else_braced: true,
                        span,
                    });
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_yield_point<'a>(
        &mut self,
        env: &mut LowerEnv<'a>,
        y: &'a YieldExpression<'a>,
        target: YieldTarget,
        resume_cont: Cont<'a>,
        frame_lid: LocalId,
        ctx: &mut FnCtx,
        active_spilled: &[SymId],
        active_iv_guards: &[LoopIvGuard<'a>],
        out: &mut Vec<Stmt>,
    ) {
        let plan = env.plan;
        let span = y.span.start;
        let Some(state_idx) = plan.yield_spans.iter().position(|&s| s == span) else {
            return;
        };
        let state_num = (state_idx + 1) as i32;

        // 1. Evaluate yielded effect expression against `plan.yield_ty`.
        let y_expr = if let Some(arg) = &y.argument {
            let e = self.check_expr(arg, Some(plan.yield_ty), ctx);
            self.expect_type(plan.yield_ty, e.ty, arg.span().start, "`yield` value");
            Some(e)
        } else {
            if !matches!(plan.yield_ty, Ty::Void | Ty::Error) {
                self.expect_type(plan.yield_ty, Ty::Void, span, "`yield` value");
            }
            None
        };

        // 2. Spill all currently in-scope spilled variables into `frame` & write `__pc = state_num`.
        for sv in &plan.spilled {
            if active_spilled.contains(&sv.sym)
                && let Some(lid) = ctx.lookup(sv.sym)
            {
                self.emit_spill_var(sv, lid, frame_lid, span, out);
            }
        }
        out.push(Stmt::BinaryWrite {
            kind: BinaryKind::I32,
            buf: Expr::unbranded(Ty::TypedArray(TaKind::U8), span, ExprKind::Local(frame_lid)),
            offset: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(4)),
            value: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(state_num)),
            unchecked: false,
            span,
        });

        // 3. Return `yieldStep(y_expr)`.
        let step_expr = self.make_yield_step_expr(plan, y_expr, span, ctx, out);
        out.push(Stmt::Return {
            value: Some(step_expr),
            span,
        });

        // 4. Build private resume helper `<name>__state_{state_num}` ONCE per unique yield site!
        if env.state_started[state_idx] {
            return;
        }
        env.state_started[state_idx] = true;

        let state_fn_id = plan.state_fn_ids[state_idx];
        let sig = self.fn_sigs[state_fn_id.0 as usize].clone();
        let prev_fn_name = std::mem::replace(&mut self.cur_fn_name, sig.name.clone());
        let (mut rctx, rparams) = self.init_fn_ctx_from_sig(&sig);
        let r_frame = rparams[0];
        let has_input = !matches!(plan.next_ty, Ty::Void | Ty::Error);
        let r_input_lid = if has_input { Some(rparams[1]) } else { None };
        let mut rbody = Vec::new();

        // Entry `requires(...)` on `env` buffers + non-trapping `frame.length` guard.
        self.emit_gen_requires_contracts(plan.env_requires.iter().copied(), &mut rctx, &mut rbody);
        self.emit_frame_len_guard(plan, r_frame, span, &mut rbody);

        // Reload all spilled variables live at this yield point from `frame`!
        let mut r_spilled_syms = active_spilled.to_vec();
        for sv in &plan.spilled {
            if active_spilled.contains(&sv.sym) {
                self.emit_reload_var(plan, sv, r_frame, span, &mut rctx, &mut rbody);
            }
        }

        // Auto-emit non-trapping resume guards for:
        // (a) Spilled parameter `Ranged<Lo, Hi>` bounds,
        // (b) Generator entry `requires(...)` clauses mentioning spilled scalars,
        // (c) Enclosing counted `for` loop IV bounds (`init <= iv < limit`, preventing forged-frame traps!).
        for sv in &plan.spilled {
            if active_spilled.contains(&sv.sym)
                && let Some((lo, hi)) = sv.range
                && let Some(lid) = rctx.lookup(sv.sym)
            {
                let v = Expr::unbranded(sv.ty, span, ExprKind::Local(lid));
                self.emit_ranged_resume_guard(plan, v, sv.ty, lo, hi, span, &mut rbody);
            }
        }
        for &req_ast in &plan.scalar_requires {
            let mut idents = rustc_hash::FxHashSet::default();
            crate::check_gen_sm_frame::collect_expr_root_idents(req_ast, &mut idents);
            if idents.iter().any(|n| plan.mutated_idents.contains(n)) {
                continue;
            }
            let cond = self.check_expr(req_ast, Some(Ty::Bool), &mut rctx);
            self.emit_non_trapping_guard(plan, cond, span, &mut rbody);
        }
        for ivg in active_iv_guards {
            if let Some(iv_lid) = rctx.lookup(ivg.iv_sym) {
                let init_e = self.check_expr(ivg.init_ast, Some(Ty::I32), &mut rctx);
                let lim_e = self.check_expr(ivg.limit_ast, Some(Ty::I32), &mut rctx);
                let ge_init = Expr::unbranded(
                    Ty::Bool,
                    span,
                    ExprKind::Bin {
                        op: BinOp::Ge,
                        left: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::Local(iv_lid))),
                        right: Box::new(init_e),
                    },
                );
                let cmp_lim = Expr::unbranded(
                    Ty::Bool,
                    span,
                    ExprKind::Bin {
                        op: if ivg.inclusive { BinOp::Le } else { BinOp::Lt },
                        left: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::Local(iv_lid))),
                        right: Box::new(lim_e.clone()),
                    },
                );
                let mut guard = Expr::unbranded(
                    Ty::Bool,
                    span,
                    ExprKind::Bin {
                        op: BinOp::And,
                        left: Box::new(ge_init),
                        right: Box::new(cmp_lim),
                    },
                );
                // If `step > 1` or `inclusive`, also guard `iv <= i32::MAX - step` so `iv + step` can NEVER overflow!
                if ivg.step > 1 || ivg.inclusive {
                    let max_iv = i32::MAX.saturating_sub(ivg.step);
                    let no_ovf = Expr::unbranded(
                        Ty::Bool,
                        span,
                        ExprKind::Bin {
                            op: BinOp::Le,
                            left: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::Local(iv_lid))),
                            right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(max_iv))),
                        },
                    );
                    guard = Expr::unbranded(
                        Ty::Bool,
                        span,
                        ExprKind::Bin {
                            op: BinOp::And,
                            left: Box::new(guard),
                            right: Box::new(no_ovf),
                        },
                    );
                }
                self.emit_non_trapping_guard(plan, guard, span, &mut rbody);
            }
        }

        // Bind the resume value `input` to the yield target!
        match target {
            YieldTarget::Discard => {}
            YieldTarget::Decl(Some((vname, vsym, is_const, annot_ty, dspan))) => {
                if let Some(in_lid) = r_input_lid {
                    if let Some(at) = annot_ty {
                        self.expect_type(at, plan.next_ty, dspan, "yield declaration");
                    }
                    let eff_ty = annot_ty.unwrap_or(plan.next_ty);
                    let vlid = rctx.add_local_with_mode(
                        vname,
                        vsym,
                        eff_ty,
                        is_const,
                        false,
                        ParamMode::In,
                        false,
                    );
                    rbody.push(Stmt::Let {
                        local: vlid,
                        init: Expr::unbranded(plan.next_ty, span, ExprKind::Local(in_lid)),
                        span,
                    });
                    if plan.spilled.iter().any(|s| s.sym == vsym) && !r_spilled_syms.contains(&vsym) {
                        r_spilled_syms.push(vsym);
                    }
                } else {
                    self.diags.error(
                        "IBX1003",
                        dspan,
                        format!("Cannot bind `yield` result to `{vname}` when generator `Next` type is `void`"),
                        "Specify a non-void third type argument `Generator<Y, R, N>` to receive resume values.",
                        "Use standalone `yield expr;` or declare `Generator<Y, R, NextTy>`.",
                    );
                }
            }
            YieldTarget::Decl(None) => {}
            YieldTarget::Assign(vsym, aspan) => {
                if let Some(in_lid) = r_input_lid {
                    if let Some(vlid) = rctx.lookup(vsym) {
                        let vdecl = rctx.local(vlid);
                        if vdecl.is_const {
                            let vname = vdecl.name.clone();
                            self.diags.error(
                                "IBX1008",
                                aspan,
                                format!("Cannot reassign `const` binding `{vname}` from `yield`"),
                                "`const` bindings are immutable.",
                                format!("Declare `let {vname}` if it needs to be updated across yields."),
                            );
                        } else {
                            let vty = vdecl.ty;
                            self.expect_type(vty, plan.next_ty, aspan, "yield assignment");
                            rbody.push(Stmt::Assign {
                                local: vlid,
                                value: Expr::unbranded(plan.next_ty, aspan, ExprKind::Local(in_lid)),
                                span: aspan,
                            });
                        }
                    } else {
                        self.diags.error(
                            "IBX1009",
                            aspan,
                            "Assignment target of `yield` is undeclared",
                            "Every variable assigned from `yield` must be declared in an enclosing scope.",
                            "Declare `let x: NextTy = ...;` before `x = yield ...;`.",
                        );
                    }
                } else {
                    self.diags.error(
                        "IBX1003",
                        aspan,
                        "Cannot assign `yield` result when generator `Next` type is `void`",
                        "Specify a non-void third type argument `Generator<Y, R, N>` to receive resume values.",
                        "Use standalone `yield expr;` or declare `Generator<Y, R, NextTy>`.",
                    );
                }
            }
        }

        // Continue lowering `resume_cont` inside `foo__state_{state_num}`!
        let mut r_iv_guards = active_iv_guards.to_vec();
        self.invoke_cont(
            env,
            resume_cont,
            r_frame,
            &mut rctx,
            &mut r_spilled_syms,
            &mut r_iv_guards,
            &mut rbody,
        );

        self.cur_fn_name = prev_fn_name;
        env.state_funcs[state_idx] = Some(self.finish_synth_fn(sig, rparams, rctx, rbody, plan.cert_req));
    }

    fn emit_gen_requires_contracts<'a>(
        &mut self,
        clauses: impl Iterator<Item = &'a Expression<'a>>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        for cond_ast in clauses {
            let prev = ctx.in_spec;
            ctx.in_spec = true;
            let cond = self.check_expr(cond_ast, Some(Ty::Bool), ctx);
            ctx.in_spec = prev;
            out.push(Stmt::Contract {
                kind: ContractKind::Requires,
                cond,
                label: None,
                span: cond_ast.span().start,
            });
        }
    }
}

enum YieldTarget {
    Discard,
    Decl(Option<(String, SymId, bool, Option<Ty>, u32)>),
    Assign(SymId, u32),
}

fn find_loop_break_cont<'a>(cont: &Cont<'a>) -> Option<(Cont<'a>, bool)> {
    match cont {
        Cont::ForNext { after, .. } => Some(((**after).clone(), true)),
        Cont::WhileNext { after, .. } => Some(((**after).clone(), false)),
        Cont::Seq { next, .. } | Cont::ExitScope { next, .. } => find_loop_break_cont(next),
        Cont::ImplicitReturn => None,
    }
}

fn find_loop_continue_cont<'a>(cont: &Cont<'a>) -> Option<Cont<'a>> {
    match cont {
        Cont::ForNext { .. } | Cont::WhileNext { .. } => Some(cont.clone()),
        Cont::Seq { next, .. } | Cont::ExitScope { next, .. } => find_loop_continue_cont(next),
        Cont::ImplicitReturn => None,
    }
}

fn stmt_contains_return_or_loop_jump(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_)
        | Statement::BreakStatement(_)
        | Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(stmt_contains_return_or_loop_jump),
        Statement::IfStatement(ifs) => {
            stmt_contains_return_or_loop_jump(&ifs.consequent)
                || ifs
                    .alternate
                    .as_ref()
                    .is_some_and(|a| stmt_contains_return_or_loop_jump(a))
        }
        _ => false,
    }
}
