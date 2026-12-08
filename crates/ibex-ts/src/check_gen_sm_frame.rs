//! Frame serialization (`BinaryRead`/`BinaryWrite`) and flat `Step` struct construction
//! helpers for Zero-Alloc Compiled State Machines (`LLP 0020.022`, split from `check_gen_sm_lower.rs`).

use oxc_ast::ast::*;
use oxc_span::GetSpan;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::check::{Checker, FnCtx};
use crate::check_expr::err_expr;
use crate::check_gen_sm::{PendingGenSm, ScalarLeaf, SpilledVar};
use crate::ir::{
    BinOp, BinaryKind, CastMode, CertReq, CountedFor, Expr, ExprKind, LocalId, LoopCert, Stmt, UnOp,
};
use crate::types::{Interner, ParamMode, SymId, TaKind, Ty};

impl Checker {
    pub(crate) fn emit_frame_len_guard(
        &self,
        plan: &PendingGenSm<'_>,
        frame_lid: LocalId,
        span: u32,
        out: &mut Vec<Stmt>,
    ) {
        let len_e = Expr::unbranded(
            Ty::I32,
            span,
            ExprKind::LengthGet {
                buf: Box::new(Expr::unbranded(
                    Ty::TypedArray(TaKind::U8),
                    span,
                    ExprKind::Local(frame_lid),
                )),
            },
        );
        let too_small = Expr::unbranded(
            Ty::Bool,
            span,
            ExprKind::Bin {
                op: BinOp::Lt,
                left: Box::new(len_e),
                right: Box::new(Expr::unbranded(
                    Ty::I32,
                    span,
                    ExprKind::LitI32(plan.frame_bytes as i32),
                )),
            },
        );
        out.push(Stmt::If {
            cond: too_small,
            then_body: vec![Stmt::Return {
                value: Some(self.make_invalid_step_expr(plan, span)),
                span,
            }],
            else_body: Vec::new(),
            then_braced: true,
            else_braced: false,
            span,
        });
    }

    pub(crate) fn emit_non_trapping_guard(
        &self,
        plan: &PendingGenSm<'_>,
        cond: Expr,
        span: u32,
        out: &mut Vec<Stmt>,
    ) {
        let negated = Expr::unbranded(
            Ty::Bool,
            span,
            ExprKind::Un {
                op: UnOp::Not,
                arg: Box::new(cond),
            },
        );
        out.push(Stmt::If {
            cond: negated,
            then_body: vec![Stmt::Return {
                value: Some(self.make_invalid_step_expr(plan, span)),
                span,
            }],
            else_body: Vec::new(),
            then_braced: true,
            else_braced: false,
            span,
        });
    }

    /// Deterministically zero `frame[4..frame_bytes]` on `<name>_start` so C11 stack-allocated
    /// checkpoint buffers never leak uninitialized bytes into inactive spilled slots or stored `R`.
    pub(crate) fn emit_gen_frame_zero_init(
        &mut self,
        plan: &PendingGenSm<'_>,
        frame_lid: LocalId,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        if plan.frame_bytes <= 4 {
            return;
        }
        let zname = format!("__ibx_zi_{}", ctx.locals.len());
        let zsym = self.interner.intern(&zname);
        let zlid = ctx.add_local_with_mode(zname, zsym, Ty::I32, false, false, ParamMode::In, false);
        out.push(Stmt::ForCounted(CountedFor {
            iv: zlid,
            iv_ty: Ty::I32,
            init: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(4)),
            limit: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(plan.frame_bytes as i32)),
            limit_buf: None,
            inclusive: false,
            step: 1,
            body: vec![Stmt::IndexAssign {
                buf: Expr::unbranded(Ty::TypedArray(TaKind::U8), span, ExprKind::Local(frame_lid)),
                index: Expr::unbranded(Ty::I32, span, ExprKind::Local(zlid)),
                value: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0)),
                unchecked: false,
                span,
            }],
            req: CertReq::default(),
            cert: LoopCert::default(),
            body_open_brace_end: None,
            span,
        }));
    }

    /// Emit a non-trapping resume range guard (`if (!(lo <= e && e <= hi)) return invalidStep;`)
    /// supporting `i32`, `u32`, and `i53` (`LLP 0020.022 §3.1`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn emit_ranged_resume_guard(
        &self,
        plan: &PendingGenSm<'_>,
        val: Expr,
        ty: Ty,
        lo: i128,
        hi: i128,
        span: u32,
        out: &mut Vec<Stmt>,
    ) {
        let lit = |v: i128| -> Option<Expr> {
            match ty {
                Ty::I32 => Some(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(v as i32))),
                Ty::U32 => Some(Expr::unbranded(Ty::U32, span, ExprKind::LitU32(v as u32))),
                Ty::I53 => Some(Expr::unbranded(Ty::I53, span, ExprKind::LitI53(v as i64))),
                _ => None,
            }
        };
        let (Some(lo_e), Some(hi_e)) = (lit(lo), lit(hi)) else {
            return;
        };
        let ge = Expr::unbranded(
            Ty::Bool,
            span,
            ExprKind::Bin {
                op: BinOp::Ge,
                left: Box::new(val.clone()),
                right: Box::new(lo_e),
            },
        );
        let le = Expr::unbranded(
            Ty::Bool,
            span,
            ExprKind::Bin {
                op: BinOp::Le,
                left: Box::new(val),
                right: Box::new(hi_e),
            },
        );
        let ok = Expr::unbranded(
            Ty::Bool,
            span,
            ExprKind::Bin {
                op: BinOp::And,
                left: Box::new(ge),
                right: Box::new(le),
            },
        );
        self.emit_non_trapping_guard(plan, ok, span, out);
    }

    pub(crate) fn emit_gen_done_return_ast(
        &mut self,
        plan: &PendingGenSm<'_>,
        frame_lid: LocalId,
        arg_ast: Option<&Expression<'_>>,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        let ret_val = if let Some(arg) = arg_ast {
            let e = self.check_expr(arg, Some(plan.ret_ty), ctx);
            self.expect_type(plan.ret_ty, e.ty, arg.span().start, "`return` value");
            Some(e)
        } else {
            if !matches!(plan.ret_ty, Ty::Void | Ty::Error) {
                self.expect_type(plan.ret_ty, Ty::Void, span, "`return` value");
            }
            None
        };
        self.emit_gen_done_return_expr(plan, frame_lid, ret_val, span, ctx, out);
    }

    /// Lower a pre-checked `return` payload expression into frame completion (`__pc = -1`, stored `R`)
    /// and a `doneStep` return.
    pub(crate) fn emit_gen_done_return_expr(
        &mut self,
        plan: &PendingGenSm<'_>,
        frame_lid: LocalId,
        ret_val: Option<Expr>,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        let ret_tmp = if let Some(rv) = ret_val {
            let tname = format!("__ibx_ret_{}", ctx.locals.len());
            let tsym = self.interner.intern(&tname);
            let tlid =
                ctx.add_local_with_mode(tname, tsym, plan.ret_ty, true, false, ParamMode::In, false);
            out.push(Stmt::Let {
                local: tlid,
                init: rv,
                span,
            });
            for leaf in &plan.r_leaves {
                let leaf_e = self.extract_leaf_expr(tlid, plan.ret_ty, leaf, span);
                self.emit_write_scalar_to_frame(
                    frame_lid,
                    leaf.frame_offset,
                    leaf.ty,
                    leaf_e,
                    span,
                    out,
                );
            }
            Some(Expr::unbranded(plan.ret_ty, span, ExprKind::Local(tlid)))
        } else {
            None
        };

        out.push(Stmt::BinaryWrite {
            kind: BinaryKind::I32,
            buf: Expr::unbranded(Ty::TypedArray(TaKind::U8), span, ExprKind::Local(frame_lid)),
            offset: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(4)),
            value: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(-1)),
            unchecked: false,
            span,
        });

        let step = self.make_done_step_expr(plan, ret_tmp, span, ctx, out);
        out.push(Stmt::Return {
            value: Some(step),
            span,
        });
    }

    /// Rewrite every `Stmt::Return` inside a yield-free statement block (such as yield-free
    /// `for`/`while`/`switch` checked with `ctx.ret_ty = plan.ret_ty`) into generator done-step returns!
    pub(crate) fn rewrite_gen_returns_in_stmts(
        &mut self,
        plan: &PendingGenSm<'_>,
        frame_lid: LocalId,
        stmts: Vec<Stmt>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        for s in stmts {
            match s {
                Stmt::Return { value, span } => {
                    self.emit_gen_done_return_expr(plan, frame_lid, value, span, ctx, out);
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    then_braced,
                    else_braced,
                    span,
                } => {
                    let mut tb = Vec::new();
                    self.rewrite_gen_returns_in_stmts(plan, frame_lid, then_body, ctx, &mut tb);
                    let mut eb = Vec::new();
                    self.rewrite_gen_returns_in_stmts(plan, frame_lid, else_body, ctx, &mut eb);
                    out.push(Stmt::If {
                        cond,
                        then_body: tb,
                        else_body: eb,
                        then_braced,
                        else_braced,
                        span,
                    });
                }
                Stmt::While {
                    cond,
                    body,
                    req,
                    body_open_brace_end,
                    span,
                } => {
                    let mut b = Vec::new();
                    self.rewrite_gen_returns_in_stmts(plan, frame_lid, body, ctx, &mut b);
                    out.push(Stmt::While {
                        cond,
                        body: b,
                        req,
                        body_open_brace_end,
                        span,
                    });
                }
                Stmt::ForCounted(mut cf) => {
                    let mut b = Vec::new();
                    let orig = std::mem::take(&mut cf.body);
                    self.rewrite_gen_returns_in_stmts(plan, frame_lid, orig, ctx, &mut b);
                    cf.body = b;
                    out.push(Stmt::ForCounted(cf));
                }
                Stmt::SwitchInt {
                    scrutinee,
                    arms,
                    default_body,
                    exhaustive_proved,
                    span,
                } => {
                    let mut new_arms = Vec::with_capacity(arms.len());
                    for (k, ab) in arms {
                        let mut nb = Vec::new();
                        self.rewrite_gen_returns_in_stmts(plan, frame_lid, ab, ctx, &mut nb);
                        new_arms.push((k, nb));
                    }
                    let mut nd = Vec::new();
                    self.rewrite_gen_returns_in_stmts(plan, frame_lid, default_body, ctx, &mut nd);
                    out.push(Stmt::SwitchInt {
                        scrutinee,
                        arms: new_arms,
                        default_body: nd,
                        exhaustive_proved,
                        span,
                    });
                }
                Stmt::SwitchUnion {
                    scrutinee,
                    union_id,
                    arms,
                    default_body,
                    has_default,
                    span,
                } => {
                    let mut new_arms = Vec::with_capacity(arms.len());
                    for mut a in arms {
                        let mut nb = Vec::new();
                        let orig = std::mem::take(&mut a.body);
                        self.rewrite_gen_returns_in_stmts(plan, frame_lid, orig, ctx, &mut nb);
                        a.body = nb;
                        new_arms.push(a);
                    }
                    let mut nd = Vec::new();
                    self.rewrite_gen_returns_in_stmts(plan, frame_lid, default_body, ctx, &mut nd);
                    out.push(Stmt::SwitchUnion {
                        scrutinee,
                        union_id,
                        arms: new_arms,
                        default_body: nd,
                        has_default,
                        span,
                    });
                }
                other => out.push(other),
            }
        }
    }

    pub(crate) fn emit_spill_var(
        &self,
        sv: &SpilledVar,
        lid: LocalId,
        frame_lid: LocalId,
        span: u32,
        out: &mut Vec<Stmt>,
    ) {
        for leaf in &sv.leaves {
            let e = self.extract_leaf_expr(lid, sv.ty, leaf, span);
            self.emit_write_scalar_to_frame(frame_lid, leaf.frame_offset, leaf.ty, e, span, out);
        }
    }

    pub(crate) fn emit_reload_var(
        &mut self,
        plan: &PendingGenSm<'_>,
        sv: &SpilledVar,
        frame_lid: LocalId,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        let init = if let Ty::Struct(sid) = sv.ty {
            let sdef = self.types.struct_def(sid).clone();
            let mut fields = Vec::with_capacity(sv.leaves.len());
            for (fi, leaf) in sv.leaves.iter().enumerate() {
                let mut fe = self.emit_read_scalar_from_frame(
                    plan,
                    frame_lid,
                    leaf.frame_offset,
                    leaf.ty,
                    span,
                    ctx,
                    out,
                );
                if let Some(fld) = sdef.fields.get(fi) {
                    if let Some((lo, hi)) = fld.range {
                        let tmp_name = format!("__ibx_rf_{}", ctx.locals.len());
                        let tmp_sym = self.interner.intern(&tmp_name);
                        let tmp_lid = ctx.add_local_with_mode(tmp_name, tmp_sym, leaf.ty, true, false, ParamMode::In, false);
                        out.push(Stmt::Let { local: tmp_lid, init: fe, span });
                        fe = Expr::branded(leaf.ty, span, ExprKind::Local(tmp_lid), fld.brand);
                        self.emit_ranged_resume_guard(plan, fe.clone(), leaf.ty, lo, hi, span, out);
                    } else if fld.brand.is_some() {
                        fe.brand = fld.brand;
                    }
                }
                fields.push(fe);
            }
            Expr::branded(
                Ty::Struct(sid),
                span,
                ExprKind::StructLit {
                    struct_id: sid,
                    eval_order: (0..fields.len()).collect(),
                    fields,
                },
                sv.brand,
            )
        } else if let Some(leaf) = sv.leaves.first() {
            let mut fe = self.emit_read_scalar_from_frame(
                plan,
                frame_lid,
                leaf.frame_offset,
                leaf.ty,
                span,
                ctx,
                out,
            );
            fe.brand = sv.brand;
            fe
        } else {
            err_expr(span)
        };
        let lid = ctx.add_local_with_mode(
            sv.name.clone(),
            sv.sym,
            sv.ty,
            sv.is_const,
            false,
            ParamMode::In,
            false,
        );
        ctx.locals[lid.0 as usize].brand = sv.brand;
        ctx.locals[lid.0 as usize].range = sv.range;
        if let Some(b) = sv.brand {
            ctx.local_brands.insert(lid, b);
        }
        out.push(Stmt::Let {
            local: lid,
            init,
            span,
        });
    }

    pub(crate) fn emit_reload_stored_r(
        &mut self,
        plan: &PendingGenSm<'_>,
        frame_lid: LocalId,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> Option<Expr> {
        if matches!(plan.ret_ty, Ty::Void | Ty::Error) {
            return None;
        }
        if let Ty::Struct(sid) = plan.ret_ty {
            let sdef = self.types.struct_def(sid).clone();
            let mut fields = Vec::with_capacity(plan.r_leaves.len());
            for (fi, leaf) in plan.r_leaves.iter().enumerate() {
                let mut fe = self.emit_read_scalar_from_frame(
                    plan,
                    frame_lid,
                    leaf.frame_offset,
                    leaf.ty,
                    span,
                    ctx,
                    out,
                );
                if let Some(fld) = sdef.fields.get(fi) {
                    if let Some((lo, hi)) = fld.range {
                        let tmp_name = format!("__ibx_rr_{}", ctx.locals.len());
                        let tmp_sym = self.interner.intern(&tmp_name);
                        let tmp_lid = ctx.add_local_with_mode(tmp_name, tmp_sym, leaf.ty, true, false, ParamMode::In, false);
                        out.push(Stmt::Let { local: tmp_lid, init: fe, span });
                        fe = Expr::branded(leaf.ty, span, ExprKind::Local(tmp_lid), fld.brand);
                        self.emit_ranged_resume_guard(plan, fe.clone(), leaf.ty, lo, hi, span, out);
                    } else if fld.brand.is_some() {
                        fe.brand = fld.brand;
                    }
                }
                fields.push(fe);
            }
            Some(Expr::unbranded(
                Ty::Struct(sid),
                span,
                ExprKind::StructLit {
                    struct_id: sid,
                    eval_order: (0..fields.len()).collect(),
                    fields,
                },
            ))
        } else {
            let leaf = plan.r_leaves.first()?;
            Some(self.emit_read_scalar_from_frame(
                plan,
                frame_lid,
                leaf.frame_offset,
                leaf.ty,
                span,
                ctx,
                out,
            ))
        }
    }

    pub(crate) fn extract_leaf_expr(
        &self,
        lid: LocalId,
        parent_ty: Ty,
        leaf: &ScalarLeaf,
        span: u32,
    ) -> Expr {
        let base = Expr::unbranded(parent_ty, span, ExprKind::Local(lid));
        if let (Ty::Struct(struct_id), Some(fi)) = (parent_ty, leaf.struct_field_idx) {
            Expr::unbranded(
                leaf.ty,
                span,
                ExprKind::FieldGet {
                    base: Box::new(base),
                    struct_id,
                    field_idx: fi,
                },
            )
        } else {
            base
        }
    }

    pub(crate) fn emit_write_scalar_to_frame(
        &self,
        frame_lid: LocalId,
        offset: u32,
        ty: Ty,
        val: Expr,
        span: u32,
        out: &mut Vec<Stmt>,
    ) {
        let buf = Expr::unbranded(Ty::TypedArray(TaKind::U8), span, ExprKind::Local(frame_lid));
        let off = Expr::unbranded(Ty::I32, span, ExprKind::LitI32(offset as i32));
        match ty {
            Ty::Bool => {
                let byte_val = Expr::unbranded(
                    Ty::I32,
                    span,
                    ExprKind::Ternary {
                        cond: Box::new(val),
                        then_expr: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(1))),
                        else_expr: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0))),
                    },
                );
                out.push(Stmt::IndexAssign {
                    buf,
                    index: off,
                    value: byte_val,
                    unchecked: false,
                    span,
                });
            }
            Ty::I32 => out.push(Stmt::BinaryWrite { kind: BinaryKind::I32, buf, offset: off, value: val, unchecked: false, span }),
            Ty::U32 => out.push(Stmt::BinaryWrite { kind: BinaryKind::U32, buf, offset: off, value: val, unchecked: false, span }),
            Ty::I64 => out.push(Stmt::BinaryWrite { kind: BinaryKind::I64, buf, offset: off, value: val, unchecked: false, span }),
            Ty::U64 => out.push(Stmt::BinaryWrite { kind: BinaryKind::U64, buf, offset: off, value: val, unchecked: false, span }),
            Ty::F64 => out.push(Stmt::BinaryWrite { kind: BinaryKind::F64, buf, offset: off, value: val, unchecked: false, span }),
            Ty::I53 => {
                let as_i64 = Expr::unbranded(
                    Ty::I64,
                    span,
                    ExprKind::Cast {
                        to: Ty::I64,
                        arg: Box::new(val),
                        mode: CastMode::Wrap,
                    },
                );
                out.push(Stmt::BinaryWrite { kind: BinaryKind::I64, buf, offset: off, value: as_i64, unchecked: false, span });
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn emit_read_scalar_from_frame(
        &mut self,
        plan: &PendingGenSm<'_>,
        frame_lid: LocalId,
        offset: u32,
        ty: Ty,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> Expr {
        let buf = Expr::unbranded(Ty::TypedArray(TaKind::U8), span, ExprKind::Local(frame_lid));
        let off = Expr::unbranded(Ty::I32, span, ExprKind::LitI32(offset as i32));
        match ty {
            Ty::Bool => {
                let b = Expr::unbranded(
                    Ty::I32,
                    span,
                    ExprKind::IndexGet {
                        buf: Box::new(buf),
                        index: Box::new(off),
                        unchecked: false,
                    },
                );
                Expr::unbranded(
                    Ty::Bool,
                    span,
                    ExprKind::Bin {
                        op: BinOp::Neq,
                        left: Box::new(b),
                        right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0))),
                    },
                )
            }
            Ty::I32 => Expr::unbranded(Ty::I32, span, ExprKind::BinaryRead { kind: BinaryKind::I32, buf: Box::new(buf), offset: Box::new(off), unchecked: false }),
            Ty::U32 => Expr::unbranded(Ty::U32, span, ExprKind::BinaryRead { kind: BinaryKind::U32, buf: Box::new(buf), offset: Box::new(off), unchecked: false }),
            Ty::I64 => Expr::unbranded(Ty::I64, span, ExprKind::BinaryRead { kind: BinaryKind::I64, buf: Box::new(buf), offset: Box::new(off), unchecked: false }),
            Ty::U64 => Expr::unbranded(Ty::U64, span, ExprKind::BinaryRead { kind: BinaryKind::U64, buf: Box::new(buf), offset: Box::new(off), unchecked: false }),
            Ty::F64 => Expr::unbranded(Ty::F64, span, ExprKind::BinaryRead { kind: BinaryKind::F64, buf: Box::new(buf), offset: Box::new(off), unchecked: false }),
            Ty::I53 => {
                let tname = format!("__ibx_i53_{}", ctx.locals.len());
                let tsym = self.interner.intern(&tname);
                let tlid =
                    ctx.add_local_with_mode(tname, tsym, Ty::I64, true, false, ParamMode::In, false);
                out.push(Stmt::Let {
                    local: tlid,
                    init: Expr::unbranded(
                        Ty::I64,
                        span,
                        ExprKind::BinaryRead {
                            kind: BinaryKind::I64,
                            buf: Box::new(buf),
                            offset: Box::new(off),
                            unchecked: false,
                        },
                    ),
                    span,
                });
                let ge = Expr::unbranded(
                    Ty::Bool,
                    span,
                    ExprKind::Bin {
                        op: BinOp::Ge,
                        left: Box::new(Expr::unbranded(Ty::I64, span, ExprKind::Local(tlid))),
                        right: Box::new(Expr::unbranded(Ty::I64, span, ExprKind::LitI64(-9_007_199_254_740_991))),
                    },
                );
                let le = Expr::unbranded(
                    Ty::Bool,
                    span,
                    ExprKind::Bin {
                        op: BinOp::Le,
                        left: Box::new(Expr::unbranded(Ty::I64, span, ExprKind::Local(tlid))),
                        right: Box::new(Expr::unbranded(Ty::I64, span, ExprKind::LitI64(9_007_199_254_740_991))),
                    },
                );
                let ok = Expr::unbranded(
                    Ty::Bool,
                    span,
                    ExprKind::Bin {
                        op: BinOp::And,
                        left: Box::new(ge),
                        right: Box::new(le),
                    },
                );
                self.emit_non_trapping_guard(plan, ok, span, out);
                Expr::unbranded(
                    Ty::I53,
                    span,
                    ExprKind::Cast {
                        to: Ty::I53,
                        arg: Box::new(Expr::unbranded(Ty::I64, span, ExprKind::Local(tlid))),
                        mode: CastMode::Checked { unchecked: true },
                    },
                )
            }
            _ => zero_scalar_expr(ty, span),
        }
    }

    pub(crate) fn make_invalid_step_expr(&self, plan: &PendingGenSm<'_>, span: u32) -> Expr {
        let mut fields = Vec::with_capacity(1 + plan.y_leaves.len() + plan.r_leaves.len());
        fields.push(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(-1)));
        for yl in &plan.y_leaves {
            fields.push(zero_scalar_expr(yl.ty, span));
        }
        for rl in &plan.r_leaves {
            fields.push(zero_scalar_expr(rl.ty, span));
        }
        Expr::unbranded(
            Ty::Struct(plan.step_sid),
            span,
            ExprKind::StructLit {
                struct_id: plan.step_sid,
                eval_order: (0..fields.len()).collect(),
                fields,
            },
        )
    }

    pub(crate) fn make_yield_step_expr(
        &mut self,
        plan: &PendingGenSm<'_>,
        y_expr: Option<Expr>,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> Expr {
        let mut fields = Vec::with_capacity(1 + plan.y_leaves.len() + plan.r_leaves.len());
        fields.push(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0)));
        if let Some(ye) = y_expr {
            if matches!(plan.yield_ty, Ty::Struct(_)) {
                let tname = format!("__ibx_y_{}", ctx.locals.len());
                let tsym = self.interner.intern(&tname);
                let tlid =
                    ctx.add_local_with_mode(tname, tsym, plan.yield_ty, true, false, ParamMode::In, false);
                out.push(Stmt::Let { local: tlid, init: ye, span });
                for yl in &plan.y_leaves {
                    fields.push(self.extract_leaf_expr(tlid, plan.yield_ty, yl, span));
                }
            } else {
                fields.push(ye);
            }
        }
        for rl in &plan.r_leaves {
            fields.push(zero_scalar_expr(rl.ty, span));
        }
        Expr::unbranded(
            Ty::Struct(plan.step_sid),
            span,
            ExprKind::StructLit {
                struct_id: plan.step_sid,
                eval_order: (0..fields.len()).collect(),
                fields,
            },
        )
    }

    pub(crate) fn make_done_step_expr(
        &mut self,
        plan: &PendingGenSm<'_>,
        r_expr: Option<Expr>,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> Expr {
        let mut fields = Vec::with_capacity(1 + plan.y_leaves.len() + plan.r_leaves.len());
        fields.push(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(1)));
        for yl in &plan.y_leaves {
            fields.push(zero_scalar_expr(yl.ty, span));
        }
        if let Some(re) = r_expr {
            if matches!(plan.ret_ty, Ty::Struct(_)) {
                let tname = format!("__ibx_r_{}", ctx.locals.len());
                let tsym = self.interner.intern(&tname);
                let tlid =
                    ctx.add_local_with_mode(tname, tsym, plan.ret_ty, true, false, ParamMode::In, false);
                out.push(Stmt::Let { local: tlid, init: re, span });
                for rl in &plan.r_leaves {
                    fields.push(self.extract_leaf_expr(tlid, plan.ret_ty, rl, span));
                }
            } else {
                fields.push(re);
            }
        }
        Expr::unbranded(
            Ty::Struct(plan.step_sid),
            span,
            ExprKind::StructLit {
                struct_id: plan.step_sid,
                eval_order: (0..fields.len()).collect(),
                fields,
            },
        )
    }
}

pub(crate) fn zero_scalar_expr(ty: Ty, span: u32) -> Expr {
    match ty {
        Ty::Bool => Expr::unbranded(Ty::Bool, span, ExprKind::LitBool(false)),
        Ty::I32 => Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0)),
        Ty::U32 => Expr::unbranded(Ty::U32, span, ExprKind::LitU32(0)),
        Ty::I53 => Expr::unbranded(Ty::I53, span, ExprKind::LitI53(0)),
        Ty::I64 => Expr::unbranded(Ty::I64, span, ExprKind::LitI64(0)),
        Ty::U64 => Expr::unbranded(Ty::U64, span, ExprKind::LitU64(0)),
        Ty::F64 => Expr::unbranded(Ty::F64, span, ExprKind::LitF64(0.0)),
        _ => Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0)),
    }
}

pub(crate) fn expr_creates_non_spill_handle(mut expr: &Expression<'_>) -> bool {
    while let Expression::ParenthesizedExpression(p) = expr {
        expr = &p.expression;
    }
    match expr {
        Expression::CallExpression(c) => match &c.callee {
            Expression::Identifier(id) => matches!(
                id.name.as_str(),
                "openU8Arena"
                    | "openI32Arena"
                    | "openU32Arena"
                    | "openF64Arena"
                    | "arenaAlloc"
                    | "openStructView"
                    | "openPackedStructView"
                    | "openSlab"
                    | "strSlice"
            ),
            Expression::StaticMemberExpression(m) => m.property.name == "subarray",
            _ => false,
        },
        Expression::NewExpression(_) => true,
        _ => false,
    }
}

pub(crate) fn collect_expr_mutated_idents(expr: &Expression<'_>, out: &mut HashSet<String>) {
    match expr {
        Expression::AssignmentExpression(ae) => {
            if let AssignmentTarget::AssignmentTargetIdentifier(id) = &ae.left {
                out.insert(id.name.to_string());
            }
            collect_expr_mutated_idents(&ae.right, out);
        }
        Expression::UpdateExpression(u) => {
            if let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument {
                out.insert(id.name.to_string());
            }
        }
        Expression::ParenthesizedExpression(p) => collect_expr_mutated_idents(&p.expression, out),
        Expression::BinaryExpression(b) => {
            collect_expr_mutated_idents(&b.left, out);
            collect_expr_mutated_idents(&b.right, out);
        }
        Expression::LogicalExpression(l) => {
            collect_expr_mutated_idents(&l.left, out);
            collect_expr_mutated_idents(&l.right, out);
        }
        Expression::ConditionalExpression(c) => {
            collect_expr_mutated_idents(&c.test, out);
            collect_expr_mutated_idents(&c.consequent, out);
            collect_expr_mutated_idents(&c.alternate, out);
        }
        _ => {}
    }
}

pub(crate) fn infer_simple_scalar_ty(expr: &Expression<'_>) -> Option<Ty> {
    match expr {
        Expression::NumericLiteral(n) => {
            if n.value.fract() == 0.0 && n.value >= i32::MIN as f64 && n.value <= i32::MAX as f64 {
                Some(Ty::I32)
            } else {
                Some(Ty::F64)
            }
        }
        Expression::BooleanLiteral(_) => Some(Ty::Bool),
        Expression::BigIntLiteral(_) => Some(Ty::I64),
        Expression::UnaryExpression(u)
            if matches!(u.operator, UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus | UnaryOperator::BitwiseNot) =>
        {
            infer_simple_scalar_ty(&u.argument)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => Some(Ty::Bool),
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::BitwiseOR => Some(Ty::I32),
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::ShiftRightZeroFill => Some(Ty::U32),
        Expression::CallExpression(c) => {
            if let Expression::Identifier(id) = &c.callee {
                match id.name.as_str() {
                    "i32" | "i32Wrap" | "idiv" | "imod" => Some(Ty::I32),
                    "u32" | "u32Wrap" | "udiv" | "umod" => Some(Ty::U32),
                    "i53" | "idiv53" | "imod53" => Some(Ty::I53),
                    "i64" | "i64Wrap" => Some(Ty::I64),
                    "u64" | "u64Wrap" => Some(Ty::U64),
                    "f64" => Some(Ty::F64),
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn collect_expr_root_idents(expr: &Expression<'_>, out: &mut HashSet<String>) {
    match expr {
        Expression::Identifier(id) => {
            out.insert(id.name.to_string());
        }
        Expression::ParenthesizedExpression(p) => collect_expr_root_idents(&p.expression, out),
        Expression::UnaryExpression(u) => collect_expr_root_idents(&u.argument, out),
        Expression::UpdateExpression(u) => {
            if let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument {
                out.insert(id.name.to_string());
            }
        }
        Expression::BinaryExpression(b) => {
            collect_expr_root_idents(&b.left, out);
            collect_expr_root_idents(&b.right, out);
        }
        Expression::LogicalExpression(l) => {
            collect_expr_root_idents(&l.left, out);
            collect_expr_root_idents(&l.right, out);
        }
        Expression::ConditionalExpression(c) => {
            collect_expr_root_idents(&c.test, out);
            collect_expr_root_idents(&c.consequent, out);
            collect_expr_root_idents(&c.alternate, out);
        }
        Expression::StaticMemberExpression(m) => collect_expr_root_idents(&m.object, out),
        Expression::ComputedMemberExpression(m) => {
            collect_expr_root_idents(&m.object, out);
            collect_expr_root_idents(&m.expression, out);
        }
        Expression::CallExpression(c) => {
            if !matches!(c.callee, Expression::Identifier(_)) {
                collect_expr_root_idents(&c.callee, out);
            }
            for a in &c.arguments {
                if let Some(ae) = a.as_expression() {
                    collect_expr_root_idents(ae, out);
                }
            }
        }
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    collect_expr_root_idents(&p.value, out);
                }
            }
        }
        Expression::AssignmentExpression(a) => {
            match &a.left {
                AssignmentTarget::AssignmentTargetIdentifier(id) => {
                    out.insert(id.name.to_string());
                }
                AssignmentTarget::ComputedMemberExpression(m) => {
                    collect_expr_root_idents(&m.object, out);
                    collect_expr_root_idents(&m.expression, out);
                }
                AssignmentTarget::StaticMemberExpression(m) => {
                    collect_expr_root_idents(&m.object, out);
                }
                _ => {}
            }
            collect_expr_root_idents(&a.right, out);
        }
        _ => {}
    }
}

pub(crate) fn collect_stmt_root_idents(stmt: &Statement<'_>, out: &mut HashSet<String>) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_stmt_root_idents(s, out);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    collect_expr_root_idents(init, out);
                }
            }
        }
        Statement::ExpressionStatement(es) => collect_expr_root_idents(&es.expression, out),
        Statement::IfStatement(ifs) => {
            collect_expr_root_idents(&ifs.test, out);
            collect_stmt_root_idents(&ifs.consequent, out);
            if let Some(alt) = &ifs.alternate {
                collect_stmt_root_idents(alt, out);
            }
        }
        Statement::ForStatement(fs) => {
            if let Some(t) = &fs.test {
                collect_expr_root_idents(t, out);
            }
            if let Some(u) = &fs.update {
                collect_expr_root_idents(u, out);
            }
            collect_stmt_root_idents(&fs.body, out);
        }
        Statement::WhileStatement(ws) => {
            collect_expr_root_idents(&ws.test, out);
            collect_stmt_root_idents(&ws.body, out);
        }
        Statement::ReturnStatement(r) => {
            if let Some(a) = &r.argument {
                collect_expr_root_idents(a, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn parse_yielding_counted_for<'a>(
    fs: &'a ForStatement<'a>,
    interner: &mut Interner,
    mutated_idents: &HashSet<String>,
) -> Option<(String, SymId, &'a Expression<'a>, &'a Expression<'a>, bool, i32)> {
    let Some(ForStatementInit::VariableDeclaration(vd)) = &fs.init else {
        return None;
    };
    if vd.declarations.len() != 1 {
        return None;
    }
    let d = &vd.declarations[0];
    if let Some(ann) = &d.type_annotation {
        let is_i32 = matches!(
            &ann.type_annotation,
            TSType::TSTypeReference(tr)
                if tr.type_arguments.is_none()
                    && matches!(&tr.type_name, TSTypeName::IdentifierReference(r) if r.name == "i32")
        );
        if !is_i32 {
            return None;
        }
    }
    let id = d.id.get_binding_identifier()?;
    let init_ast = d.init.as_ref()?;
    let iv_name = id.name.to_string();
    let iv_sym = interner.intern(&iv_name);

    let Some(Expression::BinaryExpression(test)) = &fs.test else {
        return None;
    };
    let inclusive = match test.operator {
        BinaryOperator::LessThan => false,
        BinaryOperator::LessEqualThan => true,
        _ => return None,
    };
    let Expression::Identifier(lhs_id) = &test.left else {
        return None;
    };
    if lhs_id.name.as_str() != iv_name.as_str() {
        return None;
    }
    let limit_ast = &test.right;

    let mut body_muts = HashSet::default();
    collect_stmt_mutated_idents(&fs.body, &mut body_muts);
    if body_muts.contains(&iv_name) {
        return None;
    }
    let mut bound_idents = HashSet::default();
    collect_expr_root_idents(init_ast, &mut bound_idents);
    collect_expr_root_idents(limit_ast, &mut bound_idents);
    if bound_idents.iter().any(|n| mutated_idents.contains(n)) {
        return None;
    }

    let step = match fs.update.as_ref()? {
        Expression::UpdateExpression(u)
            if u.operator == UpdateOperator::Increment
                && matches!(&u.argument, SimpleAssignmentTarget::AssignmentTargetIdentifier(uid) if uid.name.as_str() == iv_name.as_str()) =>
        {
            1
        }
        Expression::AssignmentExpression(ae)
            if ae.operator == AssignmentOperator::Addition
                && matches!(&ae.left, AssignmentTarget::AssignmentTargetIdentifier(aid) if aid.name.as_str() == iv_name.as_str()) =>
        {
            crate::check_const::extract_const_i32_expr(&ae.right).filter(|&s| s > 0)?
        }
        _ => return None,
    };
    Some((iv_name, iv_sym, init_ast, limit_ast, inclusive, step))
}

fn collect_stmt_mutated_idents(stmt: &Statement<'_>, out: &mut HashSet<String>) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_stmt_mutated_idents(s, out);
            }
        }
        Statement::ExpressionStatement(es) => collect_expr_mutated_idents(&es.expression, out),
        Statement::IfStatement(ifs) => {
            collect_stmt_mutated_idents(&ifs.consequent, out);
            if let Some(alt) = &ifs.alternate {
                collect_stmt_mutated_idents(alt, out);
            }
        }
        Statement::ForStatement(fs) => collect_stmt_mutated_idents(&fs.body, out),
        Statement::WhileStatement(ws) => collect_stmt_mutated_idents(&ws.body, out),
        Statement::SwitchStatement(sw) => {
            for c in &sw.cases {
                for s in &c.consequent {
                    collect_stmt_mutated_idents(s, out);
                }
            }
        }
        _ => {}
    }
}

pub(crate) struct SavedCtxScopes {
    scopes: Vec<HashMap<SymId, LocalId>>,
    bundle_locals: Vec<HashMap<SymId, crate::check_view_bundle::LocalBundleBinding>>,
    arenas: Vec<HashMap<SymId, crate::check_arena::ArenaBinding>>,
    struct_views: Vec<HashMap<SymId, crate::check_struct_view::StructViewBinding>>,
    slab_cursors: Vec<HashMap<SymId, crate::check::SlabRowCursor>>,
    slab_layouts: Vec<HashMap<SymId, Vec<crate::check_v010::SlabLayoutEntry>>>,
    struct_view_layouts: Vec<HashMap<SymId, Vec<crate::check_struct_view::StructViewLayoutEntry>>>,
    string_keys: Vec<HashMap<SymId, Vec<Vec<u8>>>>,
}

pub(crate) fn clone_fn_ctx(ctx: &FnCtx) -> SavedCtxScopes {
    SavedCtxScopes {
        scopes: ctx.scopes.clone(),
        bundle_locals: ctx.bundle_locals.clone(),
        arenas: ctx.arenas.clone(),
        struct_views: ctx.struct_views.clone(),
        slab_cursors: ctx.slab_cursors.clone(),
        slab_layouts: ctx.slab_layouts.clone(),
        struct_view_layouts: ctx.struct_view_layouts.clone(),
        string_keys: ctx.string_keys.clone(),
    }
}

pub(crate) fn restore_ctx_scopes(ctx: &mut FnCtx, saved: &SavedCtxScopes) {
    ctx.scopes = saved.scopes.clone();
    ctx.bundle_locals = saved.bundle_locals.clone();
    ctx.arenas = saved.arenas.clone();
    ctx.struct_views = saved.struct_views.clone();
    ctx.slab_cursors = saved.slab_cursors.clone();
    ctx.slab_layouts = saved.slab_layouts.clone();
    ctx.struct_view_layouts = saved.struct_view_layouts.clone();
    ctx.string_keys = saved.string_keys.clone();
}
