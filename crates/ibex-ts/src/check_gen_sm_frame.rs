//! Frame serialization (`BinaryRead`/`BinaryWrite`) and flat `Step` struct construction
//! helpers for Zero-Alloc Compiled State Machines (`LLP 0020.022`, split from `check_gen_sm_lower.rs`).

use oxc_ast::ast::Expression;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx};
use crate::check_expr::err_expr;
use crate::check_gen_sm::{PendingGenSm, ScalarLeaf, SpilledVar};
use crate::ir::{BinaryKind, BinOp, CastMode, Expr, ExprKind, LocalId, Stmt, UnOp};
use crate::types::{ParamMode, TaKind, Ty};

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
            let mut fields = Vec::with_capacity(sv.leaves.len());
            for leaf in &sv.leaves {
                fields.push(self.emit_read_scalar_from_frame(
                    plan,
                    frame_lid,
                    leaf.frame_offset,
                    leaf.ty,
                    span,
                    ctx,
                    out,
                ));
            }
            Expr::unbranded(
                Ty::Struct(sid),
                span,
                ExprKind::StructLit {
                    struct_id: sid,
                    eval_order: (0..fields.len()).collect(),
                    fields,
                },
            )
        } else if let Some(leaf) = sv.leaves.first() {
            self.emit_read_scalar_from_frame(
                plan,
                frame_lid,
                leaf.frame_offset,
                leaf.ty,
                span,
                ctx,
                out,
            )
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
            let mut fields = Vec::with_capacity(plan.r_leaves.len());
            for leaf in &plan.r_leaves {
                fields.push(self.emit_read_scalar_from_frame(
                    plan,
                    frame_lid,
                    leaf.frame_offset,
                    leaf.ty,
                    span,
                    ctx,
                    out,
                ));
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
