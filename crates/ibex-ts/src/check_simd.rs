//! Portable fixed-width SIMD (`f32x4`, `i32x4`, `u8x16`) checker (`LLP 0020.013`).
//!
//! Enforces compile-time lane constants, typed buffer kinds, read-only / capture write fences
//! (`IBX1040`, `IBX1019`), and lowers all 45 portable SIMD intrinsics to `ExprKind::SimdLoad`,
//! `ExprKind::SimdOp`, and `Stmt::SimdStore`.

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx, extract_const_i32_expr};
use crate::check_expr::err_expr;
use crate::ir::*;
use crate::types::*;

impl Checker {
    /// Handle `f32x4Store`, `i32x4Store`, `u8x16Store` statements (`Stmt::SimdStore`).
    pub(crate) fn try_check_simd_store_stmt(
        &mut self,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let Expression::Identifier(id) = &c.callee else {
            return false;
        };
        let name = id.name.as_str();
        let Some(kind) = (match name {
            "f32x4Store" => Some(SimdKind::F32x4),
            "i32x4Store" => Some(SimdKind::I32x4),
            "u8x16Store" => Some(SimdKind::U8x16),
            _ => None,
        }) else {
            return false;
        };
        let span = c.span.start;
        if c.arguments.len() != 3 {
            self.diags.error(
                "IBX1010",
                span,
                format!("`{name}(buf, idx, val)` expects 3 arguments"),
                "SIMD store takes a mutable typed buffer, element index, and SIMD vector value.",
                format!("Call `{name}(buf, idx, vec)`."),
            );
            return true;
        }
        let buf = self.check_arg_v02(&c.arguments[0], None, ctx);
        if matches!(&buf.kind, ExprKind::Local(l) if ctx.locals[l.0 as usize].is_capture) {
            self.diags.error(
                "IBX1019",
                buf.span,
                format!("`{name}` cannot mutate captured outer buffer"),
                "Captured outer buffers are lifted as read-only `In<T>` views.",
                "Pass writable output buffers as explicit parameters.",
            );
            return true;
        }
        if self.is_readonly_buf(&buf, ctx) {
            self.diags.error(
                "IBX1040",
                buf.span,
                format!("`{name}` cannot write into read-only (`Readonly<T>` / `In<T>` / `ConstTable`) buffer"),
                "FDAVS forbids mutating read-only buffers.",
                "Pass a mutable `Out<T>` or `InOut<T>` buffer parameter.",
            );
            return true;
        }
        let want_buf_ty = Ty::TypedArray(kind.buf_kind());
        if buf.ty != want_buf_ty && buf.ty != Ty::Error {
            self.diags.error(
                "IBX1008",
                buf.span,
                format!(
                    "`{name}` requires `{}`, found `{}`",
                    want_buf_ty.display(&self.types),
                    buf.ty.display(&self.types)
                ),
                "SIMD stores write lanes directly into a matching mutable `TypedArray`.",
                format!("Pass a mutable `{}` buffer.", want_buf_ty.display(&self.types)),
            );
        }
        let index = self.check_arg_v02(&c.arguments[1], Some(Ty::I32), ctx);
        if !index.ty.is_index_int() && index.ty != Ty::Error {
            self.diags.error(
                "IBX1092",
                index.span,
                format!(
                    "`{name}` index must be `i32`/`u32`/`i53`, found `{}`",
                    index.ty.display(&self.types)
                ),
                "SIMD buffer indices must be 32/53-bit integers.",
                "Pass an `i32` or `u32` element index.",
            );
        }
        let want_val_ty = Ty::Simd(kind);
        let value = self.check_arg_v02(&c.arguments[2], Some(want_val_ty), ctx);
        self.expect_type(want_val_ty, value.ty, value.span, name);
        out.push(Stmt::SimdStore {
            kind,
            buf,
            index,
            value,
            unchecked: false,
            span,
        });
        true
    }

    /// Handle all portable SIMD expression intrinsics (`f32x4*`, `i32x4*`, `u8x16*`).
    pub(crate) fn try_check_simd_call(
        &mut self,
        cname: &str,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        let span = c.span.start;

        // Loads
        if let Some(kind) = match cname {
            "f32x4Load" => Some(SimdKind::F32x4),
            "i32x4Load" => Some(SimdKind::I32x4),
            "u8x16Load" => Some(SimdKind::U8x16),
            _ => None,
        } {
            if c.arguments.len() != 2 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(buf, idx)` expects 2 arguments"),
                    "SIMD load takes a buffer and starting element index.",
                    format!("Call `{cname}(buf, i)`."),
                );
                return Some(err_expr(span));
            }
            let buf = self.check_arg_v02(&c.arguments[0], None, ctx);
            let buf_ok = match kind {
                SimdKind::F32x4 => buf.ty == Ty::TypedArray(TaKind::F32),
                SimdKind::I32x4 => buf.ty == Ty::TypedArray(TaKind::I32),
                SimdKind::U8x16 => buf.ty.is_byte_source(),
            };
            if !buf_ok && buf.ty != Ty::Error {
                self.diags.error(
                    "IBX1008",
                    buf.span,
                    format!(
                        "`{cname}` incompatible buffer type `{}`",
                        buf.ty.display(&self.types)
                    ),
                    "SIMD loads require a matching element-typed buffer.",
                    format!("Pass a `{}` buffer.", Ty::TypedArray(kind.buf_kind()).display(&self.types)),
                );
            }
            let index = self.check_arg_v02(&c.arguments[1], Some(Ty::I32), ctx);
            if !index.ty.is_index_int() && index.ty != Ty::Error {
                self.diags.error(
                    "IBX1092",
                    index.span,
                    format!(
                        "`{cname}` index must be `i32`/`u32`/`i53`, found `{}`",
                        index.ty.display(&self.types)
                    ),
                    "SIMD buffer indices must be 32/53-bit integers.",
                    "Pass an `i32` or `u32` element index.",
                );
            }
            return Some(Expr::unbranded(
                Ty::Simd(kind),
                span,
                ExprKind::SimdLoad {
                    kind,
                    buf: Box::new(buf),
                    index: Box::new(index),
                    unchecked: false,
                },
            ));
        }

        // Lane extractions (require compile-time constant lane index `0..lanes`).
        if let Some((kind, ret_ty)) = match cname {
            "f32x4Lane" => Some((SimdKind::F32x4, Ty::F64)),
            "i32x4Lane" => Some((SimdKind::I32x4, Ty::I32)),
            "u8x16Lane" => Some((SimdKind::U8x16, Ty::I32)),
            _ => None,
        } {
            if c.arguments.len() != 2 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(v, lane)` expects 2 arguments"),
                    "SIMD lane extraction requires a vector and a compile-time constant lane index.",
                    format!("Call `{cname}(v, 0)`."),
                );
                return Some(err_expr(span));
            }
            let v = self.check_arg_v02(&c.arguments[0], Some(Ty::Simd(kind)), ctx);
            self.expect_type(Ty::Simd(kind), v.ty, v.span, cname);
            let max_lane = kind.lanes() as i32;
            let lane_val = c.arguments[1]
                .as_expression()
                .and_then(extract_const_i32_expr);
            let Some(lane) = lane_val.filter(|&l| l >= 0 && l < max_lane) else {
                self.diags.error(
                    "IBX1008",
                    c.arguments[1].span().start,
                    format!("`{cname}` lane index must be a compile-time constant integer in `0..{}`", max_lane - 1),
                    "Hardware SIMD extract-lane instructions encode the lane index as an immediate.",
                    format!("Pass an integer literal in `0..={}`.", max_lane - 1),
                );
                return Some(err_expr(span));
            };
            let op = match kind {
                SimdKind::F32x4 => SimdOp::F32x4Lane(lane as u8),
                SimdKind::I32x4 => SimdOp::I32x4Lane(lane as u8),
                SimdKind::U8x16 => SimdOp::U8x16Lane(lane as u8),
            };
            return Some(Expr::unbranded(ret_ty, span, ExprKind::SimdOp { op, args: vec![v] }));
        }

        // Stores used in expression position -> clear diagnostic.
        if matches!(cname, "f32x4Store" | "i32x4Store" | "u8x16Store") {
            self.diags.error(
                "IBX1010",
                span,
                format!("`{cname}` returns `void` and must be called as a standalone statement"),
                "SIMD stores mutate the target buffer in place and produce no value.",
                format!("Call `{cname}(buf, idx, v);` as its own statement."),
            );
            return Some(err_expr(span));
        }

        // Vector expression operations (splat, make, arithmetic, bitwise, compare, select, sum, bitmask).
        let (op, arg_tys, ret_ty): (SimdOp, &[Ty], Ty) = match cname {
            "f32x4Splat" => (SimdOp::F32x4Splat, &[Ty::F64], Ty::Simd(SimdKind::F32x4)),
            "f32x4Make" => (
                SimdOp::F32x4Make,
                &[Ty::F64, Ty::F64, Ty::F64, Ty::F64],
                Ty::Simd(SimdKind::F32x4),
            ),
            "f32x4Add" => (
                SimdOp::F32x4Add,
                &[Ty::Simd(SimdKind::F32x4), Ty::Simd(SimdKind::F32x4)],
                Ty::Simd(SimdKind::F32x4),
            ),
            "f32x4Sub" => (
                SimdOp::F32x4Sub,
                &[Ty::Simd(SimdKind::F32x4), Ty::Simd(SimdKind::F32x4)],
                Ty::Simd(SimdKind::F32x4),
            ),
            "f32x4Mul" => (
                SimdOp::F32x4Mul,
                &[Ty::Simd(SimdKind::F32x4), Ty::Simd(SimdKind::F32x4)],
                Ty::Simd(SimdKind::F32x4),
            ),
            "f32x4Div" => (
                SimdOp::F32x4Div,
                &[Ty::Simd(SimdKind::F32x4), Ty::Simd(SimdKind::F32x4)],
                Ty::Simd(SimdKind::F32x4),
            ),
            "f32x4Neg" => (SimdOp::F32x4Neg, &[Ty::Simd(SimdKind::F32x4)], Ty::Simd(SimdKind::F32x4)),
            "f32x4Abs" => (SimdOp::F32x4Abs, &[Ty::Simd(SimdKind::F32x4)], Ty::Simd(SimdKind::F32x4)),
            "f32x4Sqrt" => (SimdOp::F32x4Sqrt, &[Ty::Simd(SimdKind::F32x4)], Ty::Simd(SimdKind::F32x4)),
            "f32x4Min" => (
                SimdOp::F32x4Min,
                &[Ty::Simd(SimdKind::F32x4), Ty::Simd(SimdKind::F32x4)],
                Ty::Simd(SimdKind::F32x4),
            ),
            "f32x4Max" => (
                SimdOp::F32x4Max,
                &[Ty::Simd(SimdKind::F32x4), Ty::Simd(SimdKind::F32x4)],
                Ty::Simd(SimdKind::F32x4),
            ),
            "f32x4Sum" => (SimdOp::F32x4Sum, &[Ty::Simd(SimdKind::F32x4)], Ty::F64),

            "i32x4Splat" => (SimdOp::I32x4Splat, &[Ty::I32], Ty::Simd(SimdKind::I32x4)),
            "i32x4Make" => (
                SimdOp::I32x4Make,
                &[Ty::I32, Ty::I32, Ty::I32, Ty::I32],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4AddWrap" => (
                SimdOp::I32x4AddWrap,
                &[Ty::Simd(SimdKind::I32x4), Ty::Simd(SimdKind::I32x4)],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4SubWrap" => (
                SimdOp::I32x4SubWrap,
                &[Ty::Simd(SimdKind::I32x4), Ty::Simd(SimdKind::I32x4)],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4MulWrap" => (
                SimdOp::I32x4MulWrap,
                &[Ty::Simd(SimdKind::I32x4), Ty::Simd(SimdKind::I32x4)],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4NegWrap" => (SimdOp::I32x4NegWrap, &[Ty::Simd(SimdKind::I32x4)], Ty::Simd(SimdKind::I32x4)),
            "i32x4And" => (
                SimdOp::I32x4And,
                &[Ty::Simd(SimdKind::I32x4), Ty::Simd(SimdKind::I32x4)],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4Or" => (
                SimdOp::I32x4Or,
                &[Ty::Simd(SimdKind::I32x4), Ty::Simd(SimdKind::I32x4)],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4Xor" => (
                SimdOp::I32x4Xor,
                &[Ty::Simd(SimdKind::I32x4), Ty::Simd(SimdKind::I32x4)],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4Min" => (
                SimdOp::I32x4Min,
                &[Ty::Simd(SimdKind::I32x4), Ty::Simd(SimdKind::I32x4)],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4Max" => (
                SimdOp::I32x4Max,
                &[Ty::Simd(SimdKind::I32x4), Ty::Simd(SimdKind::I32x4)],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4Eq" => (
                SimdOp::I32x4Eq,
                &[Ty::Simd(SimdKind::I32x4), Ty::Simd(SimdKind::I32x4)],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4Lt" => (
                SimdOp::I32x4Lt,
                &[Ty::Simd(SimdKind::I32x4), Ty::Simd(SimdKind::I32x4)],
                Ty::Simd(SimdKind::I32x4),
            ),
            "i32x4Select" => (
                SimdOp::I32x4Select,
                &[
                    Ty::Simd(SimdKind::I32x4),
                    Ty::Simd(SimdKind::I32x4),
                    Ty::Simd(SimdKind::I32x4),
                ],
                Ty::Simd(SimdKind::I32x4),
            ),

            "u8x16Splat" => (SimdOp::U8x16Splat, &[Ty::I32], Ty::Simd(SimdKind::U8x16)),
            "u8x16AddWrap" => (
                SimdOp::U8x16AddWrap,
                &[Ty::Simd(SimdKind::U8x16), Ty::Simd(SimdKind::U8x16)],
                Ty::Simd(SimdKind::U8x16),
            ),
            "u8x16SubWrap" => (
                SimdOp::U8x16SubWrap,
                &[Ty::Simd(SimdKind::U8x16), Ty::Simd(SimdKind::U8x16)],
                Ty::Simd(SimdKind::U8x16),
            ),
            "u8x16And" => (
                SimdOp::U8x16And,
                &[Ty::Simd(SimdKind::U8x16), Ty::Simd(SimdKind::U8x16)],
                Ty::Simd(SimdKind::U8x16),
            ),
            "u8x16Or" => (
                SimdOp::U8x16Or,
                &[Ty::Simd(SimdKind::U8x16), Ty::Simd(SimdKind::U8x16)],
                Ty::Simd(SimdKind::U8x16),
            ),
            "u8x16Xor" => (
                SimdOp::U8x16Xor,
                &[Ty::Simd(SimdKind::U8x16), Ty::Simd(SimdKind::U8x16)],
                Ty::Simd(SimdKind::U8x16),
            ),
            "u8x16Eq" => (
                SimdOp::U8x16Eq,
                &[Ty::Simd(SimdKind::U8x16), Ty::Simd(SimdKind::U8x16)],
                Ty::Simd(SimdKind::U8x16),
            ),
            "u8x16Lt" => (
                SimdOp::U8x16Lt,
                &[Ty::Simd(SimdKind::U8x16), Ty::Simd(SimdKind::U8x16)],
                Ty::Simd(SimdKind::U8x16),
            ),
            "u8x16Select" => (
                SimdOp::U8x16Select,
                &[
                    Ty::Simd(SimdKind::U8x16),
                    Ty::Simd(SimdKind::U8x16),
                    Ty::Simd(SimdKind::U8x16),
                ],
                Ty::Simd(SimdKind::U8x16),
            ),
            "u8x16Bitmask" => (SimdOp::U8x16Bitmask, &[Ty::Simd(SimdKind::U8x16)], Ty::U32),
            _ => return None,
        };

        if c.arguments.len() != arg_tys.len() {
            self.diags.error(
                "IBX1010",
                span,
                format!("`{cname}` expects {} argument(s), found {}", arg_tys.len(), c.arguments.len()),
                "SIMD intrinsic arity must match its declared signature.",
                format!("Pass {} argument(s) to `{cname}`.", arg_tys.len()),
            );
            return Some(err_expr(span));
        }

        let mut args = Vec::with_capacity(arg_tys.len());
        for (idx, &want) in arg_tys.iter().enumerate() {
            let a = self.check_arg_v02(&c.arguments[idx], Some(want), ctx);
            if cname == "u8x16Splat" && matches!(a.ty, Ty::I32 | Ty::U32) {
                args.push(a);
            } else {
                self.expect_type(want, a.ty, a.span, cname);
                args.push(a);
            }
        }
        Some(Expr::unbranded(ret_ty, span, ExprKind::SimdOp { op, args }))
    }
}
