//! Frontend checking for explicit 64-bit integers (`i64`, `u64`), `BigInt.asIntN`/`asUintN`,
//! wrapping 64-bit intrinsics, and canonical IEEE-754 float bit-reinterpretation (`LLP 0020.016`).

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx};
use crate::check_expr::err_expr;
use crate::ir::*;
use crate::types::*;

/// Parse an unsigned integer string from a JS BigInt literal (supporting `0x`, `0b`, `0o`, `_`).
pub(crate) fn parse_bigint_u128(raw: &str) -> Option<u128> {
    let s = raw.strip_suffix('n').unwrap_or(raw);
    let clean: String = s.chars().filter(|&c| c != '_').collect();
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = clean.strip_prefix("0b").or_else(|| clean.strip_prefix("0B")) {
        u128::from_str_radix(bin, 2).ok()
    } else if let Some(oct) = clean.strip_prefix("0o").or_else(|| clean.strip_prefix("0O")) {
        u128::from_str_radix(oct, 8).ok()
    } else {
        clean.parse::<u128>().ok()
    }
}

/// Worst-case magnitude bit width of a `spec_exact` integer tree (`LLP 0020.016 §2(4)`).
/// Returns `(max_bits, has_64bit)` so nested 64-bit contract trees exceeding 128 magnitude bits
/// are rejected with `IBX1093` rather than wrapping silently in `IbxI128`.
pub(crate) fn spec_int_magnitude_bits(e: &Expr) -> (u32, bool) {
    match &e.kind {
        ExprKind::LitI32(v) => (128 - (*v as i128).unsigned_abs().leading_zeros(), false),
        ExprKind::LitU32(v) => (32 - v.leading_zeros(), false),
        ExprKind::LitI53(v) => (128 - (*v as i128).unsigned_abs().leading_zeros(), false),
        ExprKind::LitI64(v) => (128 - (*v as i128).unsigned_abs().leading_zeros(), true),
        ExprKind::LitU64(v) => (64 - v.leading_zeros(), true),
        ExprKind::I53Bin {
            op, left, right, ..
        } => {
            let (lb, l64) = spec_int_magnitude_bits(left);
            let (rb, r64) = spec_int_magnitude_bits(right);
            let has64 = l64 || r64 || e.ty.is_int64();
            let bits = match op {
                BinOp::Add | BinOp::Sub => lb.max(rb).saturating_add(1),
                BinOp::Mul => lb.saturating_add(rb),
                _ => lb.max(rb),
            };
            (bits, has64)
        }
        ExprKind::Cast { arg, .. } => {
            let (_, a64) = spec_int_magnitude_bits(arg);
            let b = match e.ty {
                Ty::I32 | Ty::U32 => 32,
                Ty::I53 => 53,
                Ty::I64 | Ty::U64 => 64,
                _ => 64,
            };
            (b, a64 || e.ty.is_int64())
        }
        _ => match e.ty {
            Ty::I32 | Ty::U32 => (32, false),
            Ty::I53 => (53, false),
            Ty::I64 | Ty::U64 => (64, true),
            _ => (0, false),
        },
    }
}

impl Checker {
    /// Check a positive or negated BigInt literal against expected `i64` / `u64` type.
    pub(crate) fn check_bigint_lit(
        &mut self,
        raw: &str,
        neg: bool,
        expected: Option<Ty>,
        span: u32,
    ) -> Expr {
        let Some(mag) = parse_bigint_u128(raw) else {
            self.diags.error(
                "IBX1005",
                span,
                format!("BigInt literal `{raw}` exceeds 64-bit integer range"),
                "Ibex TS 64-bit literals must fit in `i64` (`[-2^63, 2^63-1]`) or `u64` (`[0, 2^64-1]`).",
                "Use a 64-bit value within `i64` or `u64` bounds.",
            );
            return err_expr(span);
        };
        let target = match expected {
            Some(Ty::I64) => Ty::I64,
            Some(Ty::U64) => Ty::U64,
            _ if neg => Ty::I64,
            _ if mag <= i64::MAX as u128 => Ty::I64,
            _ if mag <= u64::MAX as u128 => Ty::U64,
            _ => Ty::I64,
        };
        match target {
            Ty::I64 => {
                if neg {
                    if mag == (1u128 << 63) {
                        return Expr::unbranded(Ty::I64, span, ExprKind::LitI64(i64::MIN));
                    }
                    if mag <= i64::MAX as u128 {
                        return Expr::unbranded(Ty::I64, span, ExprKind::LitI64(-(mag as i64)));
                    }
                } else if mag <= i64::MAX as u128 {
                    return Expr::unbranded(Ty::I64, span, ExprKind::LitI64(mag as i64));
                }
                self.diags.error(
                    "IBX1005",
                    span,
                    format!("BigInt literal `{}{raw}` out of `i64` range", if neg { "-" } else { "" }),
                    "`i64` represents signed integers in `[-9223372036854775808n, 9223372036854775807n]`.",
                    "Use `u64` for unsigned values in `[2^63, 2^64 - 1]`.",
                );
                err_expr(span)
            }
            Ty::U64 => {
                if !neg && mag <= u64::MAX as u128 {
                    return Expr::unbranded(Ty::U64, span, ExprKind::LitU64(mag as u64));
                }
                self.diags.error(
                    "IBX1005",
                    span,
                    format!("BigInt literal `{}{raw}` out of `u64` range", if neg { "-" } else { "" }),
                    "`u64` represents unsigned integers in `[0n, 18446744073709551615n]`.",
                    "Use a non-negative 64-bit literal or `i64` for signed values.",
                );
                err_expr(span)
            }
            _ => unreachable!(),
        }
    }

    /// Check `BigInt.asIntN(64, expr)` / `BigInt.asUintN(64, expr)` (`LLP 0020.016 §3`).
    pub(crate) fn check_bigint_as_n(
        &mut self,
        method: &str,
        arguments: &[Argument<'_>],
        span: u32,
        ctx: &mut FnCtx,
    ) -> Expr {
        let target = match method {
            "asIntN" => Ty::I64,
            "asUintN" => Ty::U64,
            _ => {
                self.diags.error(
                    "IBX1009",
                    span,
                    format!("Unsupported `BigInt.{method}()` call in `.ibx.ts`"),
                    "Only `BigInt.asIntN(64, expr)` and `BigInt.asUintN(64, expr)` are supported.",
                    "Use `BigInt.asIntN(64, ...)` or `BigInt.asUintN(64, ...)`.",
                );
                return err_expr(span);
            }
        };
        if arguments.len() != 2 {
            self.diags.error(
                "IBX1010",
                span,
                format!("`BigInt.{method}(64, expr)` expects 2 arguments"),
                "Provide the constant bit width `64` and the 64-bit expression to wrap.",
                format!("Write `BigInt.{method}(64, expr)`."),
            );
            return err_expr(span);
        }
        let width_ok = arguments[0]
            .as_expression()
            .and_then(|e| match e {
                Expression::NumericLiteral(n) if n.value == 64.0 => Some(()),
                _ => None,
            })
            .is_some();
        if !width_ok {
            self.diags.error(
                "IBX1005",
                arguments[0].span().start,
                format!("`BigInt.{method}` requires constant bit width `64`"),
                "Only 64-bit wrapping (`64`) is supported for `i64`/`u64`.",
                format!("Write `BigInt.{method}(64, ...)`."),
            );
            return err_expr(span);
        }
        let Some(inner_ast) = arguments[1].as_expression() else {
            return err_expr(span);
        };
        self.check_wrap64_ring_expr(inner_ast, target, ctx)
    }

    /// Lower an entire ring-operation subtree (`+`, `-`, `*`, `&`, `|`, `^`, `~`, unary `-`)
    /// under `BigInt.asIntN(64, ...)` / `BigInt.asUintN(64, ...)` to wrapping 64-bit ops.
    fn check_wrap64_ring_expr(
        &mut self,
        expr: &Expression<'_>,
        target: Ty,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = expr.span().start;
        match expr {
            Expression::ParenthesizedExpression(p) => {
                self.check_wrap64_ring_expr(&p.expression, target, ctx)
            }
            Expression::BinaryExpression(b) => {
                let wrap_op = match b.operator {
                    BinaryOperator::Addition => Some(Wrap64Op::Add),
                    BinaryOperator::Subtraction => Some(Wrap64Op::Sub),
                    BinaryOperator::Multiplication => Some(Wrap64Op::Mul),
                    _ => None,
                };
                if let Some(op) = wrap_op {
                    let l = self.check_wrap64_ring_expr(&b.left, target, ctx);
                    let r = self.check_wrap64_ring_expr(&b.right, target, ctx);
                    self.expect_type(target, l.ty, l.span, "64-bit wrapping arithmetic");
                    self.expect_type(target, r.ty, r.span, "64-bit wrapping arithmetic");
                    return Expr::unbranded(
                        target,
                        span,
                        ExprKind::Wrap64Bin {
                            op,
                            left: Box::new(l),
                            right: Box::new(r),
                        },
                    );
                }
                let bit_op = match b.operator {
                    BinaryOperator::BitwiseAnd => Some(BinOp::BitAnd),
                    BinaryOperator::BitwiseOR => Some(BinOp::BitOr),
                    BinaryOperator::BitwiseXOR => Some(BinOp::BitXor),
                    _ => None,
                };
                if let Some(op) = bit_op {
                    let l = self.check_wrap64_ring_expr(&b.left, target, ctx);
                    let r = self.check_wrap64_ring_expr(&b.right, target, ctx);
                    self.expect_type(target, l.ty, l.span, "64-bit wrapping bitwise");
                    self.expect_type(target, r.ty, r.span, "64-bit wrapping bitwise");
                    return Expr::unbranded(
                        target,
                        span,
                        ExprKind::Bin {
                            op,
                            left: Box::new(l),
                            right: Box::new(r),
                        },
                    );
                }
                if matches!(
                    b.operator,
                    BinaryOperator::ShiftLeft
                        | BinaryOperator::ShiftRight
                        | BinaryOperator::ShiftRightZeroFill
                ) {
                    self.diags.error(
                        "IBX1091",
                        span,
                        "Raw `<<` / `>>` / `>>>` are forbidden on `i64`/`u64` (even inside `BigInt.asIntN`/`asUintN`)",
                        "JS BigInt shifts do not mask shift counts mod 64 and diverge from 64-bit hardware shifts.",
                        "Use `i64Shl`, `i64Shr`, `u64Shl`, `u64Shr`, `u64Rotl`, or `u64Rotr`.",
                    );
                    return err_expr(span);
                }
                self.diags.error(
                    "IBX1005",
                    span,
                    "Only ring operations (`+`, `-`, `*`, `&`, `|`, `^`, `~`) are allowed inside `BigInt.asIntN(64, ...)` / `BigInt.asUintN(64, ...)`",
                    "Division, remainder, shifts, and comparisons do not commute with 64-bit modular truncation.",
                    "Move non-ring operations outside `BigInt.asIntN`/`asUintN`.",
                );
                err_expr(span)
            }
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::BitwiseNot => {
                let arg = self.check_wrap64_ring_expr(&u.argument, target, ctx);
                self.expect_type(target, arg.ty, arg.span, "64-bit wrapping `~`");
                Expr::unbranded(
                    target,
                    span,
                    ExprKind::Bit64Un {
                        op: Bit64UnOp::Not,
                        arg: Box::new(arg),
                    },
                )
            }
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
                if let Expression::BigIntLiteral(bl) = &u.argument
                    && target == Ty::I64
                {
                    return self.check_bigint_lit(bl.value.as_str(), true, Some(Ty::I64), span);
                }
                let arg = self.check_wrap64_ring_expr(&u.argument, target, ctx);
                self.expect_type(target, arg.ty, arg.span, "64-bit wrapping unary `-`");
                let zero = if target == Ty::I64 {
                    Expr::unbranded(Ty::I64, span, ExprKind::LitI64(0))
                } else {
                    Expr::unbranded(Ty::U64, span, ExprKind::LitU64(0))
                };
                Expr::unbranded(
                    target,
                    span,
                    ExprKind::Wrap64Bin {
                        op: Wrap64Op::Sub,
                        left: Box::new(zero),
                        right: Box::new(arg),
                    },
                )
            }
            _ => {
                let inner = self.check_expr(expr, Some(target), ctx);
                if inner.ty == target || inner.ty == Ty::Error {
                    inner
                } else if inner.ty.is_int64() {
                    Expr::unbranded(
                        target,
                        span,
                        ExprKind::Cast {
                            to: target,
                            arg: Box::new(inner),
                            mode: CastMode::Wrap,
                        },
                    )
                } else {
                    self.expect_type(target, inner.ty, inner.span, "BigInt.asIntN/asUintN operand");
                    err_expr(span)
                }
            }
        }
    }

    /// Try checking 64-bit wrapping/bit builtins and IEEE-754 float bit-reinterpretation intrinsics.
    pub(crate) fn try_check_i64_or_float_bits_call(
        &mut self,
        cname: &str,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        let span = c.span.start;

        // 1. Truncating 32/64-bit wrap casts: `i32Wrap(x)`, `u32Wrap(x)`, `i64Wrap(x)`, `u64Wrap(x)`
        if matches!(cname, "i32Wrap" | "u32Wrap" | "i64Wrap" | "u64Wrap") {
            let to = match cname {
                "i32Wrap" => Ty::I32,
                "u32Wrap" => Ty::U32,
                "i64Wrap" => Ty::I64,
                _ => Ty::U64,
            };
            if c.arguments.len() != 1 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(x)` expects 1 argument"),
                    "Wrapping cast truncates or reinterprets a numeric value modulo 2^32 or 2^64.",
                    format!("Call `{cname}(x)`."),
                );
                return Some(err_expr(span));
            }
            let arg = self.check_arg_i64(&c.arguments[0], None, ctx);
            let ok_arg = if to.is_int64() {
                arg.ty.is_int() || arg.ty == Ty::Error
            } else {
                arg.ty.is_numeric() || arg.ty == Ty::Error
            };
            if !ok_arg {
                self.diags.error(
                    "IBX1003",
                    span,
                    format!("`{cname}` requires a numeric/integer argument, found `{}`", arg.ty.display(&self.types)),
                    "Pass a numeric scalar matching the wrap cast.",
                    format!("Call `{cname}(x)` with an integer value."),
                );
                return Some(err_expr(span));
            }
            return Some(Expr::unbranded(
                to,
                span,
                ExprKind::Cast {
                    to,
                    arg: Box::new(arg),
                    mode: CastMode::Wrap,
                },
            ));
        }

        // 2. Explicit 64-bit wrapping arithmetic: `i64AddWrap`, `u64MulWrap`, ...
        if let Some((ty, op)) = match cname {
            "i64AddWrap" => Some((Ty::I64, Wrap64Op::Add)),
            "i64SubWrap" => Some((Ty::I64, Wrap64Op::Sub)),
            "i64MulWrap" => Some((Ty::I64, Wrap64Op::Mul)),
            "u64AddWrap" => Some((Ty::U64, Wrap64Op::Add)),
            "u64SubWrap" => Some((Ty::U64, Wrap64Op::Sub)),
            "u64MulWrap" => Some((Ty::U64, Wrap64Op::Mul)),
            _ => None,
        } {
            if c.arguments.len() != 2 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(a, b)` expects 2 arguments"),
                    "64-bit wrapping binary operators take two operands of matching 64-bit type.",
                    format!("Call `{cname}(a, b)`."),
                );
                return Some(err_expr(span));
            }
            let l = self.check_arg_i64(&c.arguments[0], Some(ty), ctx);
            let r = self.check_arg_i64(&c.arguments[1], Some(ty), ctx);
            self.expect_type(ty, l.ty, l.span, cname);
            self.expect_type(ty, r.ty, r.span, cname);
            return Some(Expr::unbranded(
                ty,
                span,
                ExprKind::Wrap64Bin {
                    op,
                    left: Box::new(l),
                    right: Box::new(r),
                },
            ));
        }

        // 3. Explicit 64-bit masked shifts & rotates: 2nd arg is `i32` or `u32` (masked `& 63`).
        if let Some((ty, op)) = match cname {
            "i64Shl" => Some((Ty::I64, Wrap64Op::Shl)),
            "i64Shr" => Some((Ty::I64, Wrap64Op::Shr)),
            "u64Shl" => Some((Ty::U64, Wrap64Op::Shl)),
            "u64Shr" => Some((Ty::U64, Wrap64Op::Shr)),
            "u64Rotl" => Some((Ty::U64, Wrap64Op::Rotl)),
            "u64Rotr" => Some((Ty::U64, Wrap64Op::Rotr)),
            _ => None,
        } {
            if c.arguments.len() != 2 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(x, shift)` expects 2 arguments"),
                    "Shift/rotate helpers take a 64-bit value and a 32-bit shift count (masked `& 63`).",
                    format!("Call `{cname}(x, s)`."),
                );
                return Some(err_expr(span));
            }
            let l = self.check_arg_i64(&c.arguments[0], Some(ty), ctx);
            let r = self.check_arg_i64(&c.arguments[1], Some(Ty::I32), ctx);
            self.expect_type(ty, l.ty, l.span, cname);
            if !matches!(r.ty, Ty::I32 | Ty::U32 | Ty::Error) {
                self.expect_type(Ty::I32, r.ty, r.span, &format!("{cname} shift amount"));
            }
            return Some(Expr::unbranded(
                ty,
                span,
                ExprKind::Wrap64Bin {
                    op,
                    left: Box::new(l),
                    right: Box::new(r),
                },
            ));
        }

        // 4. Explicit 64-bit unary bit operations: `u64Not`, `clz64`, `ctz64`, `popcnt64`
        if let Some((arg_ty, ret_ty, op)) = match cname {
            "u64Not" => Some((Ty::U64, Ty::U64, Bit64UnOp::Not)),
            "clz64" => Some((Ty::U64, Ty::I32, Bit64UnOp::Clz)),
            "ctz64" => Some((Ty::U64, Ty::I32, Bit64UnOp::Ctz)),
            "popcnt64" => Some((Ty::U64, Ty::I32, Bit64UnOp::Popcnt)),
            _ => None,
        } {
            if c.arguments.len() != 1 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(x)` expects 1 argument"),
                    "64-bit unary bit operations take a single `u64` argument.",
                    format!("Call `{cname}(x)`."),
                );
                return Some(err_expr(span));
            }
            let arg = self.check_arg_i64(&c.arguments[0], Some(arg_ty), ctx);
            self.expect_type(arg_ty, arg.ty, arg.span, cname);
            return Some(Expr::unbranded(
                ret_ty,
                span,
                ExprKind::Bit64Un {
                    op,
                    arg: Box::new(arg),
                },
            ));
        }

        // 5. Canonical IEEE-754 float bit-reinterpretation intrinsics (`LLP 0020.016 §4`)
        let fb_op = match cname {
            "f32ToBits" => FloatBitsOp::F32ToBits,
            "f32FromBits" => FloatBitsOp::F32FromBits,
            "f64ToBits" => FloatBitsOp::F64ToBits,
            "f64FromBits" => FloatBitsOp::F64FromBits,
            "f64Hi" => FloatBitsOp::F64Hi,
            "f64Lo" => FloatBitsOp::F64Lo,
            "f64FromWords" => FloatBitsOp::F64FromWords,
            _ => return None,
        };
        if c.arguments.len() != fb_op.arity() {
            self.diags.error(
                "IBX1010",
                span,
                format!("`{cname}` expects {} argument(s)", fb_op.arity()),
                "IEEE-754 bit-reinterpretation intrinsics take fixed scalar arguments.",
                format!("Pass {} argument(s) to `{cname}`.", fb_op.arity()),
            );
            return Some(err_expr(span));
        }
        let expected_args: &[Ty] = match fb_op {
            FloatBitsOp::F32ToBits | FloatBitsOp::F64ToBits | FloatBitsOp::F64Hi | FloatBitsOp::F64Lo => {
                &[Ty::F64]
            }
            FloatBitsOp::F32FromBits => &[Ty::U32],
            FloatBitsOp::F64FromBits => &[Ty::U64],
            FloatBitsOp::F64FromWords => &[Ty::U32, Ty::U32],
        };
        let mut args = Vec::with_capacity(expected_args.len());
        for (arg_ast, &exp_ty) in c.arguments.iter().zip(expected_args.iter()) {
            let e = self.check_arg_i64(arg_ast, Some(exp_ty), ctx);
            self.expect_type(exp_ty, e.ty, e.span, cname);
            args.push(e);
        }
        Some(Expr::unbranded(
            fb_op.ret_ty(),
            span,
            ExprKind::FloatBits { op: fb_op, args },
        ))
    }

    fn check_arg_i64(&mut self, arg: &Argument<'_>, expected: Option<Ty>, ctx: &mut FnCtx) -> Expr {
        match arg.as_expression() {
            Some(e) => self.check_expr(e, expected, ctx),
            None => {
                self.diags.error(
                    "IBX1005",
                    arg.span().start,
                    "Spread arguments are forbidden in Ibex TS",
                    "All call arities must be statically fixed.",
                    "Pass arguments individually.",
                );
                err_expr(arg.span().start)
            }
        }
    }
}
