//! Call, intrinsic, struct-literal, and member-access checking (split from `check_expr.rs`).
//!
//! @ref LLP 0017#12-operators-arithmetic--bounds-semantics — call and member checking

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx, extract_const_i32_expr};
use crate::check_expr::err_expr;
use crate::ir::*;
use crate::types::*;

impl Checker {
    pub(crate) fn check_call_expr(
        &mut self,
        c: &CallExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = c.span.start;

        // Method calls: `Math.<op>(...)`, `arr.push(v)`, `slab.rowRev(i)`
        if let Expression::StaticMemberExpression(m) = &c.callee {
            if let Expression::Identifier(obj_id) = &m.object
                && obj_id.name == "Math" {
                    return self.check_math_call(m.property.name.as_str(), &c.arguments, span, ctx);
                }
            let obj = self.check_expr(&m.object, None, ctx);
            let method = m.property.name.as_str();
            match (obj.ty, method) {
                (Ty::ValueArray(elem), "push") => {
                    if c.arguments.len() != 1 {
                        self.diags.error(
                            "IBX1010",
                            span,
                            "`ValueArray.push` expects exactly 1 argument",
                            "Push appends one POD `Value<T>` struct or discriminated union element.",
                            "Pass a single `Value<T>` struct or union value.",
                        );
                        return err_expr(span);
                    }
                    let val = self.check_arg(&c.arguments[0], Some(elem.ty()), ctx);
                    self.expect_type(elem.ty(), val.ty, val.span, "`ValueArray.push`");
                    return Expr {
                        ty: Ty::I32,
                        span,
                        kind: ExprKind::ValueArrayPush {
                            arr: Box::new(obj),
                            value: Box::new(val),
                        },
                    };
                }
                (Ty::SlabView(_), "rowRev") => {
                    if c.arguments.len() != 1 {
                        self.diags.error(
                            "IBX1010",
                            span,
                            "`SlabView.rowRev(i)` expects 1 index argument",
                            "Reads the row revision stamp directly from the IBSL v1 directory.",
                            "Pass an `i32` or `u32` row index.",
                        );
                        return err_expr(span);
                    }
                    let idx_ast = c.arguments[0].as_expression().unwrap();
                    let idx = self.check_index_expr(idx_ast, ctx);
                    return Expr {
                        ty: Ty::U32,
                        span,
                        kind: ExprKind::SlabRowRev {
                            slab: Box::new(obj),
                            index: Box::new(idx),
                            unchecked: false,
                        },
                    };
                }
                (Ty::SlabView(_), "at") => {
                    self.diags.error(
                        "IBX1005",
                        span,
                        "Read a field directly from `slab.at(i).field` instead of copying the row",
                        "Zero-copy `SlabView<T>` lowers `slab.at(i).field` to a single raw offset load with 0 allocations on Native and Web.",
                        "Write `slab.at(i).myField` directly.",
                    );
                    return err_expr(span);
                }
                (Ty::TypedArray(k), "subarray") => {
                    if c.arguments.is_empty() || c.arguments.len() > 2 {
                        self.diags.error(
                            "IBX1010",
                            span,
                            "`.subarray(start, end?)` expects 1 or 2 integer arguments",
                            "Returns a zero-copy bounds-checked subview over `[start..end)`.",
                            "Call `buf.subarray(start, end)`.",
                        );
                        return err_expr(span);
                    }
                    let start = self.check_arg(&c.arguments[0], Some(Ty::I32), ctx);
                    if !start.ty.is_int() && start.ty != Ty::Error {
                        self.expect_type(Ty::I32, start.ty, start.span, "`.subarray` start");
                    }
                    let end = if let Some(arg1) = c.arguments.get(1) {
                        let e = self.check_arg(arg1, Some(Ty::I32), ctx);
                        if !e.ty.is_int() && e.ty != Ty::Error {
                            self.expect_type(Ty::I32, e.ty, e.span, "`.subarray` end");
                        }
                        e
                    } else {
                        Expr {
                            ty: Ty::I32,
                            span,
                            kind: ExprKind::LengthGet {
                                buf: Box::new(obj.clone()),
                            },
                        }
                    };
                    return Expr {
                        ty: Ty::TypedArray(k),
                        span,
                        kind: ExprKind::Subarray {
                            base: Box::new(obj),
                            start: Box::new(start),
                            end: Box::new(end),
                            unchecked: false,
                        },
                    };
                }
                (ty, "slice" | "subarray") if ty.is_byte_source() => {
                    if c.arguments.len() != 2 {
                        self.diags.error(
                            "IBX1010",
                            span,
                            "`.slice(start, end)` expects 2 integer arguments",
                            "Returns a bounds-checked zero-copy byte slice `[start..end)`.",
                            "Call `buf.slice(start, end)`.",
                        );
                        return err_expr(span);
                    }
                    let start = self.check_arg(&c.arguments[0], Some(Ty::I32), ctx);
                    let end = self.check_arg(&c.arguments[1], Some(Ty::I32), ctx);
                    if !start.ty.is_int() && start.ty != Ty::Error {
                        self.expect_type(Ty::I32, start.ty, start.span, "`.slice` start");
                    }
                    if !end.ty.is_int() && end.ty != Ty::Error {
                        self.expect_type(Ty::I32, end.ty, end.span, "`.slice` end");
                    }
                    return Expr {
                        ty: Ty::StrSlice,
                        span,
                        kind: ExprKind::StrSlice {
                            base: Box::new(obj),
                            start: Box::new(start),
                            end: Box::new(end),
                        },
                    };
                }
                (
                    ty,
                    "eq" | "startsWith" | "contains" | "containsAsciiFold" | "compare" | "hash32",
                ) if ty.is_byte_source() => {
                    let op = match method {
                        "eq" => StrOp::Eq,
                        "startsWith" => StrOp::StartsWith,
                        "contains" => StrOp::Contains,
                        "containsAsciiFold" => StrOp::ContainsAsciiFold,
                        "compare" => StrOp::Compare,
                        _ => StrOp::Hash32,
                    };
                    let want_extra = op.arity() - 1;
                    if c.arguments.len() != want_extra {
                        self.diags.error(
                            "IBX1010",
                            span,
                            format!("`.{method}()` expects {want_extra} argument(s), got {}", c.arguments.len()),
                            "Byte-slice methods have fixed arity and allocate zero heap memory.",
                            format!("Call `s.{method}(...)` with {want_extra} argument(s)."),
                        );
                        return err_expr(span);
                    }
                    let mut args = Vec::with_capacity(op.arity());
                    args.push(obj);
                    for a in &c.arguments {
                        let e = self.check_arg(a, None, ctx);
                        if !e.ty.is_byte_source() && e.ty != Ty::Error {
                            self.diags.error(
                                "IBX1003",
                                e.span,
                                format!(
                                    "`.{method}()` expects `Bytes`, `StrSlice`, or `Uint8Array`, found `{}`",
                                    e.ty.display(&self.types)
                                ),
                                "Byte-slice methods inspect contiguous UTF-8 byte views with zero allocation.",
                                "Pass a `Bytes`, `StrSlice`, `Uint8Array`, or `bytes(\"...\")`.",
                            );
                        }
                        args.push(e);
                    }
                    return Expr {
                        ty: op.ret_ty(),
                        span,
                        kind: ExprKind::StrOp { op, args },
                    };
                }
                (Ty::Error, _) => return err_expr(span),
                _ => {
                    self.diags.error(
                        "IBX1005",
                        span,
                        format!(
                            "Unsupported method `.{method}()` on `{}` in v0.1",
                            obj.ty.display(&self.types)
                        ),
                        "Only `Math.*`, `ValueArray.push`, `SlabView.at(i).field`, and `SlabView.rowRev(i)` are built-in methods in v0.1.",
                        "Write a standalone top-level function or an explicit `for` loop.",
                    );
                    return err_expr(span);
                }
            }
        }

        // Direct named calls: built-in casts/div/openSlab or user functions.
        let Expression::Identifier(callee_id) = &c.callee else {
            self.diags.error(
                "IBX1005",
                span,
                "Indirect function calls are forbidden in Ibex TS v0.1",
                "All call targets must resolve statically for direct C calls and inlining (`no-indirect-call`).",
                "Call a named top-level function directly.",
            );
            return err_expr(span);
        };
        let cname = callee_id.name.as_str();

        // Executable specification intrinsics: `old(e)`, `result()`, `forall(...)`, `exists(...)`
        if let Some(spec_e) = self.try_check_spec_expr(c, expected, ctx) {
            return spec_e;
        }
        if let Some(brand_e) = self.try_check_brand_call(c, cname, ctx) {
            return brand_e;
        }
        if cname == "asBytes" {
            if c.arguments.len() != 1 {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`asBytes(buf)` expects exactly 1 `Uint8Array` or `Bytes` argument",
                    "Zero-copy view conversion from `Uint8Array` to `Bytes`.",
                    "Call `asBytes(buf)`.",
                );
                return err_expr(span);
            }
            let arg = self.check_arg(&c.arguments[0], None, ctx);
            if !arg.ty.is_byte_source() && arg.ty != Ty::Error {
                self.expect_type(Ty::BytesView, arg.ty, arg.span, "`asBytes`");
                return err_expr(span);
            }
            ctx.explicit_brand_spans.insert(span, None);
            if matches!(arg.ty, Ty::BytesView | Ty::StrSlice) {
                return Expr {
                    ty: Ty::BytesView,
                    span,
                    kind: arg.kind,
                };
            }
            let len_e = Expr {
                ty: Ty::I32,
                span,
                kind: ExprKind::LengthGet {
                    buf: Box::new(arg.clone()),
                },
            };
            return Expr {
                ty: Ty::BytesView,
                span,
                kind: ExprKind::StrSlice {
                    base: Box::new(arg),
                    start: Box::new(Expr {
                        ty: Ty::I32,
                        span,
                        kind: ExprKind::LitI32(0),
                    }),
                    end: Box::new(len_e),
                },
            };
        }

        // Scalar conversions: `i32(x)`, `u32(x)`, `i53(x)`, `f64(x)`
        if matches!(cname, "i32" | "u32" | "i53" | "f64") {
            let to = match cname {
                "i32" => Ty::I32,
                "u32" => Ty::U32,
                "i53" => Ty::I53,
                _ => Ty::F64,
            };
            if c.arguments.len() != 1 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(x)` expects exactly 1 argument"),
                    "Scalar conversions take one numeric or boolean expression.",
                    format!("Call `{cname}(value)`."),
                );
                return err_expr(span);
            }
            // Propagate target scalar type only into bare numeric literals (`u32(10)`),
            // NOT into compound expressions (`u32(10 + imod(i, 7) * 5)`).
            let arg_hint = match &c.arguments[0] {
                Argument::NumericLiteral(_) => Some(to),
                Argument::UnaryExpression(u)
                    if u.operator == UnaryOperator::UnaryNegation
                        && matches!(u.argument, Expression::NumericLiteral(_)) =>
                {
                    Some(to)
                }
                _ => None,
            };
            let arg = self.check_arg(&c.arguments[0], arg_hint, ctx);
            if arg.ty != Ty::Error {
                let arg_brand = self.infer_expr_brand(&arg, ctx);
                self.expect_brand(None, arg_brand, arg.ty, arg.span, "scalar cast");
            }
            if arg.ty == to && !ctx.in_spec {
                return arg;
            }
            if !arg.ty.is_scalar() && arg.ty != Ty::Error {
                self.diags.error(
                    "IBX1003",
                    span,
                    format!("Cannot convert `{}` with `{cname}()`", arg.ty.display(&self.types)),
                    "Only scalar types (`i32`, `u32`, `f64`, `boolean`) can be converted.",
                    "Pass a numeric or boolean value.",
                );
                return err_expr(span);
            }
            let mode = match (to, arg.ty) {
                (Ty::F64, _) | (_, Ty::Bool) => CastMode::Wrap,
                (Ty::I53, Ty::I32 | Ty::U32) => CastMode::Wrap,
                _ => CastMode::Checked { unchecked: false },
            };
            return Expr {
                ty: to,
                span,
                kind: ExprKind::Cast {
                    to,
                    arg: Box::new(arg),
                    mode,
                },
            };
        }

        // Explicit integer division / modulo: `idiv`, `udiv`, `imod`, `umod`, `checkedDiv`, `checkedMod`
        // (`idiv`/`imod`/`checkedDiv`/`checkedMod` support both `i32` and `i53`!)
        if matches!(cname, "idiv" | "udiv" | "imod" | "umod" | "checkedDiv" | "checkedMod") {
            if c.arguments.len() != 2 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(a, b)` expects exactly 2 arguments"),
                    "Explicit integer division/modulo takes two integer operands.",
                    format!("Call `{cname}(a, b)`."),
                );
                return err_expr(span);
            }
            let is_unsigned = matches!(cname, "udiv" | "umod");
            let first_hint = if is_unsigned {
                Some(Ty::U32)
            } else if expected == Some(Ty::I53) {
                Some(Ty::I53)
            } else {
                None
            };
            let left_probe = self.check_arg(&c.arguments[0], first_hint, ctx);
            let operand_ty = if is_unsigned {
                Ty::U32
            } else if left_probe.ty == Ty::I53 || expected == Some(Ty::I53) {
                Ty::I53
            } else {
                Ty::I32
            };
            let left = if left_probe.ty == operand_ty {
                left_probe
            } else {
                self.check_arg(&c.arguments[0], Some(operand_ty), ctx)
            };
            let right = self.check_arg(&c.arguments[1], Some(operand_ty), ctx);
            self.expect_type(operand_ty, left.ty, left.span, cname);
            self.expect_type(operand_ty, right.ty, right.span, cname);
            self.expect_brand(None, self.infer_expr_brand(&left, ctx), operand_ty, left.span, cname);
            self.expect_brand(None, self.infer_expr_brand(&right, ctx), operand_ty, right.span, cname);
            ctx.explicit_brand_spans.insert(span, None);
            let div_op = match (cname, operand_ty) {
                ("idiv" | "checkedDiv", Ty::I53) => IntDivOp::CheckedI53Div,
                ("imod" | "checkedMod", Ty::I53) => IntDivOp::CheckedI53Mod,
                ("idiv" | "checkedDiv", _) => IntDivOp::CheckedIdiv,
                ("udiv", _) => IntDivOp::CheckedUdiv,
                ("imod" | "checkedMod", _) => IntDivOp::CheckedImod,
                ("umod", _) => IntDivOp::CheckedUmod,
                _ => IntDivOp::CheckedIdiv,
            };
            return Expr {
                ty: operand_ty,
                span,
                kind: ExprKind::IntDiv {
                    op: div_op,
                    left: Box::new(left),
                    right: Box::new(right),
                    unchecked: false,
                },
            };
        }

        // IEEE-754 totalOrder comparison: `f64TotalCmp(a, b): i32`
        if cname == "f64TotalCmp" {
            if c.arguments.len() != 2 {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`f64TotalCmp(a, b)` expects exactly 2 `f64` arguments",
                    "Compares two doubles under IEEE-754 totalOrder (-0 < +0, canonical NaN > +Infinity).",
                    "Call `f64TotalCmp(a, b)`.",
                );
                return err_expr(span);
            }
            let a = self.check_arg(&c.arguments[0], Some(Ty::F64), ctx);
            let b = self.check_arg(&c.arguments[1], Some(Ty::F64), ctx);
            self.expect_type(Ty::F64, a.ty, a.span, "f64TotalCmp");
            self.expect_type(Ty::F64, b.ty, b.span, "f64TotalCmp");
            self.expect_brand(None, self.infer_expr_brand(&a, ctx), a.ty, a.span, "f64TotalCmp");
            self.expect_brand(None, self.infer_expr_brand(&b, ctx), b.ty, b.span, "f64TotalCmp");
            return Expr {
                ty: Ty::I32,
                span,
                kind: ExprKind::Math {
                    op: MathOp::F64TotalCmp,
                    args: vec![a, b],
                },
            };
        }

        // `openSlab<Row>(buf)`
        if cname == "openSlab" {
            let sid = c
                .type_arguments
                .as_ref()
                .and_then(|ta| ta.params.first())
                .and_then(|t| match self.resolve_type(t) {
                    Ty::Struct(s) => Some(s),
                    _ => None,
                })
                .or(match expected {
                    Some(Ty::SlabView(s)) => Some(s),
                    _ => None,
                });
            let Some(sid) = sid else {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`openSlab<Row>(buf)` requires a flat `Value<Row>` type argument",
                    "Opening an IBSL v1 slab validates the expected row stride against `Row`.",
                    "Write `openSlab<MyRow>(bytes)`.",
                );
                return err_expr(span);
            };
            if self.types.struct_def(sid).slab_stride.is_none() {
                self.diags.error(
                    "IBX1006",
                    span,
                    format!(
                        "`{}` cannot be used as a `SlabView` row (must contain only flat scalar fields)",
                        self.types.struct_def(sid).name
                    ),
                    "IBSL v1 rows have fixed 8-byte-aligned scalar columns.",
                    "Use flat `f64`, `i32`, `u32`, or `boolean` fields on the row type.",
                );
                return err_expr(span);
            }
            if c.arguments.is_empty() || c.arguments.len() > 2 {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`openSlab<Row>(buf, layout?)` expects 1 or 2 arguments",
                    "Pass the raw IBSL v1 byte buffer and an optional `@ibex/prelude` layout tuple array.",
                    "Call `openSlab<MyRow>(buf)`.",
                );
                return err_expr(span);
            }
            if let Some(layout_arg) = c.arguments.get(1) {
                self.validate_open_slab_layout(sid, layout_arg, span);
            }
            let bytes = self.check_arg(&c.arguments[0], None, ctx);
            if !matches!(
                bytes.ty,
                Ty::TypedArray(TaKind::U8) | Ty::BytesView | Ty::StrSlice | Ty::Error
            ) {
                self.diags.error(
                    "IBX1003",
                    bytes.span,
                    format!(
                        "`openSlab` expects `Uint8Array` or `BytesView`, found `{}`",
                        bytes.ty.display(&self.types)
                    ),
                    "IBSL v1 slabs are backed by raw byte buffers.",
                    "Pass a `Uint8Array` or `BytesView`.",
                );
            }
            return Expr {
                ty: Ty::SlabView(sid),
                span,
                kind: ExprKind::OpenSlab {
                    struct_id: sid,
                    bytes: Box::new(bytes),
                },
            };
        }

        // v0.2 byte-string, binary LE codec, and constant table intrinsics.
        if let Some(v02) = self.try_check_v02_call(cname, c, ctx) {
            return v02;
        }

        // Direct call to a compile-time function parameter `cmp(a, b)` (monomorphized before certify).
        if let Some(sym) = self.interner.get(cname)
            && let Some(lid) = ctx.lookup(sym)
            && let Ty::Fn(sig_id) = ctx.local(lid).ty
        {
            let sig = self.types.fn_sig(sig_id).clone();
            if c.arguments.len() != sig.params.len() {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!(
                        "Callback `{cname}` expects {} argument(s), got {}",
                        sig.params.len(),
                        c.arguments.len()
                    ),
                    "Callback calls must match the declared function parameter signature.",
                    format!("Pass {} argument(s) to `{cname}`.", sig.params.len()),
                );
                return err_expr(span);
            }
            let mut args = Vec::with_capacity(sig.params.len());
            for (idx, a) in c.arguments.iter().enumerate() {
                let exp_ty = sig.params[idx];
                let e = self.check_arg(a, Some(exp_ty), ctx);
                self.expect_type(exp_ty, e.ty, e.span, &format!("argument {} of `{cname}`", idx + 1));
                args.push(e);
            }
            return Expr {
                ty: sig.ret,
                span,
                kind: ExprKind::CallParam { param: lid, args },
            };
        }

        // User-defined static function call.
        let Some(sym) = self.interner.get(cname) else {
            self.diags.error(
                "IBX1009",
                span,
                format!("Unknown function `{cname}`"),
                "Every called function must be declared in this module or be a built-in intrinsic.",
                format!("Declare `function {cname}(...): ...` in this file."),
            );
            return err_expr(span);
        };
        let Some(&fn_id) = self.fn_by_sym.get(&sym) else {
            self.diags.error(
                "IBX1009",
                span,
                format!("`{cname}` is not a statically callable function"),
                "Only top-level declared functions can be called directly.",
                "Call a declared top-level function.",
            );
            return err_expr(span);
        };
        let sig = self.fn_sigs[fn_id.0 as usize].clone();
        if c.arguments.len() != sig.params.len() {
            self.diags.error(
                "IBX1010",
                span,
                format!(
                    "Function `{cname}` expects {} argument(s), got {}",
                    sig.params.len(),
                    c.arguments.len()
                ),
                "Calls must match the exact parameter count.",
                format!("Pass {} argument(s) to `{cname}`.", sig.params.len()),
            );
            return Expr {
                ty: sig.ret_ty,
                span,
                kind: ExprKind::Call {
                    callee: fn_id,
                    args: Vec::new(),
                },
            };
        }
        let mut args = Vec::with_capacity(sig.params.len());
        for (idx, a) in c.arguments.iter().enumerate() {
            let expected_ty = sig.params[idx].2;
            let expr = self.check_arg(a, Some(expected_ty), ctx);
            self.expect_type(expected_ty, expr.ty, expr.span, &format!("argument {} of `{cname}`", idx + 1));
            self.expect_brand(
                sig.param_brands.get(idx).copied().flatten(),
                self.infer_expr_brand(&expr, ctx),
                expected_ty,
                expr.span,
                &format!("argument {} of `{cname}`", idx + 1),
            );
            args.push(expr);
        }
        ctx.explicit_brand_spans.insert(span, sig.ret_brand);
        Expr {
            ty: sig.ret_ty,
            span,
            kind: ExprKind::Call {
                callee: fn_id,
                args,
            },
        }
    }

    fn check_math_call(
        &mut self,
        name: &str,
        arguments: &[Argument<'_>],
        span: u32,
        ctx: &mut FnCtx,
    ) -> Expr {
        let Some(op) = (match name {
            "sqrt" => Some(MathOp::Sqrt),
            "abs" => Some(MathOp::Abs),
            "floor" => Some(MathOp::Floor),
            "ceil" => Some(MathOp::Ceil),
            "trunc" => Some(MathOp::Trunc),
            "min" => Some(MathOp::Min),
            "max" => Some(MathOp::Max),
            "imul" => Some(MathOp::Imul),
            "clz32" => Some(MathOp::Clz32),
            "fround" => Some(MathOp::Fround),
            "sin" => Some(MathOp::Sin),
            "cos" => Some(MathOp::Cos),
            "tan" => Some(MathOp::Tan),
            "exp" => Some(MathOp::Exp),
            "log" => Some(MathOp::Log),
            "pow" => Some(MathOp::Pow),
            _ => None,
        }) else {
            self.diags.error(
                "IBX1009",
                span,
                format!("Unsupported `Math.{name}` intrinsic in v0.1"),
                "Supported: `sqrt`, `abs`, `floor`, `ceil`, `trunc`, `min`, `max`, `imul`, `clz32`, `fround`, `sin`, `cos`, `tan`, `exp`, `log`, `pow`.",
                "Use one of the supported `Math.*` intrinsics.",
            );
            return err_expr(span);
        };
        // Support variadic `>= 2` arguments on `Math.min` / `Math.max` AND integer overloads on `min`/`max`/`abs`!
        let is_minmax = matches!(op, MathOp::Min | MathOp::Max);
        let is_abs = op == MathOp::Abs;
        if is_minmax {
            if arguments.len() < 2 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`Math.{name}` expects at least 2 arguments"),
                    "Pass two or more numeric values of the same type.",
                    format!("Call `Math.{name}(a, b)`."),
                );
                return err_expr(span);
            }
            let first = self.check_arg(&arguments[0], None, ctx);
            let elem_ty = if first.ty.is_numeric() { first.ty } else { Ty::F64 };
            self.expect_brand(None, self.infer_expr_brand(&first, ctx), elem_ty, first.span, &format!("`Math.{name}`"));
            if !first.ty.is_numeric() && first.ty != Ty::Error {
                self.expect_type(Ty::F64, first.ty, first.span, &format!("`Math.{name}`"));
            }
            let mut acc = first;
            for a in &arguments[1..] {
                let next = self.check_arg(a, Some(elem_ty), ctx);
                self.expect_type(elem_ty, next.ty, next.span, &format!("`Math.{name}`"));
                self.expect_brand(None, self.infer_expr_brand(&next, ctx), elem_ty, next.span, &format!("`Math.{name}`"));
                acc = Expr {
                    ty: elem_ty,
                    span,
                    kind: ExprKind::Math {
                        op,
                        args: vec![acc, next],
                    },
                };
            }
            ctx.explicit_brand_spans.insert(span, None);
            return acc;
        }
        if arguments.len() != op.arity() {
            self.diags.error(
                "IBX1010",
                span,
                format!("`Math.{name}` expects {} argument(s)", op.arity()),
                "Fixed-arity math intrinsics lower directly to CPU instructions/libm calls.",
                format!("Pass {} argument(s) to `Math.{name}`.", op.arity()),
            );
            return err_expr(span);
        }
        if is_abs {
            let a = self.check_arg(&arguments[0], None, ctx);
            self.expect_brand(None, self.infer_expr_brand(&a, ctx), a.ty, a.span, "`Math.abs`");
            if !matches!(a.ty, Ty::F64 | Ty::I32 | Ty::I53 | Ty::Error) {
                self.expect_type(Ty::F64, a.ty, a.span, "`Math.abs`");
            }
            let rty = if a.ty == Ty::Error { Ty::F64 } else { a.ty };
            return Expr {
                ty: rty,
                span,
                kind: ExprKind::Math { op, args: vec![a] },
            };
        }
        let is_int_op = matches!(op, MathOp::Imul | MathOp::Clz32);
        let arg_ty = if is_int_op { Ty::I32 } else { Ty::F64 };
        let mut args = Vec::with_capacity(arguments.len());
        for a in arguments {
            let e = self.check_arg(a, Some(arg_ty), ctx);
            self.expect_brand(None, self.infer_expr_brand(&e, ctx), e.ty, e.span, &format!("`Math.{name}`"));
            if is_int_op {
                if !e.ty.is_int() && e.ty != Ty::Error {
                    self.expect_type(Ty::I32, e.ty, e.span, &format!("`Math.{name}`"));
                }
            } else {
                self.expect_type(Ty::F64, e.ty, e.span, &format!("`Math.{name}`"));
            }
            args.push(e);
        }
        Expr {
            ty: if is_int_op { Ty::I32 } else { Ty::F64 },
            span,
            kind: ExprKind::Math { op, args },
        }
    }

    pub(crate) fn check_new_expr(
        &mut self,
        n: &NewExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = n.span.start;
        let Expression::Identifier(id) = &n.callee else {
            self.diags.error(
                "IBX1005",
                span,
                "Unsupported `new` expression in v0.1",
                "Only `new Float64Array(n)`, `new Int32Array(n)`, `new Uint32Array(n)`, `new Uint8Array(n)`, `new Float32Array(n)`, and `new ValueArray<T>(cap)` are admitted.",
                "Construct a typed buffer or `ValueArray<T>`.",
            );
            return err_expr(span);
        };
        let name = id.name.as_str();
        if let Some(kind) = TaKind::from_name(name) {
            if n.arguments.len() != 1 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`new {name}(len)` expects 1 length argument"),
                    "TypedArray allocation takes a positive element count.",
                    format!("Write `new {name}(count)`."),
                );
                return err_expr(span);
            }
            if n.arguments.len() == 1
                && matches!(
                    n.arguments[0].as_expression(),
                    Some(Expression::ArrayExpression(_))
                )
                && matches!(
                    kind,
                    TaKind::F64 | TaKind::F32 | TaKind::I32 | TaKind::U32 | TaKind::U8
                )
            {
                return self.check_const_table_call(name, kind, &n.arguments, span);
            }
            let len = self.check_arg(&n.arguments[0], Some(Ty::I32), ctx);
            if !len.ty.is_int() && len.ty != Ty::Error {
                self.expect_type(Ty::I32, len.ty, len.span, &format!("`new {name}(len)`"));
            }
            return Expr {
                ty: Ty::TypedArray(kind),
                span,
                kind: ExprKind::NewTypedArray {
                    kind,
                    len: Box::new(len),
                },
            };
        }
        if name == "ValueArray" {
            let elem = n
                .type_arguments
                .as_ref()
                .and_then(|ta| ta.params.first())
                .and_then(|t| match self.resolve_type(t) {
                    Ty::Struct(s) => Some(ValueElem::Struct(s)),
                    Ty::Union(u) => Some(ValueElem::Union(u)),
                    _ => None,
                })
                .or(match expected {
                    Some(Ty::ValueArray(e)) => Some(e),
                    _ => None,
                });
            let Some(elem) = elem else {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`new ValueArray<T>(cap)` requires a `Value<T>` struct or discriminated union type argument",
                    "Contiguous value arrays need a statically known POD element type.",
                    "Write `new ValueArray<Point>(1024)` or `new ValueArray<ExprNode>(1024)`.",
                );
                return err_expr(span);
            };
            let cap = if n.arguments.is_empty() {
                Expr {
                    ty: Ty::I32,
                    span,
                    kind: ExprKind::LitI32(16),
                }
            } else {
                let e = self.check_arg(&n.arguments[0], Some(Ty::I32), ctx);
                if !e.ty.is_int() && e.ty != Ty::Error {
                    self.expect_type(Ty::I32, e.ty, e.span, "`new ValueArray(cap)`");
                }
                e
            };
            return Expr {
                ty: Ty::ValueArray(elem),
                span,
                kind: ExprKind::NewValueArray {
                    elem,
                    initial_cap: Box::new(cap),
                },
            };
        }
        self.diags.error(
            "IBX1005",
            span,
            format!("`new {name}(...)` is outside the v0.1 kernel core"),
            "Use `Value<T>` object literals or `TypedArray` / `ValueArray<T>` buffers.",
            "Replace with a `Value<T>` literal `{ ... }` or a typed array constructor.",
        );
        err_expr(span)
    }

    pub(crate) fn check_object_lit(
        &mut self,
        obj: &ObjectExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = obj.span.start;
        // Collect optional leading spread `{ ...src, field: val }` and explicit properties.
        let mut spread_ast: Option<(&Expression<'_>, u32)> = None;
        let mut props: Vec<(SymId, String, &Expression<'_>, u32)> = Vec::with_capacity(obj.properties.len());
        for (idx, p) in obj.properties.iter().enumerate() {
            match p {
                ObjectPropertyKind::SpreadProperty(sp) => {
                    if idx != 0 || spread_ast.is_some() {
                        self.diags.error(
                            "IBX1005",
                            sp.span.start,
                            "Only a single leading spread (`{ ...base, field: val }`) is supported in `Value<T>` literals",
                            "A leading spread copies un-overridden fields from a POD struct without allocating.",
                            "Place a single `...base` first followed by explicit field overrides.",
                        );
                    } else {
                        spread_ast = Some((&sp.argument, sp.span.start));
                    }
                    continue;
                }
                ObjectPropertyKind::ObjectProperty(op) => {
                    if op.computed || op.kind != PropertyKind::Init {
                        self.diags.error(
                            "IBX1005",
                            op.span.start,
                            "Computed keys and getters/setters are forbidden in `Value<T>` literals",
                            "`Value<T>` records are pure POD structs.",
                            "Use plain data property initializers.",
                        );
                        continue;
                    }
                    let name = match &op.key {
                        PropertyKey::StaticIdentifier(id) => id.name.to_string(),
                        _ => {
                            self.diags.error(
                                "IBX1005",
                                op.span.start,
                                "Object literal keys must be plain identifiers",
                                "Struct fields are static identifiers.",
                                "Use a plain field identifier.",
                            );
                            continue;
                        }
                    };
                    let sym = self.interner.intern(&name);
                    props.push((sym, name, &op.value, op.span.start));
                }
            }
        }

        // Handle `{ ...base, field: val }` immutable POD record update (infers struct type from `base`!).
        if let Some((sp_arg, sp_span)) = spread_ast {
            let cursor_opt = if let Expression::Identifier(id) = sp_arg
                && let Some(sym) = self.interner.get(id.name.as_str())
            {
                ctx.lookup_slab_cursor(sym).cloned()
            } else {
                None
            };
            if let Some(cursor) = cursor_opt {
                let sid = cursor.struct_id;
                let sfields = self.types.struct_def(sid).fields.clone();
                let fields = self.check_struct_fields_with_spread(
                    sid,
                    &props,
                    span,
                    ctx,
                    |fidx, fty| Expr {
                        ty: fty,
                        span: sp_span,
                        kind: ExprKind::SlabAtField {
                            slab: Box::new(cursor.slab.clone()),
                            struct_id: sid,
                            index: Box::new(cursor.index.clone()),
                            field_idx: fidx,
                            unchecked: false,
                            range: sfields.get(fidx).and_then(|f| f.range),
                        },
                    },
                );
                return Expr {
                    ty: Ty::Struct(sid),
                    span,
                    kind: ExprKind::StructLit {
                        struct_id: sid,
                        fields,
                    },
                };
            }
            let base = self.check_expr(sp_arg, expected, ctx);
            let Ty::Struct(sid) = base.ty else {
                if base.ty != Ty::Error {
                    self.diags.error(
                        "IBX1005",
                        sp_span,
                        format!("Cannot spread `{}` into a `Value<T>` literal", base.ty.display(&self.types)),
                        "Record spread copies fields from a declared `Value<T>` struct or `SlabView` row cursor.",
                        "Spread a `Value<T>` struct variable.",
                    );
                }
                return err_expr(span);
            };
            let copied_count = self
                .types
                .struct_def(sid)
                .fields
                .iter()
                .filter(|f| !props.iter().any(|(s, _, _, _)| *s == f.sym))
                .count();
            if copied_count > 1 && !matches!(base.kind, ExprKind::Local(_) | ExprKind::Global(_)) {
                self.diags.error(
                    "IBX1005",
                    sp_span,
                    "Bind the spread source expression to a local variable first",
                    "Spreading a compound expression would evaluate it once per copied field.",
                    "Write `const prev = ...; const next = { ...prev, field: val };`.",
                );
                return err_expr(span);
            }
            let fields = self.check_struct_fields_with_spread(sid, &props, span, ctx, |fidx, fty| {
                Expr {
                    ty: fty,
                    span: sp_span,
                    kind: ExprKind::FieldGet {
                        base: Box::new(base.clone()),
                        struct_id: sid,
                        field_idx: fidx,
                    },
                }
            });
            return Expr {
                ty: Ty::Struct(sid),
                span,
                kind: ExprKind::StructLit {
                    struct_id: sid,
                    fields,
                },
            };
        }

        match expected {
            Some(Ty::Struct(sid)) => {
                let fields = self.check_struct_fields_lit(sid, &props, None, span, ctx);
                Expr {
                    ty: Ty::Struct(sid),
                    span,
                    kind: ExprKind::StructLit {
                        struct_id: sid,
                        fields,
                    },
                }
            }
            Some(Ty::Union(uid)) => {
                let kind_prop = props.iter().find(|(s, _, _, _)| *s == self.kind_sym);
                let Some((_, _, kind_ast, kind_span)) = kind_prop else {
                    self.diags.error(
                        "IBX1006",
                        span,
                        format!(
                            "Union `{}` literal must include a literal `kind` field",
                            self.types.union_def(uid).name
                        ),
                        "Discriminated union construction must name its variant tag statically.",
                        "Include `kind: \"variant\"` or `kind: 0` matching one of the declared arms.",
                    );
                    return err_expr(span);
                };
                let arm_info = if let Expression::StringLiteral(sl) = kind_ast {
                    self.types
                        .union_def(uid)
                        .find_arm_by_str(sl.value.as_str().unwrap_or(""))
                        .map(|a| (a.tag, a.struct_id))
                } else if let Some(tag) = extract_const_i32_expr(kind_ast) {
                    self.types
                        .union_def(uid)
                        .find_arm(tag)
                        .map(|a| (a.tag, a.struct_id))
                } else {
                    None
                };
                let Some((tag, arm_sid)) = arm_info else {
                    self.diags.error(
                        "IBX1009",
                        *kind_span,
                        format!(
                            "Invalid or unknown `kind` tag for union `{}`",
                            self.types.union_def(uid).name
                        ),
                        "Variant tags must match a declared literal `kind` on the union.",
                        "Use one of the union's declared `kind` string or integer literals.",
                    );
                    return err_expr(span);
                };
                let fields = self.check_struct_fields_lit(arm_sid, &props, Some(tag), span, ctx);
                Expr {
                    ty: Ty::Union(uid),
                    span,
                    kind: ExprKind::UnionLit {
                        union_id: uid,
                        arm_tag: tag,
                        struct_id: arm_sid,
                        fields,
                    },
                }
            }
            _ => {
                self.diags.error(
                    "IBX1002",
                    span,
                    "Object literal has no expected nominal `Value<T>` or union type",
                    "Ibex TS is strictly nominal: every object literal must instantiate a declared `Value<T>` struct or tagged union.",
                    "Annotate the variable/parameter/return with a declared `Value<T>` type (e.g. `const p: Point = { x: 1, y: 2 };`).",
                );
                err_expr(span)
            }
        }
    }

    fn check_struct_fields_with_spread<F>(
        &mut self,
        sid: StructId,
        props: &[(SymId, String, &Expression<'_>, u32)],
        span: u32,
        ctx: &mut FnCtx,
        mut fallback: F,
    ) -> Vec<Expr>
    where
        F: FnMut(usize, Ty) -> Expr,
    {
        let sdef = self.types.struct_def(sid).clone();
        for (psym, pname, _, pspan) in props {
            if sdef.find_field(*psym).is_none() {
                self.diags.error(
                    "IBX1006",
                    *pspan,
                    format!("Unknown field `{pname}` on exact struct `{}`", sdef.name),
                    "Ibex TS structs are exact and closed.",
                    format!("Remove `{pname}` or add it to `{}`.", sdef.name),
                );
            }
        }
        let mut out = Vec::with_capacity(sdef.fields.len());
        for (fidx, f) in sdef.fields.iter().enumerate() {
            if let Some((_, _, expr_ast, _)) = props.iter().rev().find(|(s, _, _, _)| *s == f.sym) {
                let e = self.check_expr(expr_ast, Some(f.ty), ctx);
                self.expect_type(f.ty, e.ty, e.span, &format!("field `{}.{}`", sdef.name, f.name));
                self.expect_brand(
                    f.brand,
                    self.infer_expr_brand(&e, ctx),
                    f.ty,
                    e.span,
                    &format!("field `{}.{}`", sdef.name, f.name),
                );
                out.push(e);
            } else {
                out.push(fallback(fidx, f.ty));
            }
        }
        let _ = span;
        out
    }

    fn check_struct_fields_lit(
        &mut self,
        sid: StructId,
        props: &[(SymId, String, &Expression<'_>, u32)],
        union_kind_tag: Option<i32>,
        span: u32,
        ctx: &mut FnCtx,
    ) -> Vec<Expr> {
        let sdef = self.types.struct_def(sid).clone();
        // Check for unknown/excess properties.
        for (psym, pname, _, pspan) in props {
            if sdef.find_field(*psym).is_none() {
                self.diags.error(
                    "IBX1006",
                    *pspan,
                    format!("Unknown field `{pname}` on exact struct `{}`", sdef.name),
                    "Ibex TS structs are exact and closed (no excess properties, preventing `SC6001` layout copies).",
                    format!("Remove `{pname}` or add it to `{}`.", sdef.name),
                );
            }
        }
        let mut out = Vec::with_capacity(sdef.fields.len());
        for f in &sdef.fields {
            if let Some((_, _, expr_ast, pspan)) = props.iter().find(|(s, _, _, _)| *s == f.sym) {
                if f.sym == self.kind_sym
                    && let Some(tag) = union_kind_tag
                    && matches!(expr_ast, Expression::StringLiteral(_))
                {
                    out.push(Expr {
                        ty: Ty::I32,
                        span: *pspan,
                        kind: ExprKind::LitI32(tag),
                    });
                    continue;
                }
                let e = self.check_expr(expr_ast, Some(f.ty), ctx);
                self.expect_type(f.ty, e.ty, e.span, &format!("field `{}.{}`", sdef.name, f.name));
                self.expect_brand(
                    f.brand,
                    self.infer_expr_brand(&e, ctx),
                    f.ty,
                    e.span,
                    &format!("field `{}.{}`", sdef.name, f.name),
                );
                out.push(e);
            } else {
                self.diags.error(
                    "IBX1006",
                    span,
                    format!("Missing required field `{}` in `{}` literal", f.name, sdef.name),
                    "Every field of a `Value<T>` struct must be initialized.",
                    format!("Add `{}: ...` to the object literal.", f.name),
                );
                out.push(err_expr(span));
            }
        }
        out
    }

    pub(crate) fn check_static_member(&mut self, m: &StaticMemberExpression<'_>, ctx: &mut FnCtx) -> Expr {
        let span = m.span.start;
        let prop = m.property.name.as_str();

        // Recognize zero-copy `row.field` on bindable `SlabView` row cursor (`const row = slab.at(i)` / `slab[i]`)!
        if let Expression::Identifier(id) = &m.object
            && let Some(sym) = self.interner.get(id.name.as_str())
            && let Some(cursor) = ctx.lookup_slab_cursor(sym).cloned()
        {
            let fsym = self.interner.intern(prop);
            let Some((fidx, fty, frange)) = self
                .types
                .struct_def(cursor.struct_id)
                .find_field(fsym)
                .map(|(i, f)| (i, f.ty, f.range))
            else {
                self.diags.error(
                    "IBX1009",
                    span,
                    format!(
                        "Row type `{}` has no field `{prop}`",
                        self.types.struct_def(cursor.struct_id).name
                    ),
                    "Slab fields must match the declared `SlabView<Row>` schema.",
                    "Check the row struct field names.",
                );
                return err_expr(span);
            };
            return Expr {
                ty: fty,
                span,
                kind: ExprKind::SlabAtField {
                    slab: Box::new(cursor.slab),
                    struct_id: cursor.struct_id,
                    index: Box::new(cursor.index),
                    field_idx: fidx,
                    unchecked: false,
                    range: frange,
                },
            };
        }

        // Recognize zero-copy `slab[i].field`!
        if let Expression::ComputedMemberExpression(cm) = &m.object
            && let Expression::Identifier(sid_id) = &cm.object
            && let Some(ssym) = self.interner.get(sid_id.name.as_str())
            && let Some((_, Ty::SlabView(sid), _)) = self.lookup_binding(ssym, ctx)
        {
            let slab = self.check_expr(&cm.object, None, ctx);
            let idx = self.check_index_expr(&cm.expression, ctx);
            let fsym = self.interner.intern(prop);
            let Some((fidx, fty, frange, fbrand)) = self
                .types
                .struct_def(sid)
                .find_field(fsym)
                .map(|(i, f)| (i, f.ty, f.range, f.brand))
            else {
                self.diags.error(
                    "IBX1009",
                    span,
                    format!(
                        "Row type `{}` has no field `{prop}`",
                        self.types.struct_def(sid).name
                    ),
                    "Slab fields must match the declared `SlabView<Row>` schema.",
                    "Check the row struct field names.",
                );
                return err_expr(span);
            };
            ctx.explicit_brand_spans.insert(span, fbrand);
            return Expr {
                ty: fty,
                span,
                kind: ExprKind::SlabAtField {
                    slab: Box::new(slab),
                    struct_id: sid,
                    index: Box::new(idx),
                    field_idx: fidx,
                    unchecked: false,
                    range: frange,
                },
            };
        }

        // Recognize zero-copy `slab.at(i).field`!
        if let Expression::CallExpression(call) = &m.object
            && let Expression::StaticMemberExpression(callee_m) = &call.callee
                && callee_m.property.name == "at" && call.arguments.len() == 1 {
                    let slab = self.check_expr(&callee_m.object, None, ctx);
                    if let Ty::SlabView(sid) = slab.ty {
                        let idx_ast = call.arguments[0].as_expression().unwrap();
                        let idx = self.check_index_expr(idx_ast, ctx);
                        let fsym = self.interner.intern(prop);
                        let Some((fidx, fty, frange, fbrand)) = self
                            .types
                            .struct_def(sid)
                            .find_field(fsym)
                            .map(|(i, f)| (i, f.ty, f.range, f.brand))
                        else {
                            self.diags.error(
                                "IBX1009",
                                span,
                                format!(
                                    "Row type `{}` has no field `{prop}`",
                                    self.types.struct_def(sid).name
                                ),
                                "Slab fields must match the declared `SlabView<Row>` schema.",
                                "Check the row struct field names.",
                            );
                            return err_expr(span);
                        };
                        ctx.explicit_brand_spans.insert(span, fbrand);
                        return Expr {
                            ty: fty,
                            span,
                            kind: ExprKind::SlabAtField {
                                slab: Box::new(slab),
                                struct_id: sid,
                                index: Box::new(idx),
                                field_idx: fidx,
                                unchecked: false,
                                range: frange,
                            },
                        };
                    }
                }

        // Math constants (`Math.PI`, `Math.E`, `Math.SQRT2`, `Math.LN2`).
        if let Expression::Identifier(id) = &m.object
            && id.name == "Math" {
                let val = match prop {
                    "PI" => Some(std::f64::consts::PI),
                    "E" => Some(std::f64::consts::E),
                    "SQRT2" => Some(std::f64::consts::SQRT_2),
                    "LN2" => Some(std::f64::consts::LN_2),
                    "LN10" => Some(std::f64::consts::LN_10),
                    _ => None,
                };
                if let Some(v) = val {
                    return Expr {
                        ty: Ty::F64,
                        span,
                        kind: ExprKind::LitF64(v),
                    };
                }
            }

        let base = self.check_expr(&m.object, None, ctx);
        if prop == "length" && base.ty.is_buffer() {
            ctx.explicit_brand_spans.insert(span, None);
            return Expr {
                ty: Ty::I32,
                span,
                kind: ExprKind::LengthGet {
                    buf: Box::new(base),
                },
            };
        }

        let fsym = self.interner.intern(prop);
        match base.ty {
            Ty::Struct(sid) => {
                if let Some((fidx, fty, fbrand)) = self
                    .types
                    .struct_def(sid)
                    .find_field(fsym)
                    .map(|(i, f)| (i, f.ty, f.brand))
                {
                    ctx.explicit_brand_spans.insert(span, fbrand);
                    Expr {
                        ty: fty,
                        span,
                        kind: ExprKind::FieldGet {
                            base: Box::new(base),
                            struct_id: sid,
                            field_idx: fidx,
                        },
                    }
                } else {
                    self.diags.error(
                        "IBX1009",
                        span,
                        format!("Struct `{}` has no field `{prop}`", self.types.struct_def(sid).name),
                        "Every property read must target a statically declared field.",
                        "Check the field name on the struct definition.",
                    );
                    err_expr(span)
                }
            }
            Ty::Union(uid) => {
                if fsym == self.kind_sym {
                    ctx.explicit_brand_spans.insert(span, None);
                    return Expr {
                        ty: Ty::I32,
                        span,
                        kind: ExprKind::UnionTag {
                            base: Box::new(base),
                            union_id: uid,
                        },
                    };
                }
                // Check if `base` is narrowed to a specific union arm inside `switch`/`if`!
                if let ExprKind::Local(lid) = base.kind
                    && let Some(&(n_uid, tag, arm_sid)) = ctx.narrowed.get(&lid)
                        && n_uid == uid
                            && let Some((fidx, fty, fbrand)) = self
                                .types
                                .struct_def(arm_sid)
                                .find_field(fsym)
                                .map(|(i, f)| (i, f.ty, f.brand))
                            {
                                ctx.explicit_brand_spans.insert(span, fbrand);
                                return Expr {
                                    ty: fty,
                                    span,
                                    kind: ExprKind::UnionFieldGet {
                                        base: Box::new(base),
                                        union_id: uid,
                                        arm_tag: tag,
                                        struct_id: arm_sid,
                                        field_idx: fidx,
                                    },
                                };
                            }
                self.diags.error(
                    "IBX1003",
                    span,
                    format!(
                        "Cannot read `.{prop}` directly on un-narrowed union `{}`",
                        self.types.union_def(uid).name
                    ),
                    "Narrow the union by checking `switch (x.kind)` or `if (x.kind === N)` before accessing variant payload fields.",
                    "Access this field inside `switch (x.kind) { case N: ... }` or `if (x.kind === N)`.",
                );
                err_expr(span)
            }
            Ty::Error => err_expr(span),
            other => {
                self.diags.error(
                    "IBX1009",
                    span,
                    format!("Type `{}` has no property `.{prop}`", other.display(&self.types)),
                    "Only declared struct fields, union `.kind`, and buffer `.length` are accessible.",
                    "Check the receiver type and property name.",
                );
                err_expr(span)
            }
        }
    }

    pub(crate) fn check_computed_member(&mut self, m: &ComputedMemberExpression<'_>, ctx: &mut FnCtx) -> Expr {
        let span = m.span.start;
        let buf = self.check_expr(&m.object, None, ctx);
        let elem_ty = match buf.ty {
            Ty::TypedArray(k) => k.elem_ty(),
            Ty::ValueArray(elem) => elem.ty(),
            Ty::BytesView | Ty::StrSlice => Ty::I32,
            Ty::Error => return err_expr(span),
            other => {
                self.diags.error(
                    "IBX1005",
                    span,
                    format!("Dynamic bracket indexing `obj[k]` is forbidden on `{}`", other.display(&self.types)),
                    "Bracket indexing is only allowed on `TypedArray`, `ValueArray<T>`, and `BytesView`.",
                    "Use static `.field` access on structs or `slab.at(i).field` on `SlabView<T>`.",
                );
                return err_expr(span);
            }
        };
        let index = self.check_index_expr(&m.expression, ctx);
        Expr {
            ty: elem_ty,
            span,
            kind: ExprKind::IndexGet {
                buf: Box::new(buf),
                index: Box::new(index),
                unchecked: false,
            },
        }
    }

    pub(crate) fn check_index_expr(&mut self, expr: &Expression<'_>, ctx: &mut FnCtx) -> Expr {
        let idx = self.check_expr(expr, Some(Ty::I32), ctx);
        if !idx.ty.is_int() && idx.ty != Ty::Error {
            self.diags.error(
                "IBX1003",
                idx.span,
                format!("Buffer index must be `i32` or `u32`, found `{}`", idx.ty.display(&self.types)),
                "Integer indices enable exact bounds proofs and zero float-to-int conversions inside loops.",
                "Annotate the index variable as `i32` or wrap with `i32(idx)`.",
            );
        }
        idx
    }

    pub(crate) fn check_arg(&mut self, arg: &Argument<'_>, expected: Option<Ty>, ctx: &mut FnCtx) -> Expr {
        match arg.as_expression() {
            Some(e) => self.check_expr(e, expected, ctx),
            None => {
                self.diags.error(
                    "IBX1005",
                    arg.span().start,
                    "Spread arguments (`...args`) are forbidden in Ibex TS",
                    "Static fixed-arity calls pass arguments directly in registers.",
                    "Pass fixed arguments explicitly.",
                );
                err_expr(arg.span().start)
            }
        }
    }

}
