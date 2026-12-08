//! Call, intrinsic, struct-literal, and member-access checking (split from `check_expr.rs`).
//!
//! @ref LLP 0020#12-operators-arithmetic--bounds-semantics — call and member checking

use oxc_ast::ast::*;

use crate::check::{Checker, FnCtx};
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

        // Method calls: `Math.<op>(...)`, `view.get(i)`, `arr.push(v)`, `slab.rowRev(i)`
        if let Some(sv_get) = self.try_check_struct_view_get_call(c, ctx) {
            return sv_get;
        }
        if let Expression::StaticMemberExpression(m) = &c.callee {
            if let Expression::Identifier(obj_id) = &m.object {
                if obj_id.name == "Math" {
                    return self.check_math_call(m.property.name.as_str(), &c.arguments, span, ctx);
                }
                if obj_id.name == "BigInt" {
                    return self.check_bigint_as_n(m.property.name.as_str(), &c.arguments, span, ctx);
                }
            }
            let obj = self.check_expr(&m.object, None, ctx);
            let method = m.property.name.as_str();
            match (obj.ty, method) {
                (Ty::ValueArray(elem), _) => {
                    if let Some(e) = self.check_value_array_method(obj, elem, method, &c.arguments, span, ctx) {
                        return e;
                    }
                    self.diags.error(
                        "IBX1009",
                        span,
                        format!("Unsupported `ValueArray` method `.{method}()`"),
                        "Supported `ValueArray<T>` methods: `push(v)`, `get(i)`, `set(i, v)`, `pop()`, `clear()`.",
                        "Use a supported `ValueArray<T>` method or indexed access `arr[i]`.",
                    );
                    return err_expr(span);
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
                        brand: None,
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
                    if !start.ty.is_index_int() && start.ty != Ty::Error {
                        self.expect_type(Ty::I32, start.ty, start.span, "`.subarray` start");
                    }
                    let end = if let Some(arg1) = c.arguments.get(1) {
                        let e = self.check_arg(arg1, Some(Ty::I32), ctx);
                        if !e.ty.is_index_int() && e.ty != Ty::Error {
                            self.expect_type(Ty::I32, e.ty, e.span, "`.subarray` end");
                        }
                        e
                    } else {
                        if !matches!(obj.kind, ExprKind::Local(_) | ExprKind::Global(_)) {
                            self.diags.error(
                                "IBX1010",
                                span,
                                "1-argument `.subarray(start)` requires a named buffer variable",
                                "Binding the receiver to a `const` guarantees single evaluation when defaulting `end` to `buf.length`.",
                                "Bind the receiver first: `const b = ...; b.subarray(start)`.",
                            );
                            return err_expr(span);
                        }
                        Expr::unbranded(Ty::I32, span, ExprKind::LengthGet { buf: Box::new(obj.clone()) })
                    };
                    return Expr {
                        ty: Ty::TypedArray(k),
                        span,
                        brand: None,
                        kind: ExprKind::Subarray {
                            base: Box::new(obj),
                            start: Box::new(start),
                            end: Box::new(end),
                            unchecked: false,
                        },
                    };
                }
                (ty, "slice" | "subarray") if ty.is_byte_source() => {
                    return self.check_bytes_slice_method(obj, method, &c.arguments, span, ctx);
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
                        brand: None,
                        kind: ExprKind::StrOp { op, args },
                    };
                }
                (Ty::Error, _) => return err_expr(span),
                _ => {
                    self.diags.error(
                        "IBX1005",
                        span,
                        format!(
                            "Unsupported method `.{method}()` on `{}`",
                            obj.ty.display(&self.types)
                        ),
                        "Supported methods: `Math.*`, `.subarray()`, `StrSlice`/`Bytes` helpers (`.eq`/`.startsWith`/`.contains`/`.compare`/`.hash32`), `StructView.get()`, `SlabView.at(i).field`/`.rowRev(i)`, and `ValueArray` (`.push`/`.get`/`.set`/`.pop`/`.clear`).",
                        "Write a standalone top-level function or an explicit `for` loop (run `ibex3c --ibx --guide` for supported APIs).",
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
        if cname == "clamp" {
            return self.check_clamp_call(c, expected, ctx);
        }
        if cname == "idiv53" || cname == "imod53" {
            return self.check_idiv53_call(c, cname == "idiv53", ctx);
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
            if matches!(arg.ty, Ty::BytesView | Ty::StrSlice) {
                return Expr::unbranded(Ty::BytesView, span, arg.kind);
            }
            let len_e = Expr {
                ty: Ty::I32,
                span,
                brand: None,
                kind: ExprKind::LengthGet {
                    buf: Box::new(arg.clone()),
                },
            };
            return Expr {
                ty: Ty::BytesView,
                span,
                brand: None,
                kind: ExprKind::StrSlice {
                    base: Box::new(arg),
                    start: Box::new(Expr {
                        ty: Ty::I32,
                        span,
                        brand: None,
                        kind: ExprKind::LitI32(0),
                    }),
                    end: Box::new(len_e),
                    unchecked: false,
                },
            };
        }

        // Scalar conversions: `i32(x)`, `u32(x)`, `i53(x)`, `i64(x)`, `u64(x)`, `f64(x)`
        if matches!(cname, "i32" | "u32" | "i53" | "i64" | "u64" | "f64") {
            let to = match cname {
                "i32" => Ty::I32,
                "u32" => Ty::U32,
                "i53" => Ty::I53,
                "i64" => Ty::I64,
                "u64" => Ty::U64,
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
            // Propagate target scalar type only into bare numeric/BigInt literals.
            let arg_hint = match &c.arguments[0] {
                Argument::NumericLiteral(_) | Argument::BigIntLiteral(_) => Some(to),
                Argument::UnaryExpression(u)
                    if u.operator == UnaryOperator::UnaryNegation
                        && matches!(
                            u.argument,
                            Expression::NumericLiteral(_) | Expression::BigIntLiteral(_)
                        ) =>
                {
                    Some(to)
                }
                _ => None,
            };
            let mut arg = self.check_arg(&c.arguments[0], arg_hint, ctx);
            if arg.ty != Ty::Error {
                let arg_brand = self.infer_expr_brand(&arg, ctx);
                self.expect_brand(None, arg_brand, arg.ty, arg.span, "scalar cast");
            }
            if arg.ty == to && !ctx.in_spec {
                arg.brand = None;
                return arg;
            }
            if !arg.ty.is_scalar() && arg.ty != Ty::Error {
                self.diags.error(
                    "IBX1003",
                    span,
                    format!("Cannot convert `{}` with `{cname}()`", arg.ty.display(&self.types)),
                    "Only scalar types (`i32`, `u32`, `i53`, `i64`, `u64`, `f64`, `boolean`) can be converted.",
                    "Pass a numeric or boolean value.",
                );
                return err_expr(span);
            }
            let mode = match (to, arg.ty) {
                (Ty::F64, _) | (_, Ty::Bool) => CastMode::Wrap,
                (Ty::I53, Ty::I32 | Ty::U32) => CastMode::Wrap,
                (Ty::I64, Ty::I32 | Ty::U32 | Ty::I53) => CastMode::Wrap,
                (Ty::U64, Ty::U32) => CastMode::Wrap,
                _ => CastMode::Checked { unchecked: false },
            };
            return Expr {
                ty: to,
                span,
                brand: None,
                kind: ExprKind::Cast {
                    to,
                    arg: Box::new(arg),
                    mode,
                },
            };
        }

        if let Some(e) = self.try_check_i64_or_float_bits_call(cname, c, ctx) {
            return e;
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
                brand: None,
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
                brand: None,
                kind: ExprKind::Math {
                    op: MathOp::F64TotalCmp,
                    args: vec![a, b],
                },
            };
        }

        if cname == "openStructView" || cname == "openPackedStructView" {
            self.diags.error(
                "IBX1087",
                span,
                format!("`{cname}<Row>(buf, LAYOUT)` must be bound directly to a `const` local variable"),
                "Binding `StructView<Row>` to a `const` local keeps direct aliasing provenance onto the backing `Uint8Array` (`LLP 0020.015 §2.3`).",
                format!("Write `const view = {cname}<Row>(buf, LAYOUT);` and pass the underlying `Uint8Array` across functions."),
            );
            return err_expr(span);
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
            if self.types.struct_def(sid).is_skolem {
                self.diags.error(
                    "IBX1005",
                    span,
                    "`openSlab<T>` cannot be parameterized over an opaque generic type parameter",
                    "IBSL v1 slabs require a concrete flat scalar POD row layout.",
                    "Use a concrete `Value<Row>` type argument for `openSlab`.",
                );
                return err_expr(span);
            }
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
                self.validate_open_slab_layout(sid, layout_arg, span, ctx);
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
                brand: None,
                kind: ExprKind::OpenSlab {
                    struct_id: sid,
                    bytes: Box::new(bytes),
                },
            };
        }

        // v0.12 FixedArray<T, N> constructors (`fixedArray`, `fixedArrayOf`, `fixedArrayInit`).
        if let Some(fa) = self.try_check_fixed_array_call(cname, c, expected, ctx) {
            return fa;
        }

        // Branch-prediction hints (`likely(cond)` / `unlikely(cond)`).
        if matches!(cname, "likely" | "unlikely") {
            if c.arguments.len() != 1 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(cond)` expects 1 argument"),
                    "Branch-prediction hints take a single boolean condition.",
                    format!("Call `{cname}(cond)`."),
                );
                return err_expr(span);
            }
            let arg = self.check_arg_v02(&c.arguments[0], Some(Ty::Bool), ctx);
            self.expect_type(Ty::Bool, arg.ty, arg.span, cname);
            let op = if cname == "likely" {
                UnOp::Likely
            } else {
                UnOp::Unlikely
            };
            return Expr::unbranded(Ty::Bool, span, ExprKind::Un { op, arg: Box::new(arg) });
        }
        if cname == "sha256CompressBlock" {
            self.diags.error(
                "IBX1005",
                span,
                "`sha256CompressBlock(...)` returns `void` and must be used as a statement".to_owned(),
                "In-place SHA-256 block compression cannot be nested inside an expression.",
                "Write `sha256CompressBlock(state, src, offset);` as its own statement.",
            );
            return err_expr(span);
        }

        // v0.12 portable fixed-width SIMD (`f32x4`, `i32x4`, `u8x16`).
        if let Some(sv) = self.try_check_simd_call(cname, c, ctx) {
            return sv;
        }

        // v0.2 byte-string, binary LE codec, and constant table intrinsics.
        if let Some(v02) = self.try_check_v02_call(cname, c, ctx) {
            return v02;
        }

        if matches!(cname, "openU8Arena" | "openI32Arena" | "openU32Arena" | "openF64Arena" | "arenaAlloc") {
            self.diags.error(
                "IBX1162",
                span,
                format!("`{cname}(...)` must be bound directly in a `const` declaration"),
                "Typed `BumpArena` handles and carved slices must be bound directly in straight-line `const` statements (`LLP 0020.021 §3.3`).",
                format!("Write `const x = {cname}(...);`."),
            );
            return err_expr(span);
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
                let exp_q = sig.params[idx];
                let e = self.check_arg(a, Some(exp_q.nom.ty), ctx);
                self.expect_type(
                    exp_q.nom.ty,
                    e.ty,
                    e.span,
                    &format!("argument {} of `{cname}`", idx + 1),
                );
                self.expect_brand(
                    exp_q.nom.brand,
                    self.infer_expr_brand(&e, ctx),
                    exp_q.nom.ty,
                    e.span,
                    &format!("argument {} of `{cname}`", idx + 1),
                );
                args.push(e);
            }
            return Expr {
                ty: sig.ret.nom.ty,
                span,
                brand: sig.ret.nom.brand,
                kind: ExprKind::CallParam { param: lid, args },
            };
        }

        // User-defined static or generic function call.
        let Some(sym) = self.interner.get(cname) else {
            let fix = if let Some(std_mod) = crate::guide::find_std_symbol_module(cname) {
                format!("Import `{cname}` from `{std_mod}`: `import {{ {cname} }} from \"{std_mod}\";` (inspect with `ibex3c --ibx --guide {std_mod}`).")
            } else {
                format!("Declare `function {cname}(...): ...` or import it from `@ibex/prelude` / `@ibex/std/*` (see `ibex3c --ibx --guide std`).")
            };
            self.diags.error(
                "IBX1009",
                span,
                format!("Unknown function `{cname}`"),
                "Every called function must be declared in this module, imported, or be a built-in intrinsic.",
                fix,
            );
            return err_expr(span);
        };
        if self.generic_fns.contains_key(&sym) {
            return self.check_generic_fn_call(sym, c, expected, ctx);
        }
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
        if let Some(flat_args) = self.check_fn_call_with_bundles(&sig, c, ctx) {
            return Expr::branded(
                sig.ret_ty,
                span,
                ExprKind::Call {
                    callee: fn_id,
                    args: flat_args,
                },
                sig.ret_brand,
            );
        }
        let param_labels: Vec<String> = sig
            .params
            .iter()
            .map(|p| {
                let t = p.2.display(&self.types);
                let wrapped = match p.3 {
                    ParamMode::In if matches!(p.2, Ty::TypedArray(_)) => format!("In<{t}>"),
                    ParamMode::Out if matches!(p.2, Ty::TypedArray(_)) => format!("Out<{t}>"),
                    ParamMode::InOut if matches!(p.2, Ty::TypedArray(_)) => format!("InOut<{t}>"),
                    _ => t,
                };
                format!("{}: {wrapped}", p.0)
            })
            .collect();
        let sig_str = format!(
            "{cname}({}): {}",
            param_labels.join(", "),
            sig.ret_ty.display(&self.types)
        );
        if c.arguments.len() != sig.params.len() {
            self.diags.error(
                "IBX1010",
                span,
                format!(
                    "Function `{cname}` expects {} argument(s), got {}",
                    sig.params.len(),
                    c.arguments.len()
                ),
                format!("Signature is `{sig_str}`."),
                format!("Pass {} argument(s) matching `{sig_str}`.", sig.params.len()),
            );
            return Expr::branded(
                sig.ret_ty,
                span,
                ExprKind::Call {
                    callee: fn_id,
                    args: Vec::new(),
                },
                sig.ret_brand,
            );
        }
        let mut args = Vec::with_capacity(sig.params.len());
        for (idx, a) in c.arguments.iter().enumerate() {
            let expected_ty = sig.params[idx].2;
            let param_label = &param_labels[idx];
            let expr = self.check_arg(a, Some(expected_ty), ctx);
            self.expect_type(
                expected_ty,
                expr.ty,
                expr.span,
                &format!("argument {} (`{param_label}`) of `{sig_str}`", idx + 1),
            );
            self.expect_brand(
                sig.param_brands.get(idx).copied().flatten(),
                self.infer_expr_brand(&expr, ctx),
                expected_ty,
                expr.span,
                &format!("argument {} of `{cname}`", idx + 1),
            );
            self.check_va_call_arg(expected_ty, &expr);
            args.push(expr);
        }
        Expr::branded(
            sig.ret_ty,
            span,
            ExprKind::Call {
                callee: fn_id,
                args,
            },
            sig.ret_brand,
        )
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
                    brand: None,
                    kind: ExprKind::Math {
                        op,
                        args: vec![acc, next],
                    },
                };
            }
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
                brand: None,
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
                if !e.ty.is_index_int() && e.ty != Ty::Error {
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
            brand: None,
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
            if !len.ty.is_index_int() && len.ty != Ty::Error {
                self.diags.error(
                    "IBX1092",
                    len.span,
                    format!("`new {name}(len)` length must be `i32`/`u32`/`i53`, found `{}`", len.ty.display(&self.types)),
                    "64-bit `i64`/`u64` values cannot be used directly as TypedArray lengths or indices.",
                    "Convert explicitly with `i32(len)`.",
                );
            }
            return Expr {
                ty: Ty::TypedArray(kind),
                span,
                brand: None,
                kind: ExprKind::NewTypedArray {
                    kind,
                    len: Box::new(len),
                    stack_promoted: false,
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
            if let ValueElem::Struct(sid) = elem
                && self.types.struct_def(sid).is_skolem
            {
                self.diags.error(
                    "IBX1005",
                    span,
                    "`new ValueArray<T>(cap)` cannot be parameterized over an opaque generic type parameter",
                    "Contiguous `ValueArray<T>` buffers require a concrete flat POD struct or discriminated union layout.",
                    "Instantiate `ValueArray` with a concrete `Value<T>` type or pass a caller-owned buffer.",
                );
                return err_expr(span);
            }
            let cap = if n.arguments.is_empty() {
                Expr {
                    ty: Ty::I32,
                    span,
                    brand: None,
                    kind: ExprKind::LitI32(16),
                }
            } else {
                let e = self.check_arg(&n.arguments[0], Some(Ty::I32), ctx);
                if !e.ty.is_index_int() && e.ty != Ty::Error {
                    self.expect_type(Ty::I32, e.ty, e.span, "`new ValueArray(cap)`");
                }
                e
            };
            return Expr {
                ty: Ty::ValueArray(elem),
                span,
                brand: None,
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

}
