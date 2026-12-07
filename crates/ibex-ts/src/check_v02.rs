//! v0.2 intrinsic & non-capturing callback checking (`StrSlice`, `bytes(...)`, binary LE codecs,
//! constant lookup tables, and non-capturing arrow callbacks for compile-time monomorphization).
//!
//! @ref LLP 0017.001#23-invariant-defined-expressiveness-fence — v0.2 zero-runtime intrinsics

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx, extract_const_i32_expr};
use crate::check_expr::err_expr;
use crate::ir::*;
use crate::types::*;

impl Checker {
    /// Handle `writeU16LE`/`writeI16LE`/`writeI32LE`/`writeU32LE`/`writeF32LE`/`writeF64LE` statements.
    pub(crate) fn try_check_binary_write_stmt(
        &mut self,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let Expression::Identifier(id) = &c.callee else {
            return false;
        };
        let Some(kind) = (match id.name.as_str() {
            "writeU16LE" => Some(BinaryKind::U16),
            "writeI16LE" => Some(BinaryKind::I16),
            "writeI32LE" => Some(BinaryKind::I32),
            "writeU32LE" => Some(BinaryKind::U32),
            "writeF32LE" => Some(BinaryKind::F32),
            "writeF64LE" => Some(BinaryKind::F64),
            "writeU16BE" => Some(BinaryKind::U16BE),
            "writeI16BE" => Some(BinaryKind::I16BE),
            "writeI32BE" => Some(BinaryKind::I32BE),
            "writeU32BE" => Some(BinaryKind::U32BE),
            "writeF32BE" => Some(BinaryKind::F32BE),
            "writeF64BE" => Some(BinaryKind::F64BE),
            _ => None,
        }) else {
            return false;
        };
        let span = c.span.start;
        let name = id.name.as_str();
        if c.arguments.len() != 3 {
            self.diags.error(
                "IBX1010",
                span,
                format!("`{name}(buf, offset, value)` expects 3 arguments"),
                "Binary little-endian writes take a mutable `Uint8Array`, byte offset, and scalar value.",
                format!("Call `{name}(buf, off, val)`."),
            );
            return true;
        }
        let buf = self.check_arg_v02(&c.arguments[0], None, ctx);
        if self.is_readonly_buf(&buf, ctx) {
            self.diags.error(
                "IBX1040",
                buf.span,
                format!("`{name}` cannot write into read-only (`Readonly<T>` / `In<T>` / `ConstTable`) buffer"),
                "FDAVS forbids mutating read-only buffers (LLP 0017.005 G5).",
                "Pass a mutable `Out<Uint8Array>` or `InOut<Uint8Array>` parameter.",
            );
            return true;
        }
        if buf.ty != Ty::TypedArray(TaKind::U8) && buf.ty != Ty::Error {
            self.diags.error(
                "IBX1008",
                buf.span,
                format!(
                    "`{name}` requires a mutable `Uint8Array`, found `{}`",
                    buf.ty.display(&self.types)
                ),
                "`BytesView` and `StrSlice` are read-only; binary writes mutate a caller-owned `Uint8Array`.",
                "Pass a mutable `Uint8Array` buffer.",
            );
        }
        let offset = self.check_arg_v02(&c.arguments[1], Some(Ty::I32), ctx);
        if !offset.ty.is_int() && offset.ty != Ty::Error {
            self.diags.error(
                "IBX1003",
                offset.span,
                format!(
                    "`{name}` byte offset must be `i32` or `u32`, found `{}`",
                    offset.ty.display(&self.types)
                ),
                "Binary codec offsets are integer byte indices.",
                "Pass an `i32` or `u32` byte offset.",
            );
        }
        let val_ty = kind.val_ty();
        let value = self.check_arg_v02(&c.arguments[2], Some(val_ty), ctx);
        self.expect_type(val_ty, value.ty, value.span, name);
        out.push(Stmt::BinaryWrite {
            kind,
            buf,
            offset,
            value,
            unchecked: false,
            span,
        });
        true
    }

    /// Try checking v0.2 expression intrinsics (`bytes`, `str*`, `read*LE`, `*Table`).
    pub(crate) fn try_check_v02_call(
        &mut self,
        cname: &str,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        let span = c.span.start;

        // 1. Compile-time UTF-8 byte literal: `bytes("...")`
        if cname == "bytes" {
            if c.arguments.len() != 1 {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`bytes(\"...\")` expects exactly 1 string literal argument",
                    "Compile-time UTF-8 byte literals allocate zero heap memory at runtime.",
                    "Call `bytes(\"hello\")` with a static string literal.",
                );
                return Some(err_expr(span));
            }
            if let Some(Expression::StringLiteral(lit)) = c.arguments[0].as_expression() {
                let bytes = lit.value.as_str().unwrap_or("").as_bytes().to_vec();
                return Some(Expr {
                    ty: Ty::StrSlice,
                    span,
                    kind: ExprKind::BytesLit(bytes),
                });
            }
            self.diags.error(
                "IBX1005",
                span,
                "`bytes(...)` argument must be a string literal",
                "Dynamic strings are outside the zero-runtime core; `bytes(\"...\")` embeds static UTF-8 rodata.",
                "Pass a literal string such as `bytes(\"prefix\")`.",
            );
            return Some(err_expr(span));
        }

        // 2. Zero-copy byte subslice: `strSlice(s, start, end)`
        if cname == "strSlice" {
            if c.arguments.len() != 3 {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`strSlice(s, start, end)` expects 3 arguments",
                    "Returns a bounds-checked zero-copy `StrSlice` over bytes `[start..end)`.",
                    "Call `strSlice(buf, start, end)`.",
                );
                return Some(err_expr(span));
            }
            let base = self.check_arg_v02(&c.arguments[0], None, ctx);
            if !base.ty.is_byte_source() && base.ty != Ty::Error {
                self.diags.error(
                    "IBX1003",
                    base.span,
                    format!(
                        "`strSlice` requires `StrSlice`, `BytesView`, or `Uint8Array`, found `{}`",
                        base.ty.display(&self.types)
                    ),
                    "Byte slicing operates only on contiguous byte buffers.",
                    "Pass a `StrSlice`, `BytesView`, or `Uint8Array`.",
                );
            }
            let start = self.check_arg_v02(&c.arguments[1], Some(Ty::I32), ctx);
            let end = self.check_arg_v02(&c.arguments[2], Some(Ty::I32), ctx);
            if !start.ty.is_int() && start.ty != Ty::Error {
                self.expect_type(Ty::I32, start.ty, start.span, "`strSlice` start");
            }
            if !end.ty.is_int() && end.ty != Ty::Error {
                self.expect_type(Ty::I32, end.ty, end.span, "`strSlice` end");
            }
            return Some(Expr {
                ty: Ty::StrSlice,
                span,
                kind: ExprKind::StrSlice {
                    base: Box::new(base),
                    start: Box::new(start),
                    end: Box::new(end),
                },
            });
        }

        // 2b. Zero-copy typed-array or byte subview: `subview(buf, start, end)`
        if cname == "subview" {
            if c.arguments.len() != 3 {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`subview(buf, start, end)` expects 3 arguments",
                    "Returns a zero-copy bounds-checked view over `[start..end)`.",
                    "Call `subview(buf, start, end)`.",
                );
                return Some(err_expr(span));
            }
            let base = self.check_arg_v02(&c.arguments[0], None, ctx);
            let start = self.check_arg_v02(&c.arguments[1], Some(Ty::I32), ctx);
            let end = self.check_arg_v02(&c.arguments[2], Some(Ty::I32), ctx);
            if !start.ty.is_int() && start.ty != Ty::Error {
                self.expect_type(Ty::I32, start.ty, start.span, "`subview` start");
            }
            if !end.ty.is_int() && end.ty != Ty::Error {
                self.expect_type(Ty::I32, end.ty, end.span, "`subview` end");
            }
            return match base.ty {
                Ty::TypedArray(k) => Some(Expr {
                    ty: Ty::TypedArray(k),
                    span,
                    kind: ExprKind::Subarray {
                        base: Box::new(base),
                        start: Box::new(start),
                        end: Box::new(end),
                        unchecked: false,
                    },
                }),
                Ty::BytesView | Ty::StrSlice => Some(Expr {
                    ty: Ty::StrSlice,
                    span,
                    kind: ExprKind::StrSlice {
                        base: Box::new(base),
                        start: Box::new(start),
                        end: Box::new(end),
                    },
                }),
                Ty::Error => Some(err_expr(span)),
                other => {
                    self.diags.error(
                        "IBX1003",
                        base.span,
                        format!("`subview` expects a `TypedArray` or `Bytes`, found `{}`", other.display(&self.types)),
                        "Zero-copy subviews operate on contiguous typed arrays or byte views.",
                        "Pass a `TypedArray`, `Bytes`, or `StrSlice`.",
                    );
                    Some(err_expr(span))
                }
            };
        }

        // 3. Zero-allocation byte-string intrinsics (`strEq`, `strStartsWith`, `strContains`, ...)
        if let Some(op) = match cname {
            "strEq" => Some(StrOp::Eq),
            "strStartsWith" => Some(StrOp::StartsWith),
            "strContains" => Some(StrOp::Contains),
            "strContainsAsciiFold" => Some(StrOp::ContainsAsciiFold),
            "strCompare" => Some(StrOp::Compare),
            "strHash32" => Some(StrOp::Hash32),
            _ => None,
        } {
            let arity = op.arity();
            if c.arguments.len() != arity {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}` expects {arity} argument(s), got {}", c.arguments.len()),
                    "Byte-slice intrinsics have fixed arity.",
                    format!("Pass {arity} byte-slice argument(s) to `{cname}`."),
                );
                return Some(err_expr(span));
            }
            let mut args = Vec::with_capacity(arity);
            for a in &c.arguments {
                let e = self.check_arg_v02(a, None, ctx);
                if !e.ty.is_byte_source() && e.ty != Ty::Error {
                    self.diags.error(
                        "IBX1003",
                        e.span,
                        format!(
                            "`{cname}` expects `StrSlice`, `BytesView`, or `Uint8Array`, found `{}`",
                            e.ty.display(&self.types)
                        ),
                        "Byte-string intrinsics inspect UTF-8 byte slices with zero allocation.",
                        "Pass a `StrSlice`, `BytesView`, `Uint8Array`, or `bytes(\"...\")`.",
                    );
                }
                args.push(e);
            }
            return Some(Expr {
                ty: op.ret_ty(),
                span,
                kind: ExprKind::StrOp { op, args },
            });
        }

        // 4. Little- and big-endian binary reads (`read*LE` / `read*BE`)
        if let Some(kind) = match cname {
            "readU16LE" => Some(BinaryKind::U16),
            "readI16LE" => Some(BinaryKind::I16),
            "readI32LE" => Some(BinaryKind::I32),
            "readU32LE" => Some(BinaryKind::U32),
            "readF32LE" => Some(BinaryKind::F32),
            "readF64LE" => Some(BinaryKind::F64),
            "readU16BE" => Some(BinaryKind::U16BE),
            "readI16BE" => Some(BinaryKind::I16BE),
            "readI32BE" => Some(BinaryKind::I32BE),
            "readU32BE" => Some(BinaryKind::U32BE),
            "readF32BE" => Some(BinaryKind::F32BE),
            "readF64BE" => Some(BinaryKind::F64BE),
            _ => None,
        } {
            if c.arguments.len() != 2 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(buf, offset)` expects 2 arguments"),
                    "Binary little-endian reads take a byte buffer and integer byte offset.",
                    format!("Call `{cname}(buf, off)`."),
                );
                return Some(err_expr(span));
            }
            let buf = self.check_arg_v02(&c.arguments[0], None, ctx);
            if !buf.ty.is_byte_source() && buf.ty != Ty::Error {
                self.diags.error(
                    "IBX1003",
                    buf.span,
                    format!(
                        "`{cname}` expects `Uint8Array`, `BytesView`, or `StrSlice`, found `{}`",
                        buf.ty.display(&self.types)
                    ),
                    "Binary codec reads operate on raw byte buffers.",
                    "Pass a `Uint8Array`, `BytesView`, or `StrSlice`.",
                );
            }
            let offset = self.check_arg_v02(&c.arguments[1], Some(Ty::I32), ctx);
            if !offset.ty.is_int() && offset.ty != Ty::Error {
                self.expect_type(Ty::I32, offset.ty, offset.span, "`read*LE` offset");
            }
            return Some(Expr {
                ty: kind.val_ty(),
                span,
                kind: ExprKind::BinaryRead {
                    kind,
                    buf: Box::new(buf),
                    offset: Box::new(offset),
                    unchecked: false,
                },
            });
        }

        // 5. Compile-time constant lookup tables (`f64Table`, `f32Table`, `i32Table`, `u32Table`, `u8Table`)
        if let Some(ta_kind) = match cname {
            "f64Table" => Some(TaKind::F64),
            "f32Table" => Some(TaKind::F32),
            "i32Table" => Some(TaKind::I32),
            "u32Table" => Some(TaKind::U32),
            "u8Table" => Some(TaKind::U8),
            _ => None,
        } {
            return Some(self.check_const_table_call(cname, ta_kind, &c.arguments, span));
        }

        None
    }

    pub(crate) fn check_const_table_call(
        &mut self,
        cname: &str,
        kind: TaKind,
        arguments: &[Argument<'_>],
        span: u32,
    ) -> Expr {
        let Some(Expression::ArrayExpression(arr)) =
            arguments.first().and_then(|a| a.as_expression())
        else {
            self.diags.error(
                "IBX1005",
                span,
                format!("`{cname}([...])` requires an array literal of numeric constants"),
                "Constant lookup tables emit static read-only arrays with zero runtime allocation.",
                format!("Write `const LUT = {cname}([1, 2, 3]);`."),
            );
            return err_expr(span);
        };
        if arguments.len() != 1 {
            self.diags.error(
                "IBX1010",
                span,
                format!("`{cname}([...])` expects exactly 1 array literal argument"),
                "Pass a single array of numeric constants.",
                format!("Call `{cname}([...])`."),
            );
            return err_expr(span);
        }
        let mut nums = Vec::with_capacity(arr.elements.len());
        let mut elem_spans = Vec::with_capacity(arr.elements.len());
        for el in &arr.elements {
            let Some(e) = el.as_expression() else {
                self.diags.error(
                    "IBX1005",
                    el.span().start,
                    format!("`{cname}` elements must be numeric literals (no holes/spreads)"),
                    "Constant lookup tables are emitted directly into static rodata.",
                    "Use plain numeric literals.",
                );
                continue;
            };
            if let Some(v) = extract_const_f64_expr(e) {
                nums.push(v);
                elem_spans.push(e.span().start);
            } else {
                self.diags.error(
                    "IBX1005",
                    e.span().start,
                    format!("`{cname}` element must be a constant numeric literal"),
                    "Constant lookup tables are evaluated at compile time.",
                    "Replace with a numeric literal.",
                );
            }
        }
        let data = match kind {
            TaKind::F64 => ConstTableData::F64(nums),
            TaKind::F32 => ConstTableData::F32(nums.into_iter().map(|v| v as f32).collect()),
            TaKind::I32 => {
                let mut out = Vec::with_capacity(nums.len());
                for (v, es) in nums.into_iter().zip(elem_spans) {
                    if !v.is_finite() || v.fract() != 0.0 || v < i32::MIN as f64 || v > i32::MAX as f64 {
                        self.diags.error(
                            "IBX1003",
                            es,
                            format!("`{cname}` element `{v}` is out of exact `i32` range"),
                            "Constant integer tables reject silent truncation or saturation.",
                            "Use an exact integer literal in `-2147483648..=2147483647`.",
                        );
                    } else {
                        out.push(v as i32);
                    }
                }
                ConstTableData::I32(out)
            }
            TaKind::U32 => {
                let mut out = Vec::with_capacity(nums.len());
                for (v, es) in nums.into_iter().zip(elem_spans) {
                    if !v.is_finite() || v.fract() != 0.0 || v < 0.0 || v > u32::MAX as f64 {
                        self.diags.error(
                            "IBX1003",
                            es,
                            format!("`{cname}` element `{v}` is out of exact `u32` range"),
                            "Constant unsigned tables reject silent truncation or saturation.",
                            "Use an exact integer literal in `0..=4294967295`.",
                        );
                    } else {
                        out.push(v as u32);
                    }
                }
                ConstTableData::U32(out)
            }
            TaKind::U8 => {
                let mut out = Vec::with_capacity(nums.len());
                for (v, es) in nums.into_iter().zip(elem_spans) {
                    if !v.is_finite() || v.fract() != 0.0 || !(0.0..=255.0).contains(&v) {
                        self.diags.error(
                            "IBX1003",
                            es,
                            format!("`{cname}` element `{v}` is out of exact `u8` range `0..=255`"),
                            "Constant byte tables reject silent truncation or saturation.",
                            "Use an exact integer literal in `0..=255`.",
                        );
                    } else {
                        out.push(v as u8);
                    }
                }
                ConstTableData::U8(out)
            }
            _ => ConstTableData::F64(nums),
        };
        Expr {
            ty: Ty::TypedArray(kind),
            span,
            kind: ExprKind::ConstTable(data),
        }
    }

    /// Lower a non-capturing arrow function passed to a `Ty::Fn(sig_id)` parameter into a private
    /// top-level `Function` so `monomorph.rs` specializes all call sites to direct C/JS calls.
    pub(crate) fn check_non_capturing_arrow(
        &mut self,
        arrow: &ArrowFunctionExpression<'_>,
        expected: Option<Ty>,
        outer_ctx: &FnCtx,
    ) -> Expr {
        let span = arrow.span.start;
        let expected_sig = match expected {
            Some(Ty::Fn(sig_id)) => Some(self.types.fn_sig(sig_id).clone()),
            _ => None,
        };
        if expected_sig.is_none() {
            self.diags.error(
                "IBX1005",
                span,
                "Arrow functions may only be passed to compile-time function parameters (`(a: T) => R`)",
                "Ibex TS monomorphizes non-capturing callbacks at compile time with zero runtime closures.",
                "Pass this arrow directly as an argument to a helper declaring a function parameter type, or declare a named top-level `function`.",
            );
            return err_expr(span);
        }
        if arrow.r#async || arrow.params.rest.is_some() {
            self.diags.error(
                "IBX1005",
                span,
                "`async` and rest-parameter arrow callbacks are forbidden in Ibex TS",
                "Monomorphized callbacks compile to direct synchronous C/JS functions.",
                "Use a synchronous fixed-arity arrow `(a: i32, b: i32): i32 => ...`.",
            );
            return err_expr(span);
        }

        let exp = expected_sig.unwrap();
        let ret_ty = match &arrow.return_type {
            Some(rt) => self.resolve_type(&rt.type_annotation),
            None => exp.ret,
        };
        let mut fn_ctx = FnCtx::new(ret_ty);
        let mut params = Vec::with_capacity(arrow.params.items.len());
        let mut param_tys = Vec::with_capacity(arrow.params.items.len());
        for (idx, p) in arrow.params.items.iter().enumerate() {
            let BindingPattern::BindingIdentifier(pid) = &p.pattern else {
                self.diags.error(
                    "IBX1005",
                    p.span.start,
                    "Destructuring parameters are not supported in arrow callbacks",
                    "Use plain named parameters.",
                    "Name each parameter directly.",
                );
                continue;
            };
            let pty = match &p.type_annotation {
                Some(ann) => self.resolve_type(&ann.type_annotation),
                None => exp.params.get(idx).copied().unwrap_or(Ty::Error),
            };
            let pname = pid.name.to_string();
            let psym = self.interner.intern(&pname);
            let lid = fn_ctx.add_local(pname, psym, pty, false, true);
            params.push(lid);
            param_tys.push(pty);
        }

        // Track outer local names so if the arrow references one we report a crystal-clear IBX1019!
        let prev_outer = std::mem::take(&mut self.outer_capture_syms);
        for l in &outer_ctx.locals {
            self.outer_capture_syms.insert(l.sym);
        }

        let mut body = Vec::new();
        match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                for s in &fb.statements {
                    self.check_stmt(s, &mut fn_ctx, &mut body);
                }
            }
            expr_body => {
                let val = self.check_expr(expr_body.to_expression(), Some(ret_ty), &mut fn_ctx);
                let vspan = val.span;
                if ret_ty != Ty::Void {
                    self.expect_type(ret_ty, val.ty, vspan, "arrow return value");
                    body.push(Stmt::Return {
                        value: Some(val),
                        span: vspan,
                    });
                } else {
                    body.push(Stmt::ExprStmt {
                        expr: val,
                        span: vspan,
                    });
                }
            }
        }
        self.outer_capture_syms = prev_outer;

        let actual_sig_id = self.types.intern_fn_sig(param_tys, ret_ty);
        let fn_id = FnId((self.fn_sigs.len() + self.synthetic_fns.len()) as u32);
        let name = format!("__ibx_cb_{}", self.synthetic_fns.len());
        let sym = self.interner.intern(&name);
        self.synthetic_fns.push(crate::ir::Function {
            id: fn_id,
            name,
            sym,
            exported: false,
            params,
            ret_ty,
            ret_range: None,
            ret_brand: None,
            body_open_brace_end: span,
            locals: fn_ctx.locals,
            body,
            req: CertReq::default(),
            entry_exclusivity_pairs: Vec::new(),
            guaranteed_disjoint_pairs: Vec::new(),
            written_params: Vec::new(),
            unchecked_depends_on_requires: false,
            span,
        });
        Expr {
            ty: Ty::Fn(actual_sig_id),
            span,
            kind: ExprKind::FnRef(fn_id),
        }
    }

    fn check_arg_v02(&mut self, arg: &Argument<'_>, expected: Option<Ty>, ctx: &mut FnCtx) -> Expr {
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

pub(crate) fn extract_const_f64_expr(e: &Expression<'_>) -> Option<f64> {
    match e {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
            extract_const_f64_expr(&u.argument).map(|v| -v)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryPlus => {
            extract_const_f64_expr(&u.argument)
        }
        Expression::ParenthesizedExpression(p) => extract_const_f64_expr(&p.expression),
        _ => extract_const_i32_expr(e).map(|v| v as f64),
    }
}
