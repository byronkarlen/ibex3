//! v0.2 intrinsic & non-capturing callback checking (`StrSlice`, `bytes(...)`, binary LE codecs,
//! constant lookup tables, and non-capturing arrow callbacks for compile-time monomorphization).
//!
//! @ref LLP 0020.001#23-invariant-defined-expressiveness-fence — v0.2 zero-runtime intrinsics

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
            "writeI64LE" => Some(BinaryKind::I64),
            "writeU64LE" => Some(BinaryKind::U64),
            "writeF32LE" => Some(BinaryKind::F32),
            "writeF64LE" => Some(BinaryKind::F64),
            "writeU16BE" => Some(BinaryKind::U16BE),
            "writeI16BE" => Some(BinaryKind::I16BE),
            "writeI32BE" => Some(BinaryKind::I32BE),
            "writeU32BE" => Some(BinaryKind::U32BE),
            "writeI64BE" => Some(BinaryKind::I64BE),
            "writeU64BE" => Some(BinaryKind::U64BE),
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
                "FDAVS forbids mutating read-only buffers (LLP 0020.005 G5).",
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
        if !offset.ty.is_index_int() && offset.ty != Ty::Error {
            self.diags.error(
                "IBX1092",
                offset.span,
                format!(
                    "`{name}` byte offset must be `i32`/`u32`/`i53`, found `{}`",
                    offset.ty.display(&self.types)
                ),
                "Binary codec offsets are 32/53-bit integer byte indices.",
                "Pass an `i32` or `u32` byte offset (convert 64-bit offsets via `i32(off)`).",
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

        // 0-. Closed-set UTF-8 byte-string dispatch (`matchBytes`, `matchBytesRange` — `LLP 0020.018 §3.3`).
        if let Some(e) = self.try_check_match_bytes_call(cname, c, ctx) {
            return Some(e);
        }

        // 0. Stateless buffer-formatting builtins (`LLP 0020.009 M1.5`, `LLP 0020.018 §3.1`).
        if let Some(fmt_kind) = match cname {
            "writeBytes" => Some(BufFormatKind::Bytes),
            "writeI32Dec" => Some(BufFormatKind::I32Dec),
            "writeU32Dec" => Some(BufFormatKind::U32Dec),
            "writeF64Dec" => Some(BufFormatKind::F64Dec),
            "writeJsonStr" => Some(BufFormatKind::JsonStr),
            _ => None,
        } {
            if c.arguments.len() != 3 {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!("`{cname}(buf, offset, value)` expects 3 arguments"),
                    "Stateless formatting builtins take a mutable `Uint8Array`, byte offset, and value, returning the new byte cursor `i32`.",
                    format!("Call `{cname}(buf, pos, val)`."),
                );
                return Some(err_expr(span));
            }
            let buf = self.check_arg_v02(&c.arguments[0], None, ctx);
            if matches!(&buf.kind, ExprKind::Local(l) if ctx.locals[l.0 as usize].is_capture) {
                self.diags.error(
                    "IBX1019",
                    buf.span,
                    format!("`{cname}` cannot mutate captured outer buffer"),
                    "Captured outer buffers are lifted as read-only `In<T>` views (`LLP 0020.009 M1.3`).",
                    "Pass writable output buffers as explicit parameters.",
                );
                return Some(err_expr(span));
            }
            if self.is_readonly_buf(&buf, ctx) {
                self.diags.error(
                    "IBX1040",
                    buf.span,
                    format!("`{cname}` cannot write into read-only (`Readonly<T>` / `In<T>` / `ConstTable`) buffer"),
                    "FDAVS forbids mutating read-only buffers (LLP 0020.005 G5).",
                    "Pass a mutable `Out<Uint8Array>` or `InOut<Uint8Array>` parameter.",
                );
                return Some(err_expr(span));
            }
            if buf.ty != Ty::TypedArray(TaKind::U8) && buf.ty != Ty::Error {
                self.diags.error(
                    "IBX1008",
                    buf.span,
                    format!(
                        "`{cname}` requires a mutable `Uint8Array`, found `{}`",
                        buf.ty.display(&self.types)
                    ),
                    "`writeBytes`/`writeI32Dec`/`writeF64Dec` write UTF-8/ASCII bytes into a mutable `Uint8Array`.",
                    "Pass a mutable `Uint8Array` buffer.",
                );
            }
            let offset = self.check_arg_v02(&c.arguments[1], Some(Ty::I32), ctx);
            if !offset.ty.is_index_int() && offset.ty != Ty::Error {
                self.diags.error(
                    "IBX1092",
                    offset.span,
                    format!(
                        "`{cname}` byte offset must be `i32`/`u32`/`i53`, found `{}`",
                        offset.ty.display(&self.types)
                    ),
                    "Formatting byte offsets must be 32/53-bit integers.",
                    "Pass an `i32` or `u32` byte offset.",
                );
            }
            let value = match fmt_kind {
                BufFormatKind::Bytes | BufFormatKind::JsonStr => {
                    let v = self.check_arg_v02(&c.arguments[2], Some(Ty::StrSlice), ctx);
                    if !v.ty.is_byte_source() && v.ty != Ty::Error {
                        self.diags.error(
                            "IBX1003",
                            v.span,
                            format!(
                                "`{cname}` source must be `StrSlice`, `BytesView`, or `Uint8Array`, found `{}`",
                                v.ty.display(&self.types)
                            ),
                            "`writeBytes` and `writeJsonStr` read UTF-8 bytes directly with zero allocation.",
                            "Pass `bytes(\"...\")`, a `StrSlice`, `BytesView`, or `Uint8Array`.",
                        );
                    }
                    v
                }
                BufFormatKind::I32Dec => {
                    let v = self.check_arg_v02(&c.arguments[2], Some(Ty::I32), ctx);
                    self.expect_type(Ty::I32, v.ty, v.span, cname);
                    v
                }
                BufFormatKind::U32Dec => {
                    let v = self.check_arg_v02(&c.arguments[2], Some(Ty::U32), ctx);
                    self.expect_type(Ty::U32, v.ty, v.span, cname);
                    v
                }
                BufFormatKind::F64Dec => {
                    let v = self.check_arg_v02(&c.arguments[2], Some(Ty::F64), ctx);
                    self.expect_type(Ty::F64, v.ty, v.span, cname);
                    v
                }
            };
            return Some(Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::BufFormatWrite {
                    kind: fmt_kind,
                    buf: Box::new(buf),
                    offset: Box::new(offset),
                    value: Box::new(value),
                    unchecked: false,
                },
            ));
        }

        // 0b. Zero-libc shortest-round-trip decimal `f64` parser (`parseF64(buf, start, end)` — `LLP 0020.011`).
        if cname == "parseF64" {
            if c.arguments.len() != 3 {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`parseF64(buf, start, end)` expects 3 arguments",
                    "`parseF64` scans a byte slice `[start, end)` and returns `ParseF64Result` (`{ ok, value, next }`).",
                    "Call `parseF64(buf, start, end)`.",
                );
                return Some(err_expr(span));
            }
            let buf = self.check_arg_v02(&c.arguments[0], None, ctx);
            if !buf.ty.is_byte_source() && buf.ty != Ty::Error {
                self.diags.error(
                    "IBX1008",
                    buf.span,
                    format!(
                        "`parseF64` requires `BytesView`, `StrSlice`, or `Uint8Array`, found `{}`",
                        buf.ty.display(&self.types)
                    ),
                    "`parseF64` parses ASCII bytes from a byte buffer without copying.",
                    "Pass a `BytesView`, `StrSlice`, or `Uint8Array` buffer.",
                );
            }
            let start = self.check_arg_v02(&c.arguments[1], Some(Ty::I32), ctx);
            if !start.ty.is_index_int() && start.ty != Ty::Error {
                self.diags.error(
                    "IBX1092",
                    start.span,
                    format!(
                        "`parseF64` `start` offset must be `i32`/`u32`/`i53`, found `{}`",
                        start.ty.display(&self.types)
                    ),
                    "Byte slice indices must be 32/53-bit integers.",
                    "Pass an `i32` or `u32` byte offset.",
                );
            }
            let end = self.check_arg_v02(&c.arguments[2], Some(Ty::I32), ctx);
            if !end.ty.is_index_int() && end.ty != Ty::Error {
                self.diags.error(
                    "IBX1092",
                    end.span,
                    format!(
                        "`parseF64` `end` offset must be `i32`/`u32`/`i53`, found `{}`",
                        end.ty.display(&self.types)
                    ),
                    "Byte slice indices must be 32/53-bit integers.",
                    "Pass an `i32` or `u32` byte offset.",
                );
            }
            let sid = self.ensure_parse_f64_result_struct();
            return Some(Expr::unbranded(
                Ty::Struct(sid),
                span,
                ExprKind::ParseF64 {
                    buf: Box::new(buf),
                    start: Box::new(start),
                    end: Box::new(end),
                    unchecked: false,
                },
            ));
        }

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
                return Some(Expr::unbranded(Ty::StrSlice, span, ExprKind::BytesLit(bytes)));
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
            if !start.ty.is_index_int() && start.ty != Ty::Error {
                self.expect_type(Ty::I32, start.ty, start.span, "`strSlice` start");
            }
            if !end.ty.is_index_int() && end.ty != Ty::Error {
                self.expect_type(Ty::I32, end.ty, end.span, "`strSlice` end");
            }
            return Some(Expr {
                ty: Ty::StrSlice,
                span,
                brand: None,
                kind: ExprKind::StrSlice {
                    base: Box::new(base),
                    start: Box::new(start),
                    end: Box::new(end),
                    unchecked: false,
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
            if !start.ty.is_index_int() && start.ty != Ty::Error {
                self.expect_type(Ty::I32, start.ty, start.span, "`subview` start");
            }
            if !end.ty.is_index_int() && end.ty != Ty::Error {
                self.expect_type(Ty::I32, end.ty, end.span, "`subview` end");
            }
            return match base.ty {
                Ty::TypedArray(k) => Some(Expr {
                    ty: Ty::TypedArray(k),
                    span,
                    brand: None,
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
                    brand: None,
                    kind: ExprKind::StrSlice {
                        base: Box::new(base),
                        start: Box::new(start),
                        end: Box::new(end),
                        unchecked: false,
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
            return Some(Expr::unbranded(op.ret_ty(), span, ExprKind::StrOp { op, args }));
        }

        // 4. Little- and big-endian binary reads (`read*LE` / `read*BE`)
        if let Some(kind) = match cname {
            "readU16LE" => Some(BinaryKind::U16),
            "readI16LE" => Some(BinaryKind::I16),
            "readI32LE" => Some(BinaryKind::I32),
            "readU32LE" => Some(BinaryKind::U32),
            "readI64LE" => Some(BinaryKind::I64),
            "readU64LE" => Some(BinaryKind::U64),
            "readF32LE" => Some(BinaryKind::F32),
            "readF64LE" => Some(BinaryKind::F64),
            "readU16BE" => Some(BinaryKind::U16BE),
            "readI16BE" => Some(BinaryKind::I16BE),
            "readI32BE" => Some(BinaryKind::I32BE),
            "readU32BE" => Some(BinaryKind::U32BE),
            "readI64BE" => Some(BinaryKind::I64BE),
            "readU64BE" => Some(BinaryKind::U64BE),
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
            if !offset.ty.is_index_int() && offset.ty != Ty::Error {
                self.diags.error(
                    "IBX1092",
                    offset.span,
                    format!(
                        "`{cname}` byte offset must be `i32`/`u32`/`i53`, found `{}`",
                        offset.ty.display(&self.types)
                    ),
                    "Binary codec offsets must be 32/53-bit integers.",
                    "Pass an `i32` or `u32` byte offset.",
                );
            }
            return Some(Expr {
                ty: kind.val_ty(),
                span,
                brand: None,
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

        // 6. Certified `comptime` frozen ROM tables & compile-time range assertions (`LLP 0020.019 §3.1C`)
        if let Some(ta_kind) = match cname {
            "comptimeU8Table" => Some(TaKind::U8),
            "comptimeI32Table" => Some(TaKind::I32),
            "comptimeU32Table" => Some(TaKind::U32),
            "comptimeF64Table" => Some(TaKind::F64),
            _ => None,
        } {
            return Some(self.check_comptime_table_call(cname, ta_kind, &c.arguments, span, ctx));
        }
        if cname == "assertTableRange" {
            return Some(self.check_assert_table_range_call(&c.arguments, span, ctx));
        }

        None
    }

    fn check_comptime_table_call(
        &mut self,
        cname: &str,
        kind: TaKind,
        arguments: &[Argument<'_>],
        span: u32,
        ctx: &mut FnCtx,
    ) -> Expr {
        if arguments.len() != 2 {
            self.diags.error(
                "IBX1010",
                span,
                format!("`{cname}(len, fill)` expects exactly 2 arguments"),
                "Specify a compile-time constant element length `len` and pure builder function `(out) => void`.",
                format!("Write `const T = {cname}(256, fillFn);`."),
            );
            return err_expr(span);
        }
        let Some(len_ast) = arguments[0].as_expression() else {
            self.diags.error(
                "IBX1150",
                span,
                format!("`{cname}` length cannot be a spread argument"),
                "Pass a positive compile-time integer constant length.",
                format!("Write `{cname}(256, fillFn)`."),
            );
            return err_expr(span);
        };
        let Some(len_cs) = self.eval_const_scalar_ast(len_ast, true) else {
            self.diags.error(
                "IBX1150",
                len_ast.span().start,
                format!("`{cname}` length must be a compile-time integer constant"),
                "Frozen ROM table lengths must be statically known at compile time (`LLP 0020.019 §3.1C`).",
                "Use an integer literal or `const` integer expression (e.g. `4 * 256`).",
            );
            return err_expr(span);
        };
        let len_i128 = len_cs.as_i128();
        let elem_bytes = crate::comptime_eval::ta_elem_bytes(kind) as i128;
        if len_i128 < 1
            || len_i128.saturating_mul(elem_bytes)
                > crate::comptime_eval::MAX_COMPTIME_TABLE_BYTES as i128
        {
            self.diags.error(
                "IBX1150",
                len_ast.span().start,
                format!(
                    "`{cname}` length `{len_i128}` is out of valid ROM range (1..={} elements, max 256 KiB)",
                    crate::comptime_eval::MAX_COMPTIME_TABLE_BYTES as i128 / elem_bytes
                ),
                "Single `comptime` ROM tables must be non-empty and at most 256 KiB (`LLP 0020.019 §3.1C`).",
                "Keep table byte size within 256 KiB.",
            );
            return err_expr(span);
        }
        let Some(fill_ast) = arguments[1].as_expression() else {
            self.diags.error(
                "IBX1150",
                span,
                format!("`{cname}` builder argument cannot be a spread"),
                "Pass a top-level function or inline arrow `(out) => void`.",
                format!("Write `{cname}({len_i128}, fillFn)`."),
            );
            return err_expr(span);
        };
        let expected_sig = self.types.intern_fn_sig_qual(
            vec![QualTy::plain(Ty::TypedArray(kind))],
            QualTy::plain(Ty::Void),
        );
        let prev_in_call = self.in_fn_call_arg;
        self.in_fn_call_arg = true;
        let fill_expr = self.check_expr(fill_ast, Some(Ty::Fn(expected_sig)), ctx);
        self.in_fn_call_arg = prev_in_call;
        let fill_fn = match fill_expr.kind {
            ExprKind::FnRef(fid) => {
                // Validate named function signature matches `(TypedArray(kind)) => void` and is writable.
                if let Some(sig) = self.fn_sigs.get(fid.0 as usize)
                    && (sig.params.len() != 1
                        || sig.params[0].2 != Ty::TypedArray(kind)
                        || sig.ret_ty != Ty::Void
                        || sig.params[0].3 == ParamMode::In)
                {
                    self.diags.error(
                        "IBX1150",
                        fill_ast.span().start,
                        format!(
                            "`{cname}` builder `{}` must have signature `(out: Out<{}>) => void`",
                            sig.name,
                            kind.js_name()
                        ),
                        "Comptime table builders receive a single writable output buffer and return `void`.",
                        format!("Declare `function {}(out: Out<{}>): void`.", sig.name, kind.js_name()),
                    );
                    return err_expr(span);
                }
                fid
            }
            ExprKind::Closure { .. } => {
                self.diags.error(
                    "IBX1150",
                    fill_ast.span().start,
                    format!("`{cname}` builder arrow cannot capture runtime local variables"),
                    "Comptime builders run at compile time and may only reference module `const` values and pure helpers.",
                    "Move captured constants to top-level `const` bindings.",
                );
                return err_expr(span);
            }
            _ => {
                self.diags.error(
                    "IBX1150",
                    fill_ast.span().start,
                    format!("`{cname}` second argument must be a builder function or inline arrow"),
                    "Pass a named top-level function or `(out) => ...` inline arrow.",
                    format!("Write `const T = {cname}({len_i128}, (out) => {{ ... }});`."),
                );
                return err_expr(span);
            }
        };
        Expr::unbranded(
            Ty::TypedArray(kind),
            span,
            ExprKind::ComptimeTable {
                kind,
                len: len_i128 as u32,
                fill_fn,
                assert_range: None,
            },
        )
    }

    fn check_assert_table_range_call(
        &mut self,
        arguments: &[Argument<'_>],
        span: u32,
        ctx: &mut FnCtx,
    ) -> Expr {
        if arguments.len() != 3 {
            self.diags.error(
                "IBX1010",
                span,
                "`assertTableRange(table, lo, hi)` expects exactly 3 arguments",
                "Pass a constant/comptime integer table plus compile-time integer bounds `[lo, hi]`.",
                "Write `const T = assertTableRange(comptimeI32Table(256, fill), -1, 3);`.",
            );
            return err_expr(span);
        }
        let Some(tbl_ast) = arguments[0].as_expression() else {
            return err_expr(span);
        };
        let Some(lo_ast) = arguments[1].as_expression() else {
            return err_expr(span);
        };
        let Some(hi_ast) = arguments[2].as_expression() else {
            return err_expr(span);
        };
        let Some(lo_cs) = self.eval_const_scalar_ast(lo_ast, true) else {
            self.diags.error(
                "IBX1151",
                lo_ast.span().start,
                "`assertTableRange` lower bound `lo` must be a compile-time integer constant",
                "Range bounds are verified concretely at compile time.",
                "Pass an integer literal or `const` integer expression.",
            );
            return err_expr(span);
        };
        let Some(hi_cs) = self.eval_const_scalar_ast(hi_ast, true) else {
            self.diags.error(
                "IBX1151",
                hi_ast.span().start,
                "`assertTableRange` upper bound `hi` must be a compile-time integer constant",
                "Range bounds are verified concretely at compile time.",
                "Pass an integer literal or `const` integer expression.",
            );
            return err_expr(span);
        };
        let (lo, hi) = (lo_cs.as_i128(), hi_cs.as_i128());
        if lo > hi {
            self.diags.error(
                "IBX1151",
                span,
                format!("`assertTableRange` lower bound `{lo}` exceeds upper bound `{hi}`"),
                "The asserted range `[lo, hi]` must be non-empty.",
                "Ensure `lo <= hi`.",
            );
            return err_expr(span);
        }
        let mut tbl = self.check_expr(tbl_ast, None, ctx);
        match &mut tbl.kind {
            ExprKind::ConstTable(data) => {
                crate::comptime_eval::check_const_table_range(data, lo, hi, span, &mut self.diags);
                tbl
            }
            ExprKind::ComptimeTable { assert_range, .. } => {
                *assert_range = Some((lo, hi));
                tbl
            }
            _ => {
                self.diags.error(
                    "IBX1151",
                    tbl_ast.span().start,
                    "`assertTableRange` first argument must be an `i32Table`/`u32Table`/`u8Table` or `comptime*Table` expression",
                    "Compile-time range assertions check constant ROM tables directly at declaration.",
                    "Wrap a constant or `comptime` integer table call with `assertTableRange(..., lo, hi)`.",
                );
                err_expr(span)
            }
        }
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
        Expr::unbranded(Ty::TypedArray(kind), span, ExprKind::ConstTable(data))
    }
}

/// Outer lexical binding eligible for downward read-only capture by an inline arrow (`LLP 0020.009 M1.3`).
#[derive(Clone, Debug)]
pub(crate) struct OuterCaptureInfo {
    pub outer_lid: LocalId,
    pub name: String,
    pub ty: Ty,
    pub brand: Option<SymId>,
    pub range: Option<(i128, i128)>,
}

/// Active capture environment while type-checking a downward inline arrow callback.
#[derive(Clone, Debug, Default)]
pub(crate) struct CaptureEnv {
    pub outer_locals: rustc_hash::FxHashMap<SymId, OuterCaptureInfo>,
    /// Ordered `(outer_lid, inner_capture_lid)` pairs captured by this arrow.
    pub captured: Vec<(LocalId, LocalId)>,
    pub captured_by_sym: rustc_hash::FxHashMap<SymId, LocalId>,
}

/// True if `ty` is a POD struct/union that transitively contains a `BytesView`, `StrSlice`, or buffer
/// (`LLP 0020.009 M1.3`: disallowed as a POD capture because `expr_buf_roots` tracks direct buffers only).
pub(crate) fn ty_contains_view(ty: Ty, types: &TypeArena) -> bool {
    match ty {
        Ty::BytesView | Ty::StrSlice | Ty::TypedArray(_) | Ty::ValueArray(_) | Ty::SlabView(_) => {
            true
        }
        Ty::Struct(sid) => types
            .struct_def(sid)
            .fields
            .iter()
            .any(|f| ty_contains_view(f.ty, types)),
        Ty::Union(uid) => types
            .union_def(uid)
            .arms
            .iter()
            .any(|a| ty_contains_view(Ty::Struct(a.struct_id), types)),
        Ty::FixedArray(fid, _) => ty_contains_view(types.fixed_array_def(fid).elem, types),
        _ => false,
    }
}

impl Checker {
    /// Attempt to capture an outer lexical local binding read-only inside an inline arrow (`LLP 0020.009 M1.3`).
    pub(crate) fn try_capture_outer_local(
        &mut self,
        sym: SymId,
        name: &str,
        span: u32,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        let info = {
            let env = self.capture_env.as_ref()?;
            if let Some(&inner_lid) = env.captured_by_sym.get(&sym) {
                let decl = &ctx.locals[inner_lid.0 as usize];
                return Some(Expr::branded(
                    decl.ty,
                    span,
                    ExprKind::Local(inner_lid),
                    decl.brand,
                ));
            }
            env.outer_locals.get(&sym)?.clone()
        };
        // Reject forbidden capture types cleanly with IBX1019.
        match info.ty {
            Ty::ValueArray(_) => {
                self.diags.error(
                    "IBX1019",
                    span,
                    format!("Callback cannot capture `ValueArray<T>` binding `{name}`"),
                    "`ValueArray<T>` has growable heap ownership and cannot be captured implicitly (`LLP 0020.009 M1.3`).",
                    format!("Pass `{name}` as an explicit parameter to the higher-order helper."),
                );
                return Some(err_expr(span));
            }
            Ty::Fn(_) => {
                self.diags.error(
                    "IBX1019",
                    span,
                    format!("Callback cannot capture function parameter `{name}`"),
                    "Capturing higher-order function values is forbidden in v0.11.",
                    "Call the function directly or pass it as an explicit parameter.",
                );
                return Some(err_expr(span));
            }
            Ty::Struct(_) | Ty::Union(_) if ty_contains_view(info.ty, &self.types) => {
                self.diags.error(
                    "IBX1019",
                    span,
                    format!(
                        "Callback cannot capture POD `{name}` of type `{}` containing `BytesView`/`StrSlice`",
                        info.ty.display(&self.types)
                    ),
                    "Read-only POD captures must be transitively view-free so `certify_alias` sees every backing buffer root (`LLP 0020.009 M1.3`).",
                    "Capture the `BytesView`/`StrSlice` field directly in a local variable, or pass the POD as an explicit parameter.",
                );
                return Some(err_expr(span));
            }
            _ => {}
        }
        let cap_idx = self.capture_env.as_ref().map_or(0, |e| e.captured.len());
        let cap_name = format!("ibx_cap_{cap_idx}_{}", info.name);
        let cap_sym = self.interner.intern(&cap_name);
        let is_ro = info.ty.is_buffer();
        let inner_lid = ctx.add_local_with_mode(
            cap_name,
            cap_sym,
            info.ty,
            true,
            true,
            ParamMode::In,
            is_ro,
        );
        ctx.locals[inner_lid.0 as usize].range = info.range;
        ctx.locals[inner_lid.0 as usize].brand = info.brand;
        ctx.locals[inner_lid.0 as usize].is_capture = true;
        if let Some(b) = info.brand {
            ctx.local_brands.insert(inner_lid, b);
        }
        if let Some(env) = self.capture_env.as_mut() {
            env.captured.push((info.outer_lid, inner_lid));
            env.captured_by_sym.insert(sym, inner_lid);
        }
        Some(Expr::branded(
            info.ty,
            span,
            ExprKind::Local(inner_lid),
            info.brand,
        ))
    }
}

impl Checker {
    /// Lower a downward arrow function (non-capturing or read-only capturing) passed directly to a
    /// `Ty::Fn(sig_id)` parameter into a private top-level `Function` (`LLP 0020.009 M1.3`).
    pub(crate) fn check_non_capturing_arrow(
        &mut self,
        arrow: &ArrowFunctionExpression<'_>,
        expected: Option<Ty>,
        outer_ctx: &FnCtx,
    ) -> Expr {
        let span = arrow.span.start;
        let expected_sig = if self.in_fn_call_arg {
            match expected {
                Some(Ty::Fn(sig_id)) => Some(self.types.fn_sig(sig_id).clone()),
                _ => None,
            }
        } else {
            None
        };
        if expected_sig.is_none() {
            self.diags.error(
                "IBX1005",
                span,
                "Arrow functions may only be passed directly as arguments to compile-time function parameters (`(a: T) => R`)",
                "Ibex TS callbacks are strictly downward-only and monomorphize at compile time with zero runtime closures (`LLP 0020.009 M1.3`).",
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
        let mut ret_q = match &arrow.return_type {
            Some(rt) => self.resolve_qual_type(&rt.type_annotation),
            None => exp.ret,
        };
        let infer_ret = arrow.return_type.is_none() && ret_q.nom.ty == Ty::Error;
        let mut ret_ty = ret_q.nom.ty;
        let mut fn_ctx = FnCtx::new(ret_ty);
        fn_ctx.ret_brand = ret_q.nom.brand;
        let mut explicit_params = Vec::with_capacity(arrow.params.items.len());
        let mut param_qs = Vec::with_capacity(arrow.params.items.len());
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
            let (pq, pmode, is_ro) = match &p.type_annotation {
                Some(ann) => {
                    let q = self.resolve_qual_type(&ann.type_annotation);
                    let m = self.resolve_param_mode(&ann.type_annotation, q.nom.ty);
                    let ro = m == ParamMode::In && q.nom.ty.is_buffer();
                    (q, m, ro)
                }
                None => {
                    let q = exp.params.get(idx).copied().unwrap_or(QualTy::plain(Ty::Error));
                    let ro = matches!(q.nom.ty, Ty::BytesView | Ty::StrSlice | Ty::SlabView(_));
                    let m = if ro { ParamMode::In } else { ParamMode::InOut };
                    (q, m, ro)
                }
            };
            let pname = pid.name.to_string();
            let psym = self.interner.intern(&pname);
            let lid = fn_ctx.add_local_with_mode(
                pname,
                psym,
                pq.nom.ty,
                false,
                true,
                pmode,
                is_ro,
            );
            fn_ctx.locals[lid.0 as usize].range = pq.range;
            fn_ctx.locals[lid.0 as usize].brand = pq.nom.brand;
            if let Some(b) = pq.nom.brand {
                fn_ctx.local_brands.insert(lid, b);
            }
            explicit_params.push(lid);
            param_qs.push(pq);
        }

        // Build downward read-only capture environment from the enclosing function's currently-visible scopes.
        let mut new_cap_env = CaptureEnv::default();
        for scope in &outer_ctx.scopes {
            for (&osym, &olid) in scope {
                let ol = &outer_ctx.locals[olid.0 as usize];
                new_cap_env.outer_locals.insert(
                    osym,
                    OuterCaptureInfo {
                        outer_lid: olid,
                        name: ol.name.clone(),
                        ty: ol.ty,
                        brand: ol.brand,
                        range: ol.range,
                    },
                );
            }
        }
        let prev_outer = std::mem::take(&mut self.outer_capture_syms);
        let prev_cap_env = self.capture_env.replace(new_cap_env);
        let prev_in_call_arg = self.in_fn_call_arg;
        self.in_fn_call_arg = false;

        let mut body = Vec::new();
        match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                for s in &fb.statements {
                    self.check_stmt(s, &mut fn_ctx, &mut body);
                }
                if infer_ret {
                    ret_q = first_return_qual(&body).unwrap_or(QualTy::plain(Ty::Void));
                    ret_ty = ret_q.nom.ty;
                }
            }
            expr_body => {
                let exp_for_body = if infer_ret { None } else { Some(ret_ty) };
                let val = self.check_expr(expr_body.to_expression(), exp_for_body, &mut fn_ctx);
                let vspan = val.span;
                if infer_ret {
                    let b = self.infer_expr_brand(&val, &fn_ctx);
                    ret_q = QualTy::new(val.ty, b, None);
                    ret_ty = val.ty;
                }
                if ret_ty != Ty::Void {
                    self.expect_type(ret_ty, val.ty, vspan, "arrow return value");
                    self.expect_brand(
                        ret_q.nom.brand,
                        self.infer_expr_brand(&val, &fn_ctx),
                        ret_ty,
                        vspan,
                        "arrow return value",
                    );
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

        let finished_env = self.capture_env.take().unwrap_or_default();
        self.capture_env = prev_cap_env;
        self.outer_capture_syms = prev_outer;
        self.in_fn_call_arg = prev_in_call_arg;

        // Prepend lifted capture parameters ahead of explicit arrow parameters.
        let mut params = Vec::with_capacity(finished_env.captured.len() + explicit_params.len());
        let mut capture_exprs = Vec::with_capacity(finished_env.captured.len());
        for (outer_lid, inner_lid) in &finished_env.captured {
            if outer_ctx.arena_owned_bufs.contains(outer_lid) {
                let bname = outer_ctx.locals[outer_lid.0 as usize].name.clone();
                self.diags.error(
                    "IBX1162",
                    arrow.span.start,
                    format!("Callback cannot capture `BumpArena`-owned backing buffer `{bname}`"),
                    "Capturing an arena's backing buffer inside a callback aliases carved arena slices (`LLP 0020.021 §3.3`).",
                    "Capture slices returned by `arenaAlloc(...)` instead of the arena's parent buffer.",
                );
            }
            params.push(*inner_lid);
            let ol = &outer_ctx.locals[outer_lid.0 as usize];
            capture_exprs.push(Expr::branded(
                ol.ty,
                span,
                ExprKind::Local(*outer_lid),
                ol.brand,
            ));
        }
        params.extend(explicit_params);

        // Deterministic content-hashed C++17-safe name independent of module call order (`LLP 0020.009 M1.3`).
        let src_slice = self
            .src
            .get(arrow.span.start as usize..arrow.span.end as usize)
            .unwrap_or("");
        let sig_tag = format!(
            "{}|{}|{}|{}",
            self.cur_fn_name,
            src_slice,
            finished_env.captured.len(),
            ret_ty.display(&self.types)
        );
        let digest = crate::trap::sha256_hex(sig_tag.as_bytes());
        let base_name = crate::check_v011::c_safe_mangle(
            "ibx_cb",
            &[self.cur_fn_name.clone(), digest[..8].to_owned()],
        );
        let dup_idx = {
            let entry = self.cb_name_counts.entry(base_name.clone()).or_insert(0);
            let cur = *entry;
            *entry += 1;
            cur
        };
        let name = if dup_idx == 0 {
            base_name
        } else {
            format!("{base_name}_d{dup_idx}")
        };

        let actual_sig_id = self.types.intern_fn_sig_qual(param_qs, ret_q);
        let fn_id = FnId((self.fn_sigs.len() + self.synthetic_fns.len()) as u32);
        let sym = self.interner.intern(&name);
        self.synthetic_fns.push(crate::ir::Function {
            id: fn_id,
            name,
            sym,
            exported: false,
            params,
            ret_ty,
            ret_range: ret_q.range,
            ret_brand: ret_q.nom.brand,
            body_open_brace_end: span,
            locals: fn_ctx.locals,
            body,
            req: CertReq::default(),
            entry_exclusivity_pairs: Vec::new(),
            guaranteed_disjoint_pairs: Vec::new(),
            written_params: Vec::new(),
            unchecked_depends_on_requires: false,
            unchecked_ok_under_boundary: false,
            is_monomorph_clone: false,
            is_synthetic_cb: true,
            is_comptime_only: false,
            max_out_specs: Vec::new(),
            bundle_params: Vec::new(),
            source_template_sym: None,
            span,
        });
        if capture_exprs.is_empty() {
            Expr::unbranded(Ty::Fn(actual_sig_id), span, ExprKind::FnRef(fn_id))
        } else {
            Expr::unbranded(
                Ty::Fn(actual_sig_id),
                span,
                ExprKind::Closure {
                    fn_id,
                    captures: capture_exprs,
                },
            )
        }
    }

    pub(crate) fn check_arg_v02(&mut self, arg: &Argument<'_>, expected: Option<Ty>, ctx: &mut FnCtx) -> Expr {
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
        Expression::Identifier(id) if id.name == "NaN" => Some(f64::NAN),
        Expression::Identifier(id) if id.name == "Infinity" => Some(f64::INFINITY),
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

fn first_return_qual(stmts: &[Stmt]) -> Option<QualTy> {
    for s in stmts {
        match s {
            Stmt::Return { value: Some(v), .. } => return Some(QualTy::new(v.ty, v.brand, None)),
            Stmt::Return { value: None, .. } => return Some(QualTy::plain(Ty::Void)),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if let Some(q) =
                    first_return_qual(then_body).or_else(|| first_return_qual(else_body))
                {
                    return Some(q);
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    if let Some(q) = first_return_qual(&a.body) {
                        return Some(q);
                    }
                }
                if let Some(q) = first_return_qual(default_body) {
                    return Some(q);
                }
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    if let Some(q) = first_return_qual(b) {
                        return Some(q);
                    }
                }
                if let Some(q) = first_return_qual(default_body) {
                    return Some(q);
                }
            }
            _ => {}
        }
    }
    None
}
