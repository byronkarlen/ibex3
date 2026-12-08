//! Curried tagged-template UTF-8 & RFC 8259 JSON formatters (`fmt(out, pos)` & `jsonFmt(out, pos)`)
//! (`LLP 0020.018 §3.2`).
//!
//! - Validates `jsonFmt` static template quasis against a strict compile-time RFC 8259 JSON
//!   grammar admitting `${expr}` ONLY in complete JSON value positions (rejecting holes inside
//!   quotes such as ``jsonFmt(out, 0)`["${x}"]` `` at compile time).
//! - Evaluates `out`, `pos`, and all `${expr}` arguments strictly left-to-right (ECMA-262 order),
//!   then lowers inline into sequential existing `ExprKind::BufFormatWrite` statements so
//!   Tier-1 DBM + Farkas (with `LinFactStore::intersect` max-RHS join) discharge `no-trap` directly.
//!
//! @ref LLP 0020.018#32-curried-tagged-template-formatters-fmt--jsonfmt

use oxc_ast::ast::*;

use crate::check::{Checker, FnCtx};
use crate::ir::*;
use crate::types::*;

#[derive(Copy, Clone, Eq, PartialEq)]
enum TaggedFmtKind {
    Fmt,
    JsonFmt,
}

impl TaggedFmtKind {
    const fn name(self) -> &'static str {
        match self {
            Self::Fmt => "fmt",
            Self::JsonFmt => "jsonFmt",
        }
    }
}

/// Detect whether `expr` is `fmt(out, pos)\`...\`` or `jsonFmt(out, pos)\`...\``.
fn match_tagged_fmt<'a>(
    expr: &'a Expression<'a>,
) -> Option<(TaggedFmtKind, &'a CallExpression<'a>, &'a TemplateLiteral<'a>, u32)> {
    let Expression::TaggedTemplateExpression(tt) = expr else {
        return None;
    };
    let Expression::CallExpression(call) = &tt.tag else {
        return None;
    };
    let Expression::Identifier(id) = &call.callee else {
        return None;
    };
    let kind = match id.name.as_str() {
        "fmt" => TaggedFmtKind::Fmt,
        "jsonFmt" => TaggedFmtKind::JsonFmt,
        _ => return None,
    };
    Some((kind, call, &tt.quasi, tt.span.start))
}

impl Checker {
    /// Lower a statement-level `fmt(out, pos)\`...\`` or `jsonFmt(out, pos)\`...\`` expression.
    ///
    /// When `reuse_pos_local` is `Some(lid)` and `pos` is literally `Local(lid)`, write steps
    /// update `lid` in place after evaluating all interpolation expressions into temporaries,
    /// preserving in-place `LinFactStore` cursor facts across consecutive statements.
    pub(crate) fn try_lower_tagged_fmt_stmt(
        &mut self,
        expr: &Expression<'_>,
        reuse_pos_local: Option<LocalId>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> Option<Expr> {
        let (kind, call, quasi, span) = match_tagged_fmt(expr)?;
        let fname = kind.name();
        if call.arguments.len() != 2 {
            self.diags.error(
                "IBX1010",
                call.span.start,
                format!("`{fname}(buf, offset)` expects 2 arguments before the template literal"),
                "Curried tagged formatters take a mutable `Uint8Array` and starting byte offset `i32`.",
                format!("Write `{fname}(out, pos)\\`...\\``."),
            );
            return Some(Expr::unbranded(Ty::Error, span, ExprKind::LitI32(0)));
        }

        let buf = self.check_arg_v02(&call.arguments[0], None, ctx);
        if matches!(&buf.kind, ExprKind::Local(l) if ctx.locals[l.0 as usize].is_capture) {
            self.diags.error(
                "IBX1019",
                buf.span,
                format!("`{fname}` cannot mutate captured outer buffer"),
                "Captured outer buffers are lifted as read-only `In<T>` views (`LLP 0020.009 M1.3`).",
                "Pass writable output buffers as explicit parameters.",
            );
            return Some(Expr::unbranded(Ty::Error, span, ExprKind::LitI32(0)));
        }
        if self.is_readonly_buf(&buf, ctx) {
            self.diags.error(
                "IBX1040",
                buf.span,
                format!("`{fname}` cannot write into read-only (`Readonly<T>` / `In<T>` / `ConstTable`) buffer"),
                "FDAVS forbids mutating read-only buffers (LLP 0020.005 G5).",
                "Pass a mutable `Out<Uint8Array>` or `InOut<Uint8Array>` parameter.",
            );
            return Some(Expr::unbranded(Ty::Error, span, ExprKind::LitI32(0)));
        }
        if buf.ty != Ty::TypedArray(TaKind::U8) && buf.ty != Ty::Error {
            self.diags.error(
                "IBX1008",
                buf.span,
                format!(
                    "`{fname}` requires a mutable `Uint8Array`, found `{}`",
                    buf.ty.display(&self.types)
                ),
                "Tagged formatters write UTF-8 bytes into a mutable `Uint8Array`.",
                "Pass a mutable `Uint8Array` buffer.",
            );
        }

        let pos_expr = self.check_arg_v02(&call.arguments[1], Some(Ty::I32), ctx);
        if !pos_expr.ty.is_index_int() && pos_expr.ty != Ty::Error {
            self.diags.error(
                "IBX1092",
                pos_expr.span,
                format!(
                    "`{fname}` byte offset must be `i32`/`u32`/`i53`, found `{}`",
                    pos_expr.ty.display(&self.types)
                ),
                "Formatting byte offsets must be 32/53-bit integers.",
                "Pass an `i32` or `u32` byte offset.",
            );
        }

        // Extract cooked UTF-8 quasi strings.
        let mut cooked_quasis: Vec<String> = Vec::with_capacity(quasi.quasis.len());
        for q in &quasi.quasis {
            let Some(cooked) = q.value.cooked.as_ref().and_then(|c| c.as_str()) else {
                self.diags.error(
                    "IBX1143",
                    q.span.start,
                    format!("Invalid escape sequence or lone surrogate in `{fname}` template literal"),
                    "Tagged formatters require valid cooked UTF-8 string escapes.",
                    "Fix the escape sequence in the template literal.",
                );
                return Some(Expr::unbranded(Ty::Error, span, ExprKind::LitI32(0)));
            };
            cooked_quasis.push(cooked.to_owned());
        }

        // Strict compile-time RFC 8259 JSON skeleton validation for `jsonFmt` (Astra #1).
        if kind == TaggedFmtKind::JsonFmt {
            let q_refs: Vec<&str> = cooked_quasis.iter().map(String::as_str).collect();
            if let Err(msg) = validate_json_template_skeleton(&q_refs) {
                self.diags.error(
                    "IBX1143",
                    quasi.span.start,
                    format!("Invalid `jsonFmt` JSON template skeleton: {msg}"),
                    "`jsonFmt` validates RFC 8259 syntax at compile time and admits `${...}` only in complete JSON value positions so string injection is impossible by construction.",
                    "Write valid RFC 8259 JSON with unquoted value holes, e.g. `jsonFmt(out, pos)\\`{\"k\":${v}}\\``.",
                );
                return Some(Expr::unbranded(Ty::Error, span, ExprKind::LitI32(0)));
            }
        }

        // Evaluate all interpolation expressions left-to-right before mutating cursor or buffer.
        let mut val_exprs: Vec<Expr> = Vec::with_capacity(quasi.expressions.len());
        let mut had_type_err = buf.ty == Ty::Error || pos_expr.ty == Ty::Error;
        for arg_ast in &quasi.expressions {
            let v = self.check_expr(arg_ast, None, ctx);
            if !is_admitted_fmt_arg(v.ty) {
                if v.ty != Ty::Error {
                    self.diags.error(
                        "IBX1003",
                        v.span,
                        format!(
                            "Unsupported `{fname}` interpolation type `{}`",
                            v.ty.display(&self.types)
                        ),
                        "`fmt`/`jsonFmt` accept `i32`, `u32`, `i53`, `f64`, `boolean`, `StrSlice`, `BytesView`, and `Uint8Array`.",
                        "Format composite values field-by-field or slice byte pools via `strSlice(...)`.",
                    );
                }
                had_type_err = true;
            }
            val_exprs.push(v);
        }
        if had_type_err {
            return Some(Expr::unbranded(Ty::Error, span, ExprKind::LitI32(0)));
        }

        // Bind `buf` (preserving `Local` directly so `vmap.len_var` / `certify_alias` see the root).
        let buf_ref = match &buf.kind {
            ExprKind::Local(_) | ExprKind::Global(_) => buf,
            _ => {
                let lid = self.fresh_fmt_local("__fmt_buf", buf.ty, true, false, ctx);
                out.push(Stmt::Let {
                    local: lid,
                    init: buf,
                    span,
                });
                Expr::unbranded(Ty::TypedArray(TaKind::U8), span, ExprKind::Local(lid))
            }
        };

        // Determine cursor local: reuse `reuse_pos_local` in-place when `pos_expr == Local(lid)`.
        let can_reuse_pos = matches!(
            (reuse_pos_local, &pos_expr.kind),
            (Some(target), ExprKind::Local(src)) if target == *src && pos_expr.ty == Ty::I32
        );

        // Snapshot non-trivial interpolations into fresh temporaries BEFORE any writes (ECMA-262 order).
        // Also snapshot any interpolation if `can_reuse_pos` and it might read the cursor local.
        let mut bound_vals: Vec<Expr> = Vec::with_capacity(val_exprs.len());
        for (idx, v) in val_exprs.into_iter().enumerate() {
            let v_ty = v.ty;
            let v_span = v.span;
            let keep_direct = if v_ty.is_byte_source() {
                // Keep immutable/local byte source `Local`/`Global`/`BytesLit` directly when no
                // later interpolation could mutate it, preserving `LinFactStore` `src.length` facts.
                matches!(v.kind, ExprKind::Local(_) | ExprKind::Global(_) | ExprKind::BytesLit(_))
            } else {
                matches!(
                    v.kind,
                    ExprKind::LitI32(_)
                        | ExprKind::LitU32(_)
                        | ExprKind::LitI53(_)
                        | ExprKind::LitF64(_)
                        | ExprKind::LitBool(_)
                )
            };
            if keep_direct {
                bound_vals.push(v);
            } else {
                let tname = format!("__fmt_v{idx}");
                let lid = self.fresh_fmt_local(&tname, v_ty, true, v_ty.is_byte_source(), ctx);
                out.push(Stmt::Let {
                    local: lid,
                    init: v,
                    span: v_span,
                });
                bound_vals.push(Expr::unbranded(v_ty, v_span, ExprKind::Local(lid)));
            }
        }

        let cursor_lid = if can_reuse_pos {
            reuse_pos_local.unwrap()
        } else {
            let init_pos = if pos_expr.ty == Ty::I32 {
                pos_expr
            } else {
                Expr::unbranded(
                    Ty::I32,
                    pos_expr.span,
                    ExprKind::Cast {
                        to: Ty::I32,
                        arg: Box::new(pos_expr),
                        mode: CastMode::Wrap,
                    },
                )
            };
            let lid = self.fresh_fmt_local("__fmt_p", Ty::I32, false, false, ctx);
            out.push(Stmt::Let {
                local: lid,
                init: init_pos,
                span,
            });
            lid
        };

        // Emit sequential `BufFormatWrite` steps updating `cursor_lid`.
        for (i, qtext) in cooked_quasis.iter().enumerate() {
            if !qtext.is_empty() {
                let lit_e = Expr::unbranded(Ty::StrSlice, span, ExprKind::BytesLit(qtext.as_bytes().to_vec()));
                emit_cursor_write(out, cursor_lid, &buf_ref, BufFormatKind::Bytes, lit_e, span);
            }
            if let Some(val) = bound_vals.get(i).cloned() {
                let vspan = val.span;
                match val.ty {
                    Ty::I32 => {
                        emit_cursor_write(out, cursor_lid, &buf_ref, BufFormatKind::I32Dec, val, vspan);
                    }
                    Ty::U32 => {
                        emit_cursor_write(out, cursor_lid, &buf_ref, BufFormatKind::U32Dec, val, vspan);
                    }
                    Ty::I53 => {
                        let as_f64 = Expr::unbranded(
                            Ty::F64,
                            vspan,
                            ExprKind::Cast {
                                to: Ty::F64,
                                arg: Box::new(val),
                                mode: CastMode::Wrap,
                            },
                        );
                        emit_cursor_write(out, cursor_lid, &buf_ref, BufFormatKind::F64Dec, as_f64, vspan);
                    }
                    Ty::F64 => {
                        if kind == TaggedFmtKind::Fmt {
                            emit_cursor_write(out, cursor_lid, &buf_ref, BufFormatKind::F64Dec, val, vspan);
                        } else {
                            // `if (v === v && v !== Infinity && v !== -Infinity) writeF64Dec else writeBytes("null")`
                            let is_finite = mk_and(
                                mk_and(
                                    mk_cmp(BinOp::Eq, val.clone(), val.clone(), vspan),
                                    mk_cmp(BinOp::Neq, val.clone(), Expr::unbranded(Ty::F64, vspan, ExprKind::LitF64(f64::INFINITY)), vspan),
                                    vspan,
                                ),
                                mk_cmp(BinOp::Neq, val.clone(), Expr::unbranded(Ty::F64, vspan, ExprKind::LitF64(f64::NEG_INFINITY)), vspan),
                                vspan,
                            );
                            let mut then_body = Vec::new();
                            emit_cursor_write(&mut then_body, cursor_lid, &buf_ref, BufFormatKind::F64Dec, val, vspan);
                            let mut else_body = Vec::new();
                            emit_cursor_write(
                                &mut else_body,
                                cursor_lid,
                                &buf_ref,
                                BufFormatKind::Bytes,
                                Expr::unbranded(Ty::StrSlice, vspan, ExprKind::BytesLit(b"null".to_vec())),
                                vspan,
                            );
                            out.push(Stmt::If {
                                cond: is_finite,
                                then_body,
                                else_body,
                                then_braced: true,
                                else_braced: true,
                                span: vspan,
                            });
                        }
                    }
                    Ty::Bool => match val.kind {
                        ExprKind::LitBool(b) => {
                            let s = if b { b"true".as_slice() } else { b"false".as_slice() };
                            emit_cursor_write(
                                out,
                                cursor_lid,
                                &buf_ref,
                                BufFormatKind::Bytes,
                                Expr::unbranded(Ty::StrSlice, vspan, ExprKind::BytesLit(s.to_vec())),
                                vspan,
                            );
                        }
                        _ => {
                            let mut then_body = Vec::new();
                            emit_cursor_write(
                                &mut then_body,
                                cursor_lid,
                                &buf_ref,
                                BufFormatKind::Bytes,
                                Expr::unbranded(Ty::StrSlice, vspan, ExprKind::BytesLit(b"true".to_vec())),
                                vspan,
                            );
                            let mut else_body = Vec::new();
                            emit_cursor_write(
                                &mut else_body,
                                cursor_lid,
                                &buf_ref,
                                BufFormatKind::Bytes,
                                Expr::unbranded(Ty::StrSlice, vspan, ExprKind::BytesLit(b"false".to_vec())),
                                vspan,
                            );
                            out.push(Stmt::If {
                                cond: val,
                                then_body,
                                else_body,
                                then_braced: true,
                                else_braced: true,
                                span: vspan,
                            });
                        }
                    },
                    t if t.is_byte_source() => {
                        let fk = if kind == TaggedFmtKind::JsonFmt {
                            BufFormatKind::JsonStr
                        } else {
                            BufFormatKind::Bytes
                        };
                        emit_cursor_write(out, cursor_lid, &buf_ref, fk, val, vspan);
                    }
                    _ => {}
                }
            }
        }

        Some(Expr::unbranded(Ty::I32, span, ExprKind::Local(cursor_lid)))
    }

    fn fresh_fmt_local(
        &mut self,
        prefix: &str,
        ty: Ty,
        is_const: bool,
        is_readonly: bool,
        ctx: &mut FnCtx,
    ) -> LocalId {
        let idx = ctx.locals.len();
        let name = format!("{prefix}_{idx}");
        let sym = self.interner.intern(&name);
        ctx.add_local_with_mode(name, sym, ty, is_const, false, ParamMode::In, is_readonly)
    }
}

fn is_admitted_fmt_arg(ty: Ty) -> bool {
    matches!(ty, Ty::I32 | Ty::U32 | Ty::I53 | Ty::F64 | Ty::Bool) || ty.is_byte_source()
}

fn emit_cursor_write(
    out: &mut Vec<Stmt>,
    cursor_lid: LocalId,
    buf_ref: &Expr,
    kind: BufFormatKind,
    value: Expr,
    span: u32,
) {
    out.push(Stmt::Assign {
        local: cursor_lid,
        value: Expr::unbranded(
            Ty::I32,
            span,
            ExprKind::BufFormatWrite {
                kind,
                buf: Box::new(buf_ref.clone()),
                offset: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::Local(cursor_lid))),
                value: Box::new(value),
                unchecked: false,
            },
        ),
        span,
    });
}

fn mk_cmp(op: BinOp, left: Expr, right: Expr, span: u32) -> Expr {
    Expr::unbranded(
        Ty::Bool,
        span,
        ExprKind::Bin {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
    )
}

fn mk_and(left: Expr, right: Expr, span: u32) -> Expr {
    Expr::unbranded(
        Ty::Bool,
        span,
        ExprKind::Bin {
            op: BinOp::And,
            left: Box::new(left),
            right: Box::new(right),
        },
    )
}

/// Strict compile-time RFC 8259 JSON skeleton validator (`LLP 0020.018 §3.2`).
///
/// Admits a hole (`${...}`) ONLY where a complete JSON value is grammatically required
/// (top-level value, array element, or object member value). Rejects holes inside quoted
/// strings, unquoted object keys, trailing commas, and malformed numbers/escapes.
pub(crate) fn validate_json_template_skeleton(quasis: &[&str]) -> Result<(), String> {
    struct JsonSkelParser<'a> {
        quasis: &'a [&'a str],
        qi: usize,
        pos: usize,
    }

    impl<'a> JsonSkelParser<'a> {
        fn cur(&self) -> &'a [u8] {
            self.quasis[self.qi].as_bytes()
        }

        fn skip_ws(&mut self) {
            let b = self.cur();
            while self.pos < b.len() && matches!(b[self.pos], b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            }
        }

        fn at_hole(&self) -> bool {
            self.pos == self.cur().len() && self.qi + 1 < self.quasis.len()
        }

        fn peek(&self) -> Option<u8> {
            self.cur().get(self.pos).copied()
        }

        fn consume_hole(&mut self) {
            self.qi += 1;
            self.pos = 0;
        }

        fn parse_value(&mut self) -> Result<(), String> {
            self.skip_ws();
            if self.at_hole() {
                self.consume_hole();
                return Ok(());
            }
            let Some(b) = self.peek() else {
                return Err("unexpected end of JSON template; expected a JSON value".to_owned());
            };
            match b {
                b'{' => self.parse_object(),
                b'[' => self.parse_array(),
                b'"' => self.parse_string(),
                b't' => self.expect_kw(b"true"),
                b'f' => self.expect_kw(b"false"),
                b'n' => self.expect_kw(b"null"),
                b'-' | b'0'..=b'9' => self.parse_number(),
                _ => Err(format!("unexpected character `{}` where a JSON value was expected", b as char)),
            }
        }

        fn parse_object(&mut self) -> Result<(), String> {
            self.pos += 1; // '{'
            self.skip_ws();
            if self.peek() == Some(b'}') {
                self.pos += 1;
                return Ok(());
            }
            loop {
                self.skip_ws();
                if self.at_hole() {
                    return Err(
                        "JSON object key cannot be a `${...}` interpolation; use a static quoted key or `writeJsonStr`"
                            .to_owned(),
                    );
                }
                if self.peek() != Some(b'"') {
                    return Err("expected a quoted JSON object key".to_owned());
                }
                self.parse_string()?;
                self.skip_ws();
                if self.peek() != Some(b':') {
                    return Err("expected `:` after JSON object key".to_owned());
                }
                self.pos += 1;
                self.parse_value()?;
                self.skip_ws();
                match self.peek() {
                    Some(b',') => {
                        self.pos += 1;
                    }
                    Some(b'}') => {
                        self.pos += 1;
                        return Ok(());
                    }
                    _ => return Err("expected `,` or `}` in JSON object".to_owned()),
                }
            }
        }

        fn parse_array(&mut self) -> Result<(), String> {
            self.pos += 1; // '['
            self.skip_ws();
            if self.peek() == Some(b']') {
                self.pos += 1;
                return Ok(());
            }
            loop {
                self.parse_value()?;
                self.skip_ws();
                match self.peek() {
                    Some(b',') => {
                        self.pos += 1;
                    }
                    Some(b']') => {
                        self.pos += 1;
                        return Ok(());
                    }
                    _ => return Err("expected `,` or `]` in JSON array".to_owned()),
                }
            }
        }

        fn parse_string(&mut self) -> Result<(), String> {
            self.pos += 1; // opening '"'
            let b = self.cur();
            while self.pos < b.len() {
                let c = b[self.pos];
                if c == b'"' {
                    self.pos += 1;
                    return Ok(());
                }
                if c < 0x20 {
                    return Err("unescaped control character inside JSON string literal".to_owned());
                }
                if c == b'\\' {
                    self.pos += 1;
                    if self.pos >= b.len() {
                        break;
                    }
                    let esc = b[self.pos];
                    match esc {
                        b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {
                            self.pos += 1;
                        }
                        b'u' => {
                            self.pos += 1;
                            if self.pos + 4 > b.len()
                                || !b[self.pos..self.pos + 4].iter().all(u8::is_ascii_hexdigit)
                            {
                                return Err("invalid `\\uXXXX` escape inside JSON string literal".to_owned());
                            }
                            self.pos += 4;
                        }
                        _ => return Err("invalid escape sequence inside JSON string literal".to_owned()),
                    }
                } else {
                    self.pos += 1;
                }
            }
            if self.at_hole() {
                Err(
                    "JSON interpolation `${...}` is not allowed inside a quoted string literal; remove surrounding quotes so `jsonFmt` quotes and escapes it automatically"
                        .to_owned(),
                )
            } else {
                Err("unterminated JSON string literal".to_owned())
            }
        }

        fn expect_kw(&mut self, kw: &[u8]) -> Result<(), String> {
            let b = self.cur();
            if self.pos + kw.len() <= b.len() && &b[self.pos..self.pos + kw.len()] == kw {
                self.pos += kw.len();
                Ok(())
            } else {
                Err(format!("expected JSON keyword `{}`", String::from_utf8_lossy(kw)))
            }
        }

        fn parse_number(&mut self) -> Result<(), String> {
            let b = self.cur();
            if self.pos < b.len() && b[self.pos] == b'-' {
                self.pos += 1;
            }
            if self.pos >= b.len() {
                return Err("incomplete JSON number".to_owned());
            }
            if b[self.pos] == b'0' {
                self.pos += 1;
            } else if (b'1'..=b'9').contains(&b[self.pos]) {
                self.pos += 1;
                while self.pos < b.len() && b[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
            } else {
                return Err("invalid JSON number".to_owned());
            }
            if self.pos < b.len() && b[self.pos] == b'.' {
                self.pos += 1;
                let start = self.pos;
                while self.pos < b.len() && b[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                if self.pos == start {
                    return Err("invalid JSON number fraction".to_owned());
                }
            }
            if self.pos < b.len() && matches!(b[self.pos], b'e' | b'E') {
                self.pos += 1;
                if self.pos < b.len() && matches!(b[self.pos], b'+' | b'-') {
                    self.pos += 1;
                }
                let start = self.pos;
                while self.pos < b.len() && b[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                if self.pos == start {
                    return Err("invalid JSON number exponent".to_owned());
                }
            }
            Ok(())
        }
    }

    if quasis.is_empty() {
        return Err("empty template".to_owned());
    }
    let mut p = JsonSkelParser {
        quasis,
        qi: 0,
        pos: 0,
    };
    p.parse_value()?;
    p.skip_ws();
    if p.qi != quasis.len() - 1 || p.pos != quasis[p.qi].len() {
        return Err("unexpected trailing tokens after JSON root value".to_owned());
    }
    Ok(())
}
