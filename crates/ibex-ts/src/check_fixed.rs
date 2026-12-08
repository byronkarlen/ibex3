//! Frontend type resolution and constructor checking for immutable inline `FixedArray<T, N>`
//! (`LLP 0020.014 §2`).

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx};
use crate::check_expr::err_expr;
use crate::check_v02::ty_contains_view;
use crate::ir::*;
use crate::types::*;

pub(crate) const FIXED_ARRAY_MAX_LEN: u32 = 256;
pub(crate) const FIXED_ARRAY_MAX_BYTES: u32 = 4096;

impl Checker {
    /// Resolve `FixedArray<T, N>` type annotation (`1 <= N <= 256`, `c_size <= 4096`, POD `T`).
    pub(crate) fn resolve_fixed_array_type(&mut self, r: &TSTypeReference<'_>) -> Ty {
        let span = r.span.start;
        let Some(targs) = r.type_arguments.as_ref() else {
            self.diags.error(
                "IBX1010",
                span,
                "`FixedArray<T, N>` requires 2 type arguments: element type `T` and constant length `N`",
                "Inline fixed arrays require statically known element type and compile-time length `1 <= N <= 256`.",
                "Write e.g. `FixedArray<f64, 16>`.",
            );
            return Ty::Error;
        };
        if targs.params.len() != 2 {
            self.diags.error(
                "IBX1010",
                span,
                format!("`FixedArray<T, N>` expects 2 type arguments, got {}", targs.params.len()),
                "Specify both element type `T` and positive integer literal length `N`.",
                "Write e.g. `FixedArray<f64, 16>`.",
            );
            return Ty::Error;
        }
        let elem = self.resolve_type(&targs.params[0]);
        let Some(n) = self.eval_fixed_len_ts_type(&targs.params[1]) else {
            self.diags.error(
                "IBX1080",
                targs.params[1].span().start,
                "`FixedArray<T, N>` length `N` must be a compile-time integer literal in `1..=256`",
                "Inline value arrays have bounded stack size and fixed compile-time length.",
                "Use an integer literal `N` with `1 <= N <= 256`.",
            );
            return Ty::Error;
        };
        if elem == Ty::Error {
            return Ty::Error;
        }
        if !self.validate_fixed_elem_ty(elem, span) {
            return Ty::Error;
        }
        let fid = self.types.intern_fixed_array(elem, n as u16);
        let c_sz = self.types.fixed_array_def(fid).c_size;
        if c_sz > FIXED_ARRAY_MAX_BYTES {
            self.diags.error(
                "IBX1080",
                span,
                format!("`FixedArray<{}, {n}>` size ({c_sz} bytes) exceeds 4,096-byte value cap", elem.display(&self.types)),
                "Single `FixedArray<T, N>` values are capped at 4,096 bytes to protect stack frames (`LLP 0020.014 §2.1`).",
                "Reduce `N` or use a stack-promoted `new TypedArray(N)` / caller-owned buffer.",
            );
            return Ty::Error;
        }
        Ty::FixedArray(fid, n as u16)
    }

    pub(crate) fn eval_fixed_len_ts_type(&self, ty: &TSType<'_>) -> Option<u32> {
        match ty {
            TSType::TSLiteralType(lit) => match &lit.literal {
                TSLiteral::NumericLiteral(n) => {
                    let v = n.value;
                    if v.is_finite() && v.fract() == 0.0 && v >= 1.0 && v <= FIXED_ARRAY_MAX_LEN as f64 {
                        Some(v as u32)
                    } else {
                        None
                    }
                }
                _ => None,
            },
            TSType::TSParenthesizedType(p) => self.eval_fixed_len_ts_type(&p.type_annotation),
            _ => None,
        }
    }

    fn eval_fixed_len_expr(&self, e: &Expression<'_>) -> Option<u32> {
        match e {
            Expression::NumericLiteral(n) => {
                let v = n.value;
                if v.is_finite() && v.fract() == 0.0 && v >= 1.0 && v <= FIXED_ARRAY_MAX_LEN as f64 {
                    Some(v as u32)
                } else {
                    None
                }
            }
            Expression::ParenthesizedExpression(p) => self.eval_fixed_len_expr(&p.expression),
            _ => None,
        }
    }

    pub(crate) fn validate_fixed_elem_ty(&mut self, elem: Ty, span: u32) -> bool {
        let is_skolem = matches!(elem, Ty::Struct(sid) if self.types.struct_def(sid).is_skolem);
        // Allow rigid Skolem `T` inside `FixedArray<T, N>` during Pass 3.5 generic template
        // checking (`LLP 0020.019 §3.2`); concrete monomorphization re-validates POD + 4 KiB cap!
        if is_skolem && self.in_skolem_check {
            return true;
        }
        if is_skolem || !elem.is_pod() || ty_contains_view(elem, &self.types) {
            self.diags.error(
                "IBX1006",
                span,
                format!("`FixedArray` element type `{}` must be a buffer-free POD value type", elem.display(&self.types)),
                "`FixedArray<T, N>` admits scalars, POD structs/unions with no buffer views, and nested `FixedArray`s.",
                "Use a scalar (`i32`, `u32`, `i53`, `i64`, `u64`, `f64`, `boolean`) or buffer-free `Value<T>` struct.",
            );
            return false;
        }
        true
    }

    /// Check `fixedArray<T, N>(len, fill)`, `fixedArrayOf<T>(...)`, `fixedArrayInit<T, N>(len, (i) => expr)`,
    /// and `fixedArrayWith(arr, index, value)` (`LLP 0020.019 §3.2`).
    pub(crate) fn try_check_fixed_array_call(
        &mut self,
        cname: &str,
        c: &CallExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        match cname {
            "fixedArray" => Some(self.check_fixed_array_repeat(c, expected, ctx)),
            "fixedArrayOf" => Some(self.check_fixed_array_of(c, expected, ctx)),
            "fixedArrayInit" => Some(self.check_fixed_array_init(c, expected, ctx)),
            "fixedArrayWith" => Some(self.check_fixed_array_with(c, expected, ctx)),
            _ => None,
        }
    }

    fn check_fixed_array_with(
        &mut self,
        c: &CallExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = c.span.start;
        if c.arguments.len() != 3 {
            self.diags.error(
                "IBX1010",
                span,
                "`fixedArrayWith(arr, index, value)` expects 3 arguments",
                "Returns a copy of `arr` with element `index` replaced by `value` (`LLP 0020.019 §3.2`).",
                "Call `fixedArrayWith(arr, idx, val)`.",
            );
            return err_expr(span);
        }
        let base = self.check_arg(&c.arguments[0], expected, ctx);
        let Ty::FixedArray(fa_id, n) = base.ty else {
            if base.ty != Ty::Error {
                self.diags.error(
                    "IBX1003",
                    base.span,
                    format!(
                        "`fixedArrayWith` first argument must be a `FixedArray<T, N>`, got `{}`",
                        base.ty.display(&self.types)
                    ),
                    "`fixedArrayWith` performs functional slot updates on immutable `FixedArray<T, N>` values.",
                    "Pass a `FixedArray<T, N>` value as the first argument.",
                );
            }
            return err_expr(span);
        };
        let elem_ty = self.types.fixed_array_def(fa_id).elem;
        let index = self.check_arg(&c.arguments[1], Some(Ty::I32), ctx);
        if !index.ty.is_int() && index.ty != Ty::Error {
            self.diags.error(
                "IBX1003",
                index.span,
                format!("`fixedArrayWith` index must be an integer, got `{}`", index.ty.display(&self.types)),
                "Indices into `FixedArray<T, N>` must be integer values in `0..N`.",
                "Pass an `i32` or `u32` index.",
            );
        }
        let value = self.check_arg(&c.arguments[2], Some(elem_ty), ctx);
        self.expect_type(elem_ty, value.ty, value.span, "`fixedArrayWith` replacement value");
        Expr::unbranded(
            Ty::FixedArray(fa_id, n),
            span,
            ExprKind::FixedArrayWith {
                fa_id,
                base: Box::new(base),
                index: Box::new(index),
                value: Box::new(value),
                unchecked: false,
            },
        )
    }

    fn check_fixed_array_repeat(
        &mut self,
        c: &CallExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = c.span.start;
        if c.arguments.len() != 2 {
            self.diags.error(
                "IBX1010",
                span,
                "`fixedArray<T, N>(len, fill)` expects 2 arguments: constant `len` and `fill` value",
                "Explicit runtime length preserves stock-Node type-erasure parity (`LLP 0020.014 §2.2`).",
                "Call `fixedArray<f64, 4>(4, 0.0)`.",
            );
            return err_expr(span);
        }
        let Some(len) = c.arguments[0].as_expression().and_then(|e| self.eval_fixed_len_expr(e)) else {
            self.diags.error(
                "IBX1081",
                c.arguments[0].span().start,
                "`fixedArray(len, fill)` requires a compile-time integer literal `len` in `1..=256`",
                "The runtime length argument must match the compile-time `N` of `FixedArray<T, N>`.",
                "Pass an integer literal `1 <= len <= 256` matching `N`.",
            );
            return err_expr(span);
        };
        let (targ_elem, targ_n) = self.extract_fixed_type_args(c.type_arguments.as_deref(), expected);
        if let Some(en) = targ_n
            && en != len
        {
            self.diags.error(
                "IBX1081",
                c.arguments[0].span().start,
                format!("`fixedArray` runtime length `{len}` does not match type parameter `N = {en}`"),
                "Runtime length must equal `N` so type-erased Node/JS execution allocates the exact same length.",
                format!("Pass `{en}` as the first argument to `fixedArray`."),
            );
            return err_expr(span);
        }
        let fill = self.check_arg(&c.arguments[1], targ_elem, ctx);
        let elem_ty = targ_elem.unwrap_or(fill.ty);
        if elem_ty == Ty::Error {
            return err_expr(span);
        }
        self.expect_type(elem_ty, fill.ty, fill.span, "`fixedArray` fill value");
        if !self.validate_fixed_elem_ty(elem_ty, span) {
            return err_expr(span);
        }
        let fid = self.types.intern_fixed_array(elem_ty, len as u16);
        let c_sz = self.types.fixed_array_def(fid).c_size;
        if c_sz > FIXED_ARRAY_MAX_BYTES {
            self.diags.error(
                "IBX1080",
                span,
                format!("`FixedArray<{}, {len}>` size ({c_sz} bytes) exceeds 4,096-byte value cap", elem_ty.display(&self.types)),
                "Single `FixedArray<T, N>` values are capped at 4,096 bytes (`LLP 0020.014 §2.1`).",
                "Use a smaller length or a stack-promoted `new TypedArray(N)`.",
            );
            return err_expr(span);
        }
        Expr::unbranded(
            Ty::FixedArray(fid, len as u16),
            span,
            ExprKind::FixedArrayRepeat {
                fa_id: fid,
                fill: Box::new(fill),
            },
        )
    }

    fn check_fixed_array_of(
        &mut self,
        c: &CallExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = c.span.start;
        let k = c.arguments.len();
        if k == 0 || k > FIXED_ARRAY_MAX_LEN as usize {
            self.diags.error(
                "IBX1080",
                span,
                format!("`fixedArrayOf(...)` requires between 1 and {FIXED_ARRAY_MAX_LEN} elements, got {k}"),
                "Inline `FixedArray<T, K>` length must satisfy `1 <= K <= 256`.",
                "Pass between 1 and 256 elements to `fixedArrayOf(...)`.",
            );
            return err_expr(span);
        }
        let (targ_elem, targ_n) = self.extract_fixed_type_args(c.type_arguments.as_deref(), expected);
        if let Some(en) = targ_n
            && en as usize != k
        {
            self.diags.error(
                "IBX1081",
                span,
                format!("`fixedArrayOf` received {k} element(s) but expected `FixedArray<..., {en}>`"),
                "Element count must match the target `FixedArray<T, N>` length.",
                format!("Pass exactly {en} elements."),
            );
            return err_expr(span);
        }
        let first = self.check_arg(&c.arguments[0], targ_elem, ctx);
        let elem_ty = targ_elem.unwrap_or(first.ty);
        if elem_ty == Ty::Error {
            return err_expr(span);
        }
        self.expect_type(elem_ty, first.ty, first.span, "`fixedArrayOf` element 0");
        let mut elems = Vec::with_capacity(k);
        elems.push(first);
        for (idx, a) in c.arguments.iter().enumerate().skip(1) {
            let e = self.check_arg(a, Some(elem_ty), ctx);
            self.expect_type(elem_ty, e.ty, e.span, &format!("`fixedArrayOf` element {idx}"));
            elems.push(e);
        }
        if !self.validate_fixed_elem_ty(elem_ty, span) {
            return err_expr(span);
        }
        let fid = self.types.intern_fixed_array(elem_ty, k as u16);
        let c_sz = self.types.fixed_array_def(fid).c_size;
        if c_sz > FIXED_ARRAY_MAX_BYTES {
            self.diags.error(
                "IBX1080",
                span,
                format!("`FixedArray<{}, {k}>` size ({c_sz} bytes) exceeds 4,096-byte value cap", elem_ty.display(&self.types)),
                "Single `FixedArray<T, N>` values are capped at 4,096 bytes (`LLP 0020.014 §2.1`).",
                "Use a smaller length or a stack-promoted `new TypedArray(N)`.",
            );
            return err_expr(span);
        }
        Expr::unbranded(
            Ty::FixedArray(fid, k as u16),
            span,
            ExprKind::FixedArrayLit { fa_id: fid, elems },
        )
    }

    fn check_fixed_array_init(
        &mut self,
        c: &CallExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = c.span.start;
        if c.arguments.len() != 2 {
            self.diags.error(
                "IBX1010",
                span,
                "`fixedArrayInit<T, N>(len, (i) => expr)` expects 2 arguments",
                "Provide constant length `N` and an initializer arrow function `(i: i32) => T`.",
                "Call `fixedArrayInit<f64, 16>(16, (i) => f64(i))`.",
            );
            return err_expr(span);
        }
        let Some(len) = c.arguments[0].as_expression().and_then(|e| self.eval_fixed_len_expr(e)) else {
            self.diags.error(
                "IBX1081",
                c.arguments[0].span().start,
                "`fixedArrayInit(len, init)` requires a compile-time integer literal `len` in `1..=256`",
                "The runtime length argument must match the compile-time `N` of `FixedArray<T, N>`.",
                "Pass an integer literal `1 <= len <= 256` matching `N`.",
            );
            return err_expr(span);
        };
        let (targ_elem, targ_n) = self.extract_fixed_type_args(c.type_arguments.as_deref(), expected);
        if let Some(en) = targ_n
            && en != len
        {
            self.diags.error(
                "IBX1081",
                c.arguments[0].span().start,
                format!("`fixedArrayInit` runtime length `{len}` does not match type parameter `N = {en}`"),
                "Runtime length must equal `N` so type-erased Node/JS execution initializes the exact same length.",
                format!("Pass `{en}` as the first argument to `fixedArrayInit`."),
            );
            return err_expr(span);
        }
        let Some(Expression::ArrowFunctionExpression(arrow)) = c.arguments[1].as_expression() else {
            self.diags.error(
                "IBX1010",
                c.arguments[1].span().start,
                "`fixedArrayInit` second argument must be an inline arrow function `(i) => expr`",
                "`fixedArrayInit` lowers directly to an inline counted loop with zero callback indirection (`LLP 0020.014 §2.2`).",
                "Write `fixedArrayInit<f64, 4>(4, (i) => ...)`.",
            );
            return err_expr(span);
        };
        if arrow.params.items.len() != 1 {
            self.diags.error(
                "IBX1010",
                arrow.span.start,
                "`fixedArrayInit` initializer expects exactly 1 index parameter `(i: i32)`",
                "The initializer is invoked with `i = 0, 1, ..., N - 1`.",
                "Write `(i) => ...`.",
            );
            return err_expr(span);
        }
        let BindingPattern::BindingIdentifier(pid) = &arrow.params.items[0].pattern else {
            self.diags.error(
                "IBX1005",
                arrow.params.items[0].span.start,
                "`fixedArrayInit` parameter must be a plain identifier",
                "Destructuring parameters are not supported.",
                "Write `(i) => ...`.",
            );
            return err_expr(span);
        };
        let pname = pid.name.to_string();
        let psym = self.interner.intern(&pname);
        let body_ast = match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                if fb.statements.len() == 1 {
                    match fb.statements.first() {
                        Some(Statement::ExpressionStatement(es)) => &es.expression,
                        Some(Statement::ReturnStatement(ret)) if ret.argument.is_some() => {
                            ret.argument.as_ref().unwrap()
                        }
                        _ => {
                            self.diags.error(
                                "IBX1005",
                                arrow.span.start,
                                "`fixedArrayInit` arrow body must be a single expression `(i) => expr` or `{ return expr; }`",
                                "Multi-statement initializer bodies are not supported inside `fixedArrayInit`.",
                                "Use a single pure expression or a helper function call `(i) => computeElem(i)`.",
                            );
                            return err_expr(span);
                        }
                    }
                } else {
                    self.diags.error(
                        "IBX1005",
                        arrow.span.start,
                        "`fixedArrayInit` arrow body must be a single expression `(i) => expr` or `{ return expr; }`",
                        "Multi-statement initializer bodies are not supported inside `fixedArrayInit`.",
                        "Use a single pure expression or a helper function call `(i) => computeElem(i)`.",
                    );
                    return err_expr(span);
                }
            }
            expr_body => expr_body.to_expression(),
        };
        ctx.push_scope();
        let iv = ctx.add_local(pname, psym, Ty::I32, true, false);
        let body_expr = self.check_expr(body_ast, targ_elem, ctx);
        ctx.pop_scope();
        let elem_ty = targ_elem.unwrap_or(body_expr.ty);
        if elem_ty == Ty::Error {
            return err_expr(span);
        }
        self.expect_type(elem_ty, body_expr.ty, body_expr.span, "`fixedArrayInit` body");
        if !self.validate_fixed_elem_ty(elem_ty, span) {
            return err_expr(span);
        }
        let fid = self.types.intern_fixed_array(elem_ty, len as u16);
        let c_sz = self.types.fixed_array_def(fid).c_size;
        if c_sz > FIXED_ARRAY_MAX_BYTES {
            self.diags.error(
                "IBX1080",
                span,
                format!("`FixedArray<{}, {len}>` size ({c_sz} bytes) exceeds 4,096-byte value cap", elem_ty.display(&self.types)),
                "Single `FixedArray<T, N>` values are capped at 4,096 bytes (`LLP 0020.014 §2.1`).",
                "Use a smaller length or a stack-promoted `new TypedArray(N)`.",
            );
            return err_expr(span);
        }
        Expr::unbranded(
            Ty::FixedArray(fid, len as u16),
            span,
            ExprKind::FixedArrayInit {
                fa_id: fid,
                iv,
                body: Box::new(body_expr),
            },
        )
    }

    fn extract_fixed_type_args(
        &mut self,
        targs: Option<&TSTypeParameterInstantiation<'_>>,
        expected: Option<Ty>,
    ) -> (Option<Ty>, Option<u32>) {
        let mut elem = None;
        let mut len = None;
        if let Some(ta) = targs {
            if let Some(t0) = ta.params.first() {
                elem = Some(self.resolve_type(t0));
            }
            if let Some(t1) = ta.params.get(1) {
                len = self.eval_fixed_len_ts_type(t1);
            }
        }
        if let Some(Ty::FixedArray(fid, n)) = expected {
            if elem.is_none() {
                elem = Some(self.types.fixed_array_def(fid).elem);
            }
            if len.is_none() {
                len = Some(n as u32);
            }
        }
        (elem, len)
    }
}
