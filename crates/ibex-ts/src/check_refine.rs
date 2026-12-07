//! Refinement types (`Ranged<Lo, Hi>`, `Ranged<T, Lo, Hi>`) and zero-cost nominal
//! branded types (`Brand<T, Tag>`, `brand<B>(x)`, `unbrand(x)`) for Ibex TS v0.8.0.

use rustc_hash::FxHashMap as HashMap;

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx};
use crate::check_expr::err_expr;
use crate::emit_rs::to_snake_case;
use crate::ir::*;
use crate::trap::{fn_has_buffer_params, to_pascal_case};
use crate::types::*;
use crate::verify_dbm::{I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, U32_MAX_128};

pub(crate) fn extract_i128_literal_type(ty: &TSType<'_>) -> Option<i128> {
    match ty {
        TSType::TSParenthesizedType(p) => extract_i128_literal_type(&p.type_annotation),
        TSType::TSLiteralType(lit) => match &lit.literal {
            TSLiteral::NumericLiteral(n)
                if n.value.fract() == 0.0
                    && (-9_007_199_254_740_991.0..=9_007_199_254_740_991.0).contains(&n.value) =>
            {
                Some(n.value as i128)
            }
            TSLiteral::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
                if let Expression::NumericLiteral(n) = &u.argument {
                    let v = -n.value;
                    if v.fract() == 0.0
                        && (-9_007_199_254_740_991.0..=9_007_199_254_740_991.0).contains(&v)
                    {
                        return Some(v as i128);
                    }
                }
                None
            }
            _ => None,
        },
        _ => None,
    }
}

fn extract_str_lit(ty: &TSType<'_>) -> Option<String> {
    let TSType::TSLiteralType(lit) = ty else {
        return None;
    };
    match &lit.literal {
        TSLiteral::StringLiteral(s) => Some(s.value.as_str()?.to_owned()),
        _ => None,
    }
}

fn int_type_bounds(ty: Ty) -> Option<(i128, i128)> {
    match ty {
        Ty::I32 => Some((I32_MIN_128, I32_MAX_128)),
        Ty::U32 => Some((0, U32_MAX_128)),
        Ty::I53 => Some((I53_MIN_128, I53_MAX_128)),
        _ => None,
    }
}

fn is_valid_brand_tag(tag: &str) -> bool {
    let mut chars = tag.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    first.is_ascii_alphabetic() && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_nested_brand_ast(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSParenthesizedType(p) => is_nested_brand_ast(&p.type_annotation),
        TSType::TSTypeReference(r) => {
            if let TSTypeName::IdentifierReference(id) = &r.type_name {
                id.name == "Brand"
            } else {
                false
            }
        }
        _ => false,
    }
}

fn is_numeric_scalar_ty(ty: Ty) -> bool {
    matches!(ty, Ty::I32 | Ty::U32 | Ty::I53 | Ty::F64)
}

impl Checker {
    /// Resolve `Ranged<Lo, Hi>` (defaults to `i32`) or `Ranged<T, Lo, Hi>` into its base `Ty`.
    pub(crate) fn resolve_ranged_type(&mut self, r: &TSTypeReference<'_>) -> Ty {
        let span = r.span.start;
        let Some(args) = r.type_arguments.as_ref() else {
            self.diags.error(
                "IBX1006",
                span,
                "`Ranged<...>` requires `<Lo, Hi>` or `<T, Lo, Hi>` type arguments",
                "Refinement ranges specify inclusive compile-time integer bounds.",
                "Write `Ranged<0, 100>` or `Ranged<u32, 0, 1023>`.",
            );
            return Ty::Error;
        };
        let (base_ty, lo_ast, hi_ast) = match args.params.len() {
            2 => (Ty::I32, &args.params[0], &args.params[1]),
            3 => (self.resolve_type(&args.params[0]), &args.params[1], &args.params[2]),
            _ => {
                self.diags.error(
                    "IBX1006",
                    span,
                    "`Ranged<...>` expects 2 arguments `<Lo, Hi>` or 3 arguments `<T, Lo, Hi>`",
                    "Refinement ranges take an optional integer base type (`i32`/`u32`/`i53`) and inclusive `[Lo, Hi]` literal bounds.",
                    "Write `Ranged<0, 100>` or `Ranged<i53, -1000, 1000>`.",
                );
                return Ty::Error;
            }
        };
        let Some((tlo, thi)) = int_type_bounds(base_ty) else {
            if base_ty != Ty::Error {
                self.diags.error(
                    "IBX1006",
                    span,
                    format!(
                        "`Ranged` base type must be an integer (`i32`, `u32`, `i53`), found `{}`",
                        base_ty.display(&self.types)
                    ),
                    "Tier 1 DBM tracks exact integer intervals.",
                    "Use `i32`, `u32`, or `i53` as the base type of `Ranged`.",
                );
            }
            return Ty::Error;
        };
        let (Some(lo), Some(hi)) = (
            extract_i128_literal_type(lo_ast),
            extract_i128_literal_type(hi_ast),
        ) else {
            self.diags.error(
                "IBX1006",
                span,
                "`Ranged` bounds `Lo` and `Hi` must be integer literal types",
                "Refinement bounds are checked statically by Tier 1 DBM.",
                "Use integer literal bounds such as `Ranged<0, 100>`.",
            );
            return Ty::Error;
        };
        if lo > hi || lo < tlo || hi > thi {
            self.diags.error(
                "IBX1006",
                span,
                format!(
                    "Invalid `Ranged<{lo}, {hi}>` bounds for `{}` (must satisfy `{tlo} <= {lo} <= {hi} <= {thi}`)",
                    base_ty.display(&self.types)
                ),
                "Refinement bounds must be non-empty and lie within the base integer type's domain.",
                "Adjust `Lo`/`Hi` or widen the base type (e.g. `Ranged<i53, ...>`).",
            );
            return Ty::Error;
        }
        base_ty
    }

    /// Resolve `Brand<T, "Tag">` into its erased numeric scalar base `Ty` after validating `"Tag"`,
    /// disallowing nested/non-scalar brands, and enforcing module-wide `(ty, range)` consistency.
    pub(crate) fn resolve_brand_type(&mut self, r: &TSTypeReference<'_>) -> Ty {
        let span = r.span.start;
        let Some(args) = r.type_arguments.as_ref() else {
            self.diags.error(
                "IBX1006",
                span,
                "`Brand<T, \"Tag\">` requires 2 type arguments",
                "Nominal brands wrap a concrete numeric scalar type with a unique string-literal tag.",
                "Write `type RowId = Brand<i32, \"RowId\">;`.",
            );
            return Ty::Error;
        };
        if args.params.len() != 2 {
            self.diags.error(
                "IBX1006",
                span,
                "`Brand<T, \"Tag\">` expects exactly 2 type arguments",
                "First argument is the underlying numeric scalar; second is a string-literal identifier tag.",
                "Write `Brand<i32, \"RowId\">`.",
            );
            return Ty::Error;
        }
        let inner_ast = &args.params[0];
        let nested_alias_brand = self.extract_type_brand(inner_ast).is_some();
        if is_nested_brand_ast(inner_ast) || nested_alias_brand {
            self.diags.error(
                "IBX1006",
                inner_ast.span().start,
                "Nested `Brand<Brand<...>, ...>` is forbidden",
                "Each nominal brand wraps a single numeric scalar (`i32`, `u32`, `i53`, `f64`, or `Ranged<...>`).",
                "Brand the underlying scalar or `Ranged<...>` directly instead of nesting `Brand`.",
            );
            return Ty::Error;
        }
        let base_ty = self.resolve_type(inner_ast);
        if base_ty != Ty::Error && !is_numeric_scalar_ty(base_ty) {
            self.diags.error(
                "IBX1006",
                inner_ast.span().start,
                format!(
                    "`Brand<T, Tag>` base type must be a numeric scalar (`i32`, `u32`, `i53`, `f64`), found `{}`",
                    base_ty.display(&self.types)
                ),
                "Nominal brands lower to zero-cost scalar newtypes across TypeScript, Rust, Swift, and C11.",
                "Use `i32`, `u32`, `i53`, `f64`, or `Ranged<...>` as the base type of `Brand`.",
            );
            return Ty::Error;
        }
        let Some(tag_str) = extract_str_lit(&args.params[1]) else {
            self.diags.error(
                "IBX1006",
                args.params[1].span().start,
                "`Brand<T, Tag>` tag argument must be a string literal type",
                "String-literal tags identify distinct nominal brands at compile time with zero runtime cost.",
                "Pass a string literal such as `Brand<i32, \"RowId\">`.",
            );
            return Ty::Error;
        };
        if !is_valid_brand_tag(&tag_str) {
            self.diags.error(
                "IBX1006",
                args.params[1].span().start,
                format!("Invalid `Brand` tag `{tag_str}`: must match `^[A-Za-z][A-Za-z0-9_]*$`"),
                "Brand tags become nominal foreign identifiers across `.d.ts`, Rust, and Swift.",
                "Use a valid ASCII identifier tag such as `\"RowId\"` or `\"Score\"`.",
            );
            return Ty::Error;
        }
        if base_ty != Ty::Error {
            let tag_sym = self.interner.intern(&tag_str);
            let range = self.extract_type_range(inner_ast);
            self.register_brand_def(tag_sym, None, base_ty, range, span);
        }
        base_ty
    }

    /// Register or validate a module-wide `BrandDef` for `tag_sym`, enforcing consistent `(ty, range)`
    /// across the entire linked module and recording the declaring TypeScript alias name.
    pub(crate) fn register_brand_def(
        &mut self,
        tag_sym: SymId,
        alias_name: Option<&str>,
        ty: Ty,
        range: Option<(i128, i128)>,
        span: u32,
    ) {
        if let Some(pos) = self.types.brand_defs.iter().position(|b| b.tag == tag_sym) {
            let existing_ty = self.types.brand_defs[pos].ty;
            let existing_range = self.types.brand_defs[pos].range;
            if existing_ty != ty || existing_range != range {
                let tag_s = self.interner.resolve(tag_sym).to_owned();
                let exp_ty = existing_ty.display(&self.types);
                let act_ty = ty.display(&self.types);
                self.diags.error(
                    "IBX1045",
                    span,
                    format!(
                        "Conflicting definitions for `Brand` tag `\"{tag_s}\"`: previously `({exp_ty}, {:?})`, now `({act_ty}, {:?})`",
                        existing_range, range
                    ),
                    "Every occurrence of a nominal brand tag within a linked module must resolve to one canonical base type and refinement range.",
                    "Give distinct base types or ranges distinct brand tags.",
                );
                return;
            }
            if let Some(aname) = alias_name {
                let tag_s = self.interner.resolve(tag_sym);
                let default_name = to_pascal_case(tag_s);
                if self.types.brand_defs[pos].alias_name == default_name {
                    self.types.brand_defs[pos].alias_name = aname.to_owned();
                }
            }
            return;
        }
        let default_name = to_pascal_case(self.interner.resolve(tag_sym));
        self.types.brand_defs.push(BrandDef {
            tag: tag_sym,
            alias_name: alias_name.map(str::to_owned).unwrap_or(default_name),
            ty,
            range,
            span,
        });
    }

    /// Extract inclusive `(lo, hi)` bounds from `Ranged<...>`, `Brand<Ranged<...>, ...>`, or a type alias.
    pub(crate) fn extract_type_range(&self, ty: &TSType<'_>) -> Option<(i128, i128)> {
        match ty {
            TSType::TSParenthesizedType(p) => self.extract_type_range(&p.type_annotation),
            TSType::TSTypeReference(r) => {
                let TSTypeName::IdentifierReference(id) = &r.type_name else {
                    return None;
                };
                match id.name.as_str() {
                    "Ranged" => {
                        let args = r.type_arguments.as_ref()?;
                        let (lo_ast, hi_ast) = match args.params.len() {
                            2 => (&args.params[0], &args.params[1]),
                            3 => (&args.params[1], &args.params[2]),
                            _ => return None,
                        };
                        let lo = extract_i128_literal_type(lo_ast)?;
                        let hi = extract_i128_literal_type(hi_ast)?;
                        (lo <= hi).then_some((lo, hi))
                    }
                    "Brand" | "Readonly" | "In" | "Out" | "InOut" | "Value" => {
                        let first = r.type_arguments.as_ref()?.params.first()?;
                        self.extract_type_range(first)
                    }
                    other => self
                        .interner
                        .get(other)
                        .and_then(|s| self.type_alias_ranges.get(&s).copied()),
                }
            }
            _ => None,
        }
    }

    /// Extract nominal brand tag `SymId` from `Brand<T, "Tag">` or a type alias.
    pub(crate) fn extract_type_brand(&mut self, ty: &TSType<'_>) -> Option<SymId> {
        match ty {
            TSType::TSParenthesizedType(p) => self.extract_type_brand(&p.type_annotation),
            TSType::TSTypeReference(r) => {
                let TSTypeName::IdentifierReference(id) = &r.type_name else {
                    return None;
                };
                match id.name.as_str() {
                    "Brand" => {
                        let args = r.type_arguments.as_ref()?;
                        let tag = extract_str_lit(args.params.get(1)?)?;
                        Some(self.interner.intern(&tag))
                    }
                    "Ranged" | "Readonly" | "In" | "Out" | "InOut" | "Value" => {
                        let first = r.type_arguments.as_ref()?.params.first()?;
                        self.extract_type_brand(first)
                    }
                    other => self
                        .interner
                        .get(other)
                        .and_then(|s| self.type_alias_brands.get(&s).copied()),
                }
            }
            _ => None,
        }
    }

    /// Derive the nominal brand tag of a checked `TypedIR` expression (zero IR overhead).
    pub(crate) fn infer_expr_brand(&self, e: &Expr, ctx: &FnCtx) -> Option<SymId> {
        if let Some(&explicit) = ctx.explicit_brand_spans.get(&e.span) {
            return explicit;
        }
        match &e.kind {
            ExprKind::Local(l) => ctx.local_brands.get(l).copied(),
            ExprKind::Global(g) => self.global_brands.get(g).copied(),
            ExprKind::FieldGet {
                struct_id,
                field_idx,
                ..
            }
            | ExprKind::SlabAtField {
                struct_id,
                field_idx,
                ..
            }
            | ExprKind::UnionFieldGet {
                struct_id,
                field_idx,
                ..
            } => self
                .types
                .struct_def(*struct_id)
                .fields
                .get(*field_idx)
                .and_then(|f| f.brand),
            ExprKind::Call { callee, .. } => self
                .fn_sigs
                .get(callee.0 as usize)
                .and_then(|s| s.ret_brand),
            ExprKind::Old(inner) => self.infer_expr_brand(inner, ctx),
            ExprKind::RangedCheck { expr, .. } => self.infer_expr_brand(expr, ctx),
            ExprKind::ResultVal => ctx.ret_brand,
            ExprKind::Ternary {
                then_expr,
                else_expr,
                ..
            } => {
                let tb = self.infer_expr_brand(then_expr, ctx);
                let eb = self.infer_expr_brand(else_expr, ctx);
                if tb == eb { tb } else { None }
            }
            _ => None,
        }
    }

    /// Enforce nominal brand compatibility (`IBX1045`).
    pub(crate) fn expect_brand(
        &mut self,
        expected: Option<SymId>,
        actual: Option<SymId>,
        base_ty: Ty,
        span: u32,
        where_msg: &str,
    ) {
        if base_ty == Ty::Error || expected == actual {
            return;
        }
        let base_s = base_ty.display(&self.types);
        let fmt_b = |b: Option<SymId>| match b {
            Some(sym) => format!("Brand<{base_s}, \"{}\">", self.interner.resolve(sym)),
            None => format!("unbranded `{base_s}`"),
        };
        let exp_s = fmt_b(expected);
        let act_s = fmt_b(actual);
        let hint = match (expected, actual) {
            (Some(sym), None) => format!(
                "Wrap explicitly with `brand<{}>(expr)`.",
                self.interner.resolve(sym)
            ),
            (None, Some(_)) => "Unwrap explicitly with `unbrand(expr)`.".to_owned(),
            (Some(sym), Some(_)) => format!(
                "Brands cannot be mixed; convert via `brand<{}>(unbrand(expr))` only if intentional.",
                self.interner.resolve(sym)
            ),
            (None, None) => unreachable!(),
        };
        self.diags.error(
            "IBX1045",
            span,
            format!("Brand mismatch in {where_msg}: expected {exp_s}, found {act_s}"),
            "Nominal `Brand<T, Tag>` types prevent mixing distinct semantic units at zero runtime cost.",
            hint,
        );
    }

    /// Check `brand<TargetBrand>(x)` and `unbrand(x)` intrinsic calls (erased to `x` at zero cost).
    pub(crate) fn try_check_brand_call(
        &mut self,
        c: &CallExpression<'_>,
        cname: &str,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        let span = c.span.start;
        if cname == "brand" {
            let Some(targ) = c.type_arguments.as_ref().and_then(|ta| ta.params.first()) else {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`brand<Target>(x)` requires a branded type argument",
                    "Specify the nominal brand type to construct.",
                    "Write `brand<MyBrand>(value)`.",
                );
                return Some(err_expr(span));
            };
            let target_ty = self.resolve_type(targ);
            let target_brand = self.extract_type_brand(targ);
            let target_range = self.extract_type_range(targ);
            let Some(tag_sym) = target_brand else {
                self.diags.error(
                    "IBX1045",
                    span,
                    "`brand<Target>(x)` type argument is not a `Brand<T, Tag>` type",
                    "Pass a declared `type MyId = Brand<i32, \"MyId\">` or inline `Brand<...>` type.",
                    "Declare `type MyId = Brand<i32, \"MyId\">` and call `brand<MyId>(x)`.",
                );
                return Some(err_expr(span));
            };
            if c.arguments.len() != 1 {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`brand<Target>(x)` expects exactly 1 value argument",
                    "Wraps a single unbranded base value in a nominal brand at zero runtime cost.",
                    "Call `brand<Target>(value)`.",
                );
                return Some(err_expr(span));
            }
            let arg = self.check_arg(&c.arguments[0], Some(target_ty), ctx);
            self.expect_type(target_ty, arg.ty, arg.span, "`brand<...>` argument");
            if let Some(arg_brand) = self.infer_expr_brand(&arg, ctx)
                && arg_brand != tag_sym
            {
                self.expect_brand(
                    Some(tag_sym),
                    Some(arg_brand),
                    arg.ty,
                    arg.span,
                    "`brand<...>` argument",
                );
            }
            ctx.explicit_brand_spans.insert(span, Some(tag_sym));
            if let Some((lo, hi)) = target_range {
                return Some(Expr {
                    ty: arg.ty,
                    span,
                    kind: ExprKind::RangedCheck {
                        expr: Box::new(arg),
                        lo,
                        hi,
                    },
                });
            }
            return Some(Expr {
                ty: arg.ty,
                span,
                kind: arg.kind,
            });
        }
        if cname == "unbrand" {
            if c.arguments.len() != 1 {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`unbrand(x)` expects exactly 1 argument",
                    "Strips a nominal `Brand<T, Tag>` back to its underlying type at zero runtime cost.",
                    "Call `unbrand(value)`.",
                );
                return Some(err_expr(span));
            }
            let arg = self.check_arg(&c.arguments[0], None, ctx);
            ctx.explicit_brand_spans.insert(span, None);
            return Some(Expr {
                ty: arg.ty,
                span,
                kind: arg.kind,
            });
        }
        None
    }

    pub(crate) fn extract_explicit_param_mode(&self, ty: &TSType<'_>) -> Option<ParamMode> {
        match ty {
            TSType::TSParenthesizedType(p) => self.extract_explicit_param_mode(&p.type_annotation),
            TSType::TSTypeReference(r) => {
                if let TSTypeName::IdentifierReference(id) = &r.type_name {
                    match id.name.as_str() {
                        "Readonly" | "In" => Some(ParamMode::In),
                        "Out" => Some(ParamMode::Out),
                        "InOut" | "Mut" => Some(ParamMode::InOut),
                        other => self
                            .interner
                            .get(other)
                            .and_then(|s| self.type_alias_modes.get(&s).copied()),
                    }
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(crate) fn resolve_param_mode(&self, ty: &TSType<'_>, resolved: Ty) -> ParamMode {
        if let Some(m) = self.extract_explicit_param_mode(ty) {
            return m;
        }
        if matches!(resolved, Ty::TypedArray(_) | Ty::ValueArray(_)) {
            ParamMode::InOut
        } else {
            ParamMode::In
        }
    }
}

/// Unwrap `Value<{ ... }>`, `Readonly<{ ... }>`, or direct `{ ... }` into its member signatures.
pub(crate) fn unwrap_value_struct_literal<'a>(ty: &'a TSType<'a>) -> Option<&'a [TSSignature<'a>]> {
    match ty {
        TSType::TSParenthesizedType(p) => unwrap_value_struct_literal(&p.type_annotation),
        TSType::TSTypeLiteral(lit) => Some(&lit.members),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else {
                return None;
            };
            if matches!(id.name.as_str(), "Value" | "Readonly") {
                let inner = r.type_arguments.as_ref()?.params.first()?;
                unwrap_value_struct_literal(inner)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn extract_str_literal_type(ty: &TSType<'_>) -> Option<String> {
    extract_str_lit(ty)
}

pub(crate) fn extract_int_literal_type(ty: &TSType<'_>) -> Option<i32> {
    let v = extract_i128_literal_type(ty)?;
    if (I32_MIN_128..=I32_MAX_128).contains(&v) {
        Some(v as i32)
    } else {
        None
    }
}

fn extract_const_i128_value(expr: &Expression<'_>) -> Option<i128> {
    match expr {
        Expression::ParenthesizedExpression(p) => extract_const_i128_value(&p.expression),
        Expression::NumericLiteral(n)
            if n.value.fract() == 0.0
                && (-9_007_199_254_740_991.0..=9_007_199_254_740_991.0).contains(&n.value) =>
        {
            Some(n.value as i128)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
            let v = extract_const_i128_value(&u.argument)?;
            Some(-v)
        }
        _ => None,
    }
}

fn unwrap_const_assertion<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            _ => return expr,
        }
    }
}

fn is_reserved_foreign_type_name(name: &str) -> bool {
    name.starts_with("IbxRaw")
        || name.starts_with("ibxMk")
        || matches!(
            name,
            "TrapCode"
                | "TrapError"
                | "TrapException"
                | "IbxSlab"
                | "Result"
                | "Option"
                | "Self"
                | "Error"
                | "TryFrom"
                | "String"
                | "Vec"
                | "Box"
                | "Bool"
                | "Int32"
                | "UInt32"
                | "Int64"
                | "Double"
                | "Float"
                | "Void"
                | "Any"
                | "Sendable"
                | "Equatable"
                | "Hashable"
                | "Comparable"
                | "Boolean"
                | "Int"
                | "UInt"
                | "Long"
                | "Short"
                | "Byte"
                | "Unit"
                | "Nothing"
                | "Brand"
                | "Ranged"
                | "SlabView"
                | "Uint8Array"
                | "Float64Array"
                | "Int32Array"
                | "Uint32Array"
                | "Float32Array"
                | "Int16Array"
                | "Uint16Array"
                | "Int8Array"
                | "ByteBuffer"
                | "ByteOrder"
                | "IntArray"
                | "DoubleArray"
                | "FloatArray"
                | "ShortArray"
                | "ByteArray"
                | "RuntimeException"
                | "UInt8"
                | "UnsafeBufferPointer"
                | "UnsafeRawBufferPointer"
                | "UnsafeMutableBufferPointer"
                | "Bytes"
                | "BytesView"
                | "StrSlice"
                | "ValueArray"
        )
}

fn jni_scalar_slots(ty: Ty) -> u32 {
    match ty {
        Ty::F64 | Ty::I53 => 2,
        _ => 1,
    }
}

impl Checker {
    /// Validate optional 2nd `layout` argument on `openSlab<Row>(buf, layout)` (LLP 0017.006 §2.4.2)
    /// against `Row`'s exact field names, IBSL kinds, and any `Ranged<lo, hi>` bounds.
    pub(crate) fn validate_open_slab_layout(
        &mut self,
        sid: StructId,
        arg: &Argument<'_>,
        span: u32,
    ) {
        let Some(raw_expr) = arg.as_expression() else {
            self.diags.error(
                "IBX1006",
                span,
                "`openSlab` layout argument must be a constant tuple array literal",
                "Optional `@ibex/prelude` layout descriptors are verified statically against `Row` and erased in native codegen.",
                "Pass `[[fieldName, kind], ...]` matching `Row`.",
            );
            return;
        };
        let Expression::ArrayExpression(arr) = unwrap_const_assertion(raw_expr) else {
            self.diags.error(
                "IBX1006",
                raw_expr.span().start,
                "`openSlab` layout argument must be a constant array literal of `[name, kind, lo?, hi?]` tuples",
                "Optional `@ibex/prelude` layout descriptors must match `Row` statically so JS and native cannot drift.",
                "Write `openSlab<Row>(buf, [[\"field\", \"i32\"]])`.",
            );
            return;
        };
        let sdef = self.types.struct_def(sid).clone();
        if arr.elements.len() != sdef.fields.len() {
            self.diags.error(
                "IBX1006",
                arr.span.start,
                format!(
                    "`openSlab<{}>` layout has {} field(s), but `{}` declares {} field(s)",
                    sdef.name,
                    arr.elements.len(),
                    sdef.name,
                    sdef.fields.len()
                ),
                "Every field of the `SlabView` row must appear in exact declaration order.",
                "Update the layout tuple list to match every field of the row type.",
            );
            return;
        }
        for (idx, (elem, fld)) in arr.elements.iter().zip(sdef.fields.iter()).enumerate() {
            let Some(el_expr) = elem.as_expression() else {
                self.diags.error("IBX1006", span, "`openSlab` layout entry must be a tuple literal", "Static layout verification forbids spread elements.", "Use `[name, kind]` tuples.");
                return;
            };
            let Expression::ArrayExpression(tup) = unwrap_const_assertion(el_expr) else {
                self.diags.error("IBX1006", el_expr.span().start, format!("`openSlab` layout entry #{idx} must be a `[name, kind]` tuple"), "Each entry declares one row field.", "Write `[\"field\", \"f64\"]`.");
                return;
            };
            let expected_kind = match fld.ty {
                Ty::F64 => "f64",
                Ty::I32 => "i32",
                Ty::U32 => "u32",
                Ty::Bool => "bool",
                Ty::StrSlice | Ty::BytesView => "bytes",
                _ => "unknown",
            };
            let name_lit = tup.elements.first().and_then(|e| e.as_expression()).and_then(|e| {
                if let Expression::StringLiteral(s) = unwrap_const_assertion(e) {
                    s.value.as_str()
                } else {
                    None
                }
            });
            let kind_lit = tup.elements.get(1).and_then(|e| e.as_expression()).and_then(|e| {
                if let Expression::StringLiteral(s) = unwrap_const_assertion(e) {
                    s.value.as_str()
                } else {
                    None
                }
            });
            if name_lit != Some(fld.name.as_str()) || kind_lit != Some(expected_kind) {
                self.diags.error(
                    "IBX1006",
                    tup.span.start,
                    format!(
                        "`openSlab<{}>` layout entry #{idx} mismatch: expected `[\"{}\", \"{}\"]`",
                        sdef.name, fld.name, expected_kind
                    ),
                    "The `@ibex/prelude` layout descriptor must match `Row`'s exact field names and kinds in order.",
                    format!("Use `[\"{}\", \"{}\"]` at index {idx}.", fld.name, expected_kind),
                );
                return;
            }
            match (fld.range, tup.elements.len()) {
                (None, 2) => {}
                (Some((lo, hi)), 4) => {
                    let got_lo = tup.elements.get(2).and_then(|e| e.as_expression()).and_then(extract_const_i128_value);
                    let got_hi = tup.elements.get(3).and_then(|e| e.as_expression()).and_then(extract_const_i128_value);
                    if got_lo != Some(lo) || got_hi != Some(hi) {
                        self.diags.error(
                            "IBX1006",
                            tup.span.start,
                            format!(
                                "`openSlab<{}>` field `{}` range mismatch: expected `[{lo}, {hi}]`",
                                sdef.name, fld.name
                            ),
                            "Ranged slab fields must pass exact `[lo, hi]` bounds so `@ibex/prelude` matches native/JS traps.",
                            format!("Write `[\"{}\", \"{expected_kind}\", {lo}, {hi}]`.", fld.name),
                        );
                    }
                }
                (Some((lo, hi)), _) => {
                    self.diags.error(
                        "IBX1006",
                        tup.span.start,
                        format!(
                            "`openSlab<{}>` ranged field `{}` requires `[name, kind, {lo}, {hi}]` bounds in layout descriptor",
                            sdef.name, fld.name
                        ),
                        "Ranged slab fields enforce `[lo, hi]` at runtime in C11, compiled JS, and `@ibex/prelude`.",
                        format!("Write `[\"{}\", \"{expected_kind}\", {lo}, {hi}]`.", fld.name),
                    );
                }
                (None, _) => {
                    self.diags.error(
                        "IBX1006",
                        tup.span.start,
                        format!(
                            "`openSlab<{}>` non-ranged field `{}` expects 2-element tuple `[\"{}\", \"{expected_kind}\"]`",
                            sdef.name, fld.name, fld.name
                        ),
                        "Only `Ranged<Lo, Hi>` fields carry `[lo, hi]` bounds in the layout descriptor.",
                        format!("Write `[\"{}\", \"{expected_kind}\"]`.", fld.name),
                    );
                }
            }
        }
    }

    /// Enforce cross-target identifier hygiene, reserved names, `to_snake_case`/`to_pascal_case`
    /// collisions, and JVM 255-slot JNI limits (LLP 0017.006 §2.3.2 & §3.3.2).
    pub(crate) fn validate_cross_target_names(&mut self, module: &Module) {
        let mut exported_structs: Vec<StructId> = Vec::new();
        let mut exported_brands: Vec<SymId> = Vec::new();
        let mut push_brand = |b: Option<SymId>| {
            if let Some(sym) = b
                && !exported_brands.contains(&sym)
            {
                exported_brands.push(sym);
            }
        };

        let mut fn_snake_seen: HashMap<String, String> = HashMap::default();
        let mut fn_pascal_seen: HashMap<String, String> = HashMap::default();
        for f in &module.functions {
            if !f.exported {
                continue;
            }
            let snake = to_snake_case(&f.name);
            if matches!(snake.as_str(), "make_trap" | "open_ibsl_view")
                || f.name.starts_with("ibxMk")
            {
                self.diags.error(
                    "IBX1006",
                    f.span,
                    format!("Exported function `{}` collides with a reserved FFI helper name", f.name),
                    "Generated Rust/Kotlin wrappers reserve `make_trap`, `open_ibsl_view`, and `ibxMk*`.",
                    "Rename the exported function.",
                );
            }
            if let Some(prev) = fn_snake_seen.insert(snake.clone(), f.name.clone()) {
                self.diags.error(
                    "IBX1006",
                    f.span,
                    format!("Exported functions `{prev}` and `{}` collide as `{snake}` in Rust FFI", f.name),
                    "Rust FFI converts exported names to `snake_case`.",
                    "Rename one of the exported functions so their `snake_case` names are distinct.",
                );
            }
            let pascal = to_pascal_case(&f.name);
            if let Some(prev) = fn_pascal_seen.insert(pascal.clone(), f.name.clone()) {
                self.diags.error(
                    "IBX1006",
                    f.span,
                    format!("Exported functions `{prev}` and `{}` collide as `n{pascal}` in Kotlin/JNI FFI", f.name),
                    "Kotlin/JNI converts exported names to `PascalCase` for private native bridges.",
                    "Rename one of the exported functions so their `PascalCase` names are distinct.",
                );
            }

            let mut param_snake_seen: HashMap<String, String> = HashMap::default();
            let has_bufs = fn_has_buffer_params(f);
            let mut jni_direct_slots = 0u32;
            let mut jni_heap_slots = 0u32;
            for &pid in &f.params {
                let p = &f.locals[pid.0 as usize];
                let psnake = to_snake_case(&p.name);
                if psnake.starts_with("__ibx_") {
                    self.diags.error(
                        "IBX1006",
                        f.span,
                        format!("Exported parameter `{}` in `{}` collides with a reserved `__ibx_*` FFI local", p.name, f.name),
                        "Generated Rust wrapper locals reserve the `__ibx_` prefix.",
                        "Rename the parameter.",
                    );
                }
                if let Some(prev) = param_snake_seen.insert(psnake.clone(), p.name.clone()) {
                    self.diags.error(
                        "IBX1006",
                        f.span,
                        format!("Parameters `{prev}` and `{}` in `{}` collide as `{psnake}` in Rust FFI", p.name, f.name),
                        "Rust FFI converts parameter names to `snake_case`.",
                        "Rename one parameter so their `snake_case` names are distinct.",
                    );
                }
                push_brand(p.brand);
                match p.ty {
                    Ty::Struct(sid) => {
                        if !exported_structs.contains(&sid) {
                            exported_structs.push(sid);
                        }
                        let slots: u32 = module
                            .types
                            .struct_def(sid)
                            .fields
                            .iter()
                            .map(|fld| jni_scalar_slots(fld.ty))
                            .sum();
                        jni_direct_slots += slots;
                        jni_heap_slots += slots;
                    }
                    Ty::SlabView(sid) => {
                        if !exported_structs.contains(&sid) {
                            exported_structs.push(sid);
                        }
                        jni_direct_slots += 3;
                        jni_heap_slots += 1;
                    }
                    Ty::TypedArray(_) | Ty::BytesView | Ty::StrSlice => {
                        jni_direct_slots += 3;
                        jni_heap_slots += 1;
                    }
                    other => {
                        let s = jni_scalar_slots(other);
                        jni_direct_slots += s;
                        jni_heap_slots += s;
                    }
                }
            }
            push_brand(f.ret_brand);
            if let Ty::Struct(sid) = f.ret_ty
                && !exported_structs.contains(&sid)
            {
                exported_structs.push(sid);
            }
            let max_slots = if has_bufs {
                jni_direct_slots.max(jni_heap_slots)
            } else {
                jni_heap_slots
            };
            if max_slots > 255 {
                self.diags.error(
                    "IBX1006",
                    f.span,
                    format!(
                        "Exported function `{}` requires {max_slots} flattened JVM parameter slots (JVM limit is 255)",
                        f.name
                    ),
                    "JNI flattens flat POD struct parameters into primitive arguments subject to the JVM 255-slot method descriptor cap.",
                    "Pass large structures via `TypedArray` or `SlabView<Row>` instead of by-value POD parameters.",
                );
            }
        }

        let mut type_names_seen: HashMap<String, String> = HashMap::default();
        for sid in exported_structs {
            let s = module.types.struct_def(sid);
            if is_reserved_foreign_type_name(&s.name) {
                self.diags.error(
                    "IBX1006",
                    s.span_start,
                    format!("Exported struct `{}` collides with a reserved foreign type name", s.name),
                    "Exported POD structs share namespaces with generated Rust, Swift, Kotlin, and `.d.ts` wrapper types.",
                    "Rename the struct.",
                );
            }
            if let Some(prev) = type_names_seen.insert(s.name.clone(), format!("struct `{}`", s.name)) {
                self.diags.error(
                    "IBX1006",
                    s.span_start,
                    format!("Exported struct `{}` collides with {prev}", s.name),
                    "Every exported POD struct and nominal brand must have a unique foreign type name.",
                    "Rename one of the colliding types.",
                );
            }
            let mut field_snake_seen: HashMap<String, String> = HashMap::default();
            let mut factory_slots = 0u32;
            for fld in &s.fields {
                push_brand(fld.brand);
                factory_slots += jni_scalar_slots(fld.ty);
                let fsnake = to_snake_case(&fld.name);
                if let Some(prev) = field_snake_seen.insert(fsnake.clone(), fld.name.clone()) {
                    self.diags.error(
                        "IBX1006",
                        s.span_start,
                        format!(
                            "Fields `{prev}` and `{}` in exported struct `{}` collide as `{fsnake}` in Rust FFI",
                            fld.name, s.name
                        ),
                        "Rust FFI converts struct field names to `snake_case`.",
                        "Rename one of the colliding struct fields.",
                    );
                }
            }
            if factory_slots > 255 {
                self.diags.error(
                    "IBX1006",
                    s.span_start,
                    format!(
                        "Exported POD struct `{}` requires {factory_slots} JVM factory slots (JVM limit is 255)",
                        s.name
                    ),
                    "Kotlin/JNI constructs returned POD structs via an `ibxMk*` factory subject to the JVM 255-slot cap.",
                    "Reduce field count or pass via `SlabView<Row>`.",
                );
            }
        }

        for bsym in exported_brands {
            let Some(bdef) = module.types.brand_def(bsym) else {
                continue;
            };
            if is_reserved_foreign_type_name(&bdef.alias_name) {
                self.diags.error(
                    "IBX1006",
                    bdef.span,
                    format!(
                        "Exported brand type `{}` collides with a reserved foreign type name",
                        bdef.alias_name
                    ),
                    "Exported nominal brands become public wrapper types in Rust, Swift, and `.d.ts`.",
                    "Rename the brand type alias.",
                );
            }
            if let Some(prev) = type_names_seen.insert(
                bdef.alias_name.clone(),
                format!("brand `{}`", bdef.alias_name),
            ) {
                self.diags.error(
                    "IBX1006",
                    bdef.span,
                    format!("Exported brand `{}` collides with {prev}", bdef.alias_name),
                    "Every exported POD struct and nominal brand must have a unique foreign type name.",
                    "Rename the brand type alias or tag.",
                );
            }
        }
    }
}
