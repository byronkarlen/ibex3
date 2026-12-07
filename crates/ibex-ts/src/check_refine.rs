//! Refinement types (`Ranged<Lo, Hi>`, `Ranged<T, Lo, Hi>`) and zero-cost nominal
//! branded types (`Brand<T, Tag>`, `brand<B>(x)`, `unbrand(x)`) for Ibex TS v0.8.0.

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx};
use crate::check_expr::err_expr;
use crate::ir::*;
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

    /// Resolve `Brand<T, "Tag">` into its erased base `Ty` after validating `"Tag"`.
    pub(crate) fn resolve_brand_type(&mut self, r: &TSTypeReference<'_>) -> Ty {
        let span = r.span.start;
        let Some(args) = r.type_arguments.as_ref() else {
            self.diags.error(
                "IBX1006",
                span,
                "`Brand<T, \"Tag\">` requires 2 type arguments",
                "Nominal brands wrap a concrete base type with a unique string-literal tag.",
                "Write `type RowId = Brand<i32, \"RowId\">;`.",
            );
            return Ty::Error;
        };
        if args.params.len() != 2 {
            self.diags.error(
                "IBX1006",
                span,
                "`Brand<T, \"Tag\">` expects exactly 2 type arguments",
                "First argument is the underlying type; second is a string-literal tag.",
                "Write `Brand<i32, \"RowId\">`.",
            );
            return Ty::Error;
        }
        let base_ty = self.resolve_type(&args.params[0]);
        if extract_str_lit(&args.params[1]).is_none() {
            self.diags.error(
                "IBX1006",
                args.params[1].span().start,
                "`Brand<T, Tag>` tag argument must be a string literal type",
                "String-literal tags identify distinct nominal brands at compile time with zero runtime cost.",
                "Pass a string literal such as `Brand<i32, \"RowId\">`.",
            );
            return Ty::Error;
        }
        base_ty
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
            ExprKind::ResultVal => ctx.ret_brand,
            ExprKind::Un { op: UnOp::Neg, arg } => self.infer_expr_brand(arg, ctx),
            ExprKind::Ternary {
                then_expr,
                else_expr,
                ..
            } => {
                let tb = self.infer_expr_brand(then_expr, ctx);
                let eb = self.infer_expr_brand(else_expr, ctx);
                if tb == eb { tb } else { None }
            }
            ExprKind::I53Bin {
                op, left, right, ..
            }
            | ExprKind::Bin { op, left, right } => {
                // Unary negation `-x` on `i32`/`i53` lowers to `0 - x`.
                if *op == BinOp::Sub
                    && matches!(left.kind, ExprKind::LitI32(0) | ExprKind::LitI53(0))
                    && left.span == e.span
                {
                    return self.infer_expr_brand(right, ctx);
                }
                if matches!(op, BinOp::Add | BinOp::Sub) {
                    let lb = self.infer_expr_brand(left, ctx);
                    let rb = self.infer_expr_brand(right, ctx);
                    if lb == rb { lb } else { None }
                } else {
                    None
                }
            }
            ExprKind::Math {
                op: MathOp::Min | MathOp::Max | MathOp::Abs,
                args,
            } => {
                let first = args.first().and_then(|a| self.infer_expr_brand(a, ctx));
                if args.iter().all(|a| self.infer_expr_brand(a, ctx) == first) {
                    first
                } else {
                    None
                }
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
