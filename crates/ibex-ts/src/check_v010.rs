//! v0.10.0 type-checker extensions (`LLP 0020.007`):
//! - `clamp(x, lo, hi)` intrinsic across `i32`/`u32`/`i53`/`f64`,
//! - `checkedBrand<B>(x, lo?, hi?)` runtime-checked refinement constructor,
//! - `idiv53`/`imod53` explicit 53-bit integer division/modulo,
//! - `ValueArray<T>` methods (`get`, `set`, `pop`, `clear`, `push`),
//! - 1-arg `Bytes.subarray(start)`, and
//! - named `const LAYOUT = [...] as const` slab layout bindings for `openSlab<Row>(buf, LAYOUT)`.
//!
//! @ref LLP 0020.007#2-milestone-a--first-class-exprbrand-checked-constructors--surface-parity

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx};
use crate::check_expr::err_expr;
use crate::check_refine::{extract_const_i128_value, unwrap_const_assertion};
use crate::ir::*;
use crate::types::*;

/// One parsed `[name, kind]` or `[name, kind, lo, hi]` entry from a `SlabFieldSpec[]` literal.
#[derive(Clone, Debug)]
pub(crate) struct SlabLayoutEntry {
    pub name: String,
    pub kind: String,
    pub range: Option<(i128, i128)>,
    pub elem_count: usize,
    pub span: u32,
}

/// True when `name` is a reserved Ibex TS built-in intrinsic that user functions cannot shadow.
pub(crate) fn is_reserved_intrinsic_name(name: &str) -> bool {
    matches!(
        name,
        "i32"
            | "u32"
            | "i53"
            | "f64"
            | "print"
            | "clamp"
            | "checkedBrand"
            | "brand"
            | "unbrand"
            | "idiv"
            | "imod"
            | "idiv53"
            | "imod53"
            | "udiv"
            | "umod"
            | "checkedDiv"
            | "checkedMod"
            | "f64TotalCmp"
            | "openSlab"
            | "subview"
            | "asBytes"
            | "bytes"
            | "strSlice"
            | "strEq"
            | "strStartsWith"
            | "strContains"
            | "strContainsAsciiFold"
            | "strCompare"
            | "strHash32"
            | "writeBytes"
            | "writeI32Dec"
            | "writeU32Dec"
            | "writeF64Dec"
            | "writeJsonStr"
            | "fmt"
            | "jsonFmt"
            | "matchBytes"
            | "matchBytesRange"
            | "readU16LE"
            | "readI16LE"
            | "readI32LE"
            | "readU32LE"
            | "readF32LE"
            | "readF64LE"
            | "writeU16LE"
            | "writeI16LE"
            | "writeI32LE"
            | "writeU32LE"
            | "writeF32LE"
            | "writeF64LE"
            | "readU16BE"
            | "readI16BE"
            | "readI32BE"
            | "readU32BE"
            | "readF32BE"
            | "readF64BE"
            | "writeU16BE"
            | "writeI16BE"
            | "writeI32BE"
            | "writeU32BE"
            | "writeF32BE"
            | "writeF64BE"
            | "f64Table"
            | "f32Table"
            | "i32Table"
            | "u32Table"
            | "u8Table"
            | "certify"
            | "requires"
            | "ensures"
            | "invariant"
            | "decreases"
            | "assert"
            | "fail"
            | "old"
            | "result"
            | "forall"
            | "exists"
            | "likely"
            | "unlikely"
            | "sha256CompressBlock"
    )
}

/// True when a variable type annotation is omitted, `readonly SlabFieldSpec[]`, `SlabFieldSpec[]`,
/// or `ReadonlyArray<SlabFieldSpec>` / `Array<SlabFieldSpec>`.
pub(crate) fn is_slab_layout_type_ann(ann: Option<&oxc_ast::ast::TSTypeAnnotation<'_>>) -> bool {
    let Some(a) = ann else {
        return true;
    };
    let mut t = &a.type_annotation;
    if let TSType::TSTypeOperatorType(op) = t {
        t = &op.type_annotation;
    }
    if let TSType::TSArrayType(arr) = t
        && let TSType::TSTypeReference(tr) = &arr.element_type
        && let TSTypeName::IdentifierReference(id) = &tr.type_name
    {
        return id.name.as_str() == "SlabFieldSpec";
    }
    if let TSType::TSTypeReference(tr) = t
        && let TSTypeName::IdentifierReference(id) = &tr.type_name
        && matches!(id.name.as_str(), "ReadonlyArray" | "Array")
        && let Some(ta) = &tr.type_arguments
        && ta.params.len() == 1
        && let TSType::TSTypeReference(elem) = &ta.params[0]
        && let TSTypeName::IdentifierReference(eid) = &elem.type_name
    {
        return eid.name.as_str() == "SlabFieldSpec";
    }
    false
}

/// True when `ty` references any type-alias name present in `unresolved`.
fn ts_type_mentions_unresolved(
    ty: &TSType<'_>,
    unresolved: &rustc_hash::FxHashSet<String>,
) -> bool {
    match ty {
        TSType::TSTypeReference(tr) => {
            if let TSTypeName::IdentifierReference(id) = &tr.type_name
                && unresolved.contains(id.name.as_str())
            {
                return true;
            }
            if let Some(args) = &tr.type_arguments {
                for p in &args.params {
                    if ts_type_mentions_unresolved(p, unresolved) {
                        return true;
                    }
                }
            }
            false
        }
        TSType::TSParenthesizedType(p) => ts_type_mentions_unresolved(&p.type_annotation, unresolved),
        TSType::TSTypeOperatorType(op) => ts_type_mentions_unresolved(&op.type_annotation, unresolved),
        TSType::TSArrayType(arr) => ts_type_mentions_unresolved(&arr.element_type, unresolved),
        TSType::TSUnionType(u) => u.types.iter().any(|t| ts_type_mentions_unresolved(t, unresolved)),
        TSType::TSIntersectionType(i) => i.types.iter().any(|t| ts_type_mentions_unresolved(t, unresolved)),
        TSType::TSTupleType(tup) => tup.element_types.iter().any(|el| match el {
            oxc_ast::ast::TSTupleElement::TSOptionalType(o) => {
                ts_type_mentions_unresolved(&o.type_annotation, unresolved)
            }
            oxc_ast::ast::TSTupleElement::TSRestType(r) => {
                ts_type_mentions_unresolved(&r.type_annotation, unresolved)
            }
            oxc_ast::ast::TSTupleElement::TSNamedTupleMember(m) => {
                if let Some(t) = m.element_type.as_ts_type() {
                    ts_type_mentions_unresolved(t, unresolved)
                } else {
                    false
                }
            }
            other => other
                .as_ts_type()
                .is_some_and(|t| ts_type_mentions_unresolved(t, unresolved)),
        }),
        TSType::TSTypeLiteral(lit) => lit.members.iter().any(|m| match m {
            oxc_ast::ast::TSSignature::TSPropertySignature(p) => p
                .type_annotation
                .as_ref()
                .is_some_and(|a| ts_type_mentions_unresolved(&a.type_annotation, unresolved)),
            _ => false,
        }),
        TSType::TSFunctionType(ft) => {
            ft.params.items.iter().any(|p| {
                p.type_annotation
                    .as_ref()
                    .is_some_and(|a| ts_type_mentions_unresolved(&a.type_annotation, unresolved))
            }) || ts_type_mentions_unresolved(&ft.return_type.type_annotation, unresolved)
        }
        _ => false,
    }
}

/// True if `ty` directly names `Brand<...>` (possibly wrapped in parentheses, `Readonly`, `In`, `Out`, `InOut`, `Value`, or `Ranged`).
/// Returns `false` for transparent type-alias references (`type Local = Orig;`) so multi-file import aliases do not trigger duplicate-brand errors.
pub(crate) fn is_direct_brand_type(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSParenthesizedType(p) => is_direct_brand_type(&p.type_annotation),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else {
                return false;
            };
            match id.name.as_str() {
                "Brand" => true,
                "Ranged" | "Readonly" | "In" | "Out" | "InOut" | "Value" => r
                    .type_arguments
                    .as_ref()
                    .and_then(|ta| ta.params.first())
                    .is_some_and(is_direct_brand_type),
                _ => false,
            }
        }
        _ => false,
    }
}

/// Attempt to parse a `[ ["field", "i32"], ["score", "i32", 0, 100] ] as const` literal as a compile-time `SlabFieldSpec[]`.
pub(crate) fn try_parse_slab_layout_literal(expr: &Expression<'_>) -> Option<Vec<SlabLayoutEntry>> {
    let Expression::ArrayExpression(arr) = unwrap_const_assertion(expr) else {
        return None;
    };
    if arr.elements.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(arr.elements.len());
    for elem in &arr.elements {
        let el_expr = elem.as_expression()?;
        let Expression::ArrayExpression(tup) = unwrap_const_assertion(el_expr) else {
            return None;
        };
        if tup.elements.len() < 2 {
            return None;
        }
        let name_lit = tup.elements.first()?.as_expression().and_then(|e| {
            if let Expression::StringLiteral(s) = unwrap_const_assertion(e) {
                s.value.as_str().map(str::to_owned)
            } else {
                None
            }
        })?;
        let kind_lit = tup.elements.get(1)?.as_expression().and_then(|e| {
            if let Expression::StringLiteral(s) = unwrap_const_assertion(e) {
                s.value.as_str().map(str::to_owned)
            } else {
                None
            }
        })?;
        if !matches!(kind_lit.as_str(), "f64" | "i32" | "u32" | "bool" | "bytes") {
            return None;
        }
        let range = if tup.elements.len() == 4 {
            let lo = tup.elements.get(2)?.as_expression().and_then(extract_const_i128_value)?;
            let hi = tup.elements.get(3)?.as_expression().and_then(extract_const_i128_value)?;
            Some((lo, hi))
        } else {
            None
        };
        out.push(SlabLayoutEntry {
            name: name_lit,
            kind: kind_lit,
            range,
            elem_count: tup.elements.len(),
            span: tup.span.start,
        });
    }
    Some(out)
}

impl Checker {
    /// Validate parsed `SlabLayoutEntry` list against `Row`'s fields, IBSL kinds, and `Ranged` bounds.
    pub(crate) fn validate_slab_layout_entries(
        &mut self,
        sid: StructId,
        entries: &[SlabLayoutEntry],
        span: u32,
    ) {
        let sdef = self.types.struct_def(sid).clone();
        if entries.len() != sdef.fields.len() {
            self.diags.error(
                "IBX1006",
                span,
                format!(
                    "`openSlab<{}>` layout has {} field(s), but `{}` declares {} field(s)",
                    sdef.name,
                    entries.len(),
                    sdef.name,
                    sdef.fields.len()
                ),
                "Every field of the `SlabView` row must appear in exact declaration order.",
                "Update the layout tuple list to match every field of the row type.",
            );
            return;
        }
        for (idx, (ent, fld)) in entries.iter().zip(sdef.fields.iter()).enumerate() {
            let expected_kind = match fld.ty {
                Ty::F64 => "f64",
                Ty::I32 => "i32",
                Ty::U32 => "u32",
                Ty::Bool => "bool",
                Ty::StrSlice | Ty::BytesView => "bytes",
                _ => "unknown",
            };
            if ent.name != fld.name || ent.kind != expected_kind {
                self.diags.error(
                    "IBX1006",
                    ent.span,
                    format!(
                        "`openSlab<{}>` layout entry #{idx} mismatch: expected `[\"{}\", \"{}\"]`",
                        sdef.name, fld.name, expected_kind
                    ),
                    "The `@ibex/prelude` layout descriptor must match `Row`'s exact field names and kinds in order.",
                    format!("Use `[\"{}\", \"{}\"]` at index {idx}.", fld.name, expected_kind),
                );
                return;
            }
            match (fld.range, ent.elem_count) {
                (None, 2) => {}
                (Some((lo, hi)), 4) => {
                    if ent.range != Some((lo, hi)) {
                        self.diags.error(
                            "IBX1006",
                            ent.span,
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
                        ent.span,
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
                        ent.span,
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

    /// Check `clamp(x, lo, hi)` across `i32`/`u32`/`i53`/`f64` (LLP 0020.007 §2.3).
    pub(crate) fn check_clamp_call(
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
                "`clamp(x, lo, hi)` expects exactly 3 numeric arguments",
                "Clamps `x` into the closed interval `[lo, hi]` across `i32`, `u32`, `i53`, or `f64`.",
                "Call `clamp(x, lo, hi)`.",
            );
            return err_expr(span);
        }
        fn unwrap_parens<'b>(mut e: &'b Expression<'b>) -> &'b Expression<'b> {
            while let Expression::ParenthesizedExpression(p) = e {
                e = &p.expression;
            }
            e
        }
        fn is_bare_num_lit(arg: &Argument<'_>) -> bool {
            let Some(e) = arg.as_expression().map(unwrap_parens) else {
                return false;
            };
            matches!(e, Expression::NumericLiteral(_))
                || matches!(e, Expression::UnaryExpression(u) if matches!(unwrap_parens(&u.argument), Expression::NumericLiteral(_)))
        }
        fn is_neg_num_lit(arg: &Argument<'_>) -> bool {
            let Some(e) = arg.as_expression().map(unwrap_parens) else {
                return false;
            };
            matches!(
                e,
                Expression::UnaryExpression(u)
                    if u.operator == UnaryOperator::UnaryNegation
                        && matches!(unwrap_parens(&u.argument), Expression::NumericLiteral(_))
            )
        }
        let mut hint = expected.filter(|t| t.is_numeric());
        let mut pre_lo: Option<Expr> = None;
        let mut pre_hi: Option<Expr> = None;
        if hint.is_none() && is_bare_num_lit(&c.arguments[0]) {
            if !is_bare_num_lit(&c.arguments[1]) {
                let cand_lo = self.check_arg(&c.arguments[1], None, ctx);
                if cand_lo.ty.is_numeric() {
                    hint = Some(cand_lo.ty);
                }
                pre_lo = Some(cand_lo);
            } else {
                let cand_hi = self.check_arg(&c.arguments[2], None, ctx);
                if cand_hi.ty.is_numeric() {
                    hint = Some(cand_hi.ty);
                }
                pre_hi = Some(cand_hi);
            }
        }
        let val = if hint == Some(Ty::U32) && is_neg_num_lit(&c.arguments[0]) {
            self.diags.error(
                "IBX1003",
                c.arguments[0].span().start,
                "Type mismatch in `clamp` value: expected `u32`, found negative literal",
                "Unsigned `u32` values cannot hold negative numbers.",
                "Use a non-negative `u32` value (e.g. `u32(0)`) or `i32` bounds.",
            );
            Expr::unbranded(Ty::U32, c.arguments[0].span().start, ExprKind::LitU32(0))
        } else {
            self.check_arg(&c.arguments[0], hint, ctx)
        };
        let ty = if val.ty.is_numeric() {
            val.ty
        } else {
            hint.unwrap_or(Ty::I32)
        };
        if !val.ty.is_numeric() && val.ty != Ty::Error {
            self.expect_type(ty, val.ty, val.span, "`clamp` value");
        }
        let check_clamp_bound = |this: &mut Self,
                                 arg: &Argument<'_>,
                                 pre: Option<Expr>,
                                 label: &str,
                                 ctx: &mut FnCtx|
         -> Expr {
            if let Some(e) = pre {
                return e;
            }
            if ty == Ty::U32 && is_neg_num_lit(arg) {
                this.diags.error(
                    "IBX1003",
                    arg.span().start,
                    format!("Type mismatch in {label}: expected `u32`, found negative literal"),
                    "Unsigned `u32` values cannot hold negative numbers.",
                    "Use a non-negative `u32` literal (e.g. `u32(0)`) or `i32` bounds.",
                );
                return Expr::unbranded(Ty::U32, arg.span().start, ExprKind::LitU32(0));
            }
            this.check_arg(arg, Some(ty), ctx)
        };
        let lo = check_clamp_bound(self, &c.arguments[1], pre_lo, "`clamp` lower bound", ctx);
        let hi = check_clamp_bound(self, &c.arguments[2], pre_hi, "`clamp` upper bound", ctx);
        self.expect_type(ty, lo.ty, lo.span, "`clamp` lower bound");
        self.expect_type(ty, hi.ty, hi.span, "`clamp` upper bound");
        for (arg, label) in [(&val, "`clamp` value"), (&lo, "`clamp` lower bound"), (&hi, "`clamp` upper bound")] {
            if let Some(b) = arg.brand {
                self.expect_brand(None, Some(b), arg.ty, arg.span, label);
            }
        }
        Expr::unbranded(
            ty,
            span,
            ExprKind::Clamp {
                val: Box::new(val),
                lo: Box::new(lo),
                hi: Box::new(hi),
                unchecked: false,
            },
        )
    }

    /// Check `checkedBrand<Target>(x)` or `checkedBrand<Target>(x, lo, hi)` (LLP 0020.007 §2.4).
    pub(crate) fn check_checked_brand_call(
        &mut self,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = c.span.start;
        let Some(targ) = c.type_arguments.as_ref().and_then(|ta| ta.params.first()) else {
            self.diags.error(
                "IBX1010",
                span,
                "`checkedBrand<Target>(x, lo, hi)` requires a ranged `Brand` type argument",
                "Specify the ranged nominal brand type to validate and construct at runtime.",
                "Write `checkedBrand<SafeScore>(x, 0, 100)`.",
            );
            return err_expr(span);
        };
        let target_ty = self.resolve_type(targ);
        let target_brand = self.extract_type_brand(targ);
        let target_range = self.extract_type_range(targ);
        let (Some(tag_sym), Some((lo, hi))) = (target_brand, target_range) else {
            self.diags.error(
                "IBX1046",
                span,
                "`checkedBrand<Target>(x, lo, hi)` requires a ranged `Brand<Ranged<Lo, Hi>, Tag>` type argument",
                "Use `checkedBrand` only for nominal brands with an integer refinement range; plain brands have no runtime check.",
                "Use `brand<MyBrand>(x)` for unranged brands, or declare `type Score = Brand<Ranged<0, 100>, \"Score\">`.",
            );
            return Expr::branded(Ty::Error, span, ExprKind::LitI32(0), target_brand);
        };
        if c.arguments.len() != 3 {
            if (c.arguments.len() == 1 || c.arguments.len() == 2) && c.span.end > c.span.start {
                let arg0_end = c.arguments[0].span().end;
                let close_paren = c.span.end - 1;
                let (ed_start, ed_end) = if arg0_end <= close_paren {
                    (arg0_end, close_paren)
                } else {
                    (close_paren, close_paren)
                };
                self.diags.error_with_edit(
                    "IBX1046",
                    span,
                    format!(
                        "`checkedBrand<Target>(x, {lo}, {hi})` requires explicit literal bounds `({lo}, {hi})` for 3-way `@ibex/prelude` parity"
                    ),
                    "Type arguments are erased when running directly under Node with `@ibex/prelude`, so explicit `(lo, hi)` bounds guarantee identical runtime trapping across C11, compiled JS, and Node.",
                    format!("Pass `checkedBrand<Target>(x, {lo}, {hi})` (or run `--fix` to insert `, {lo}, {hi}`)."),
                    crate::diag::TextEdit {
                        start: ed_start,
                        end: ed_end,
                        replacement: format!(", {lo}, {hi}"),
                    },
                );
            } else {
                self.diags.error(
                    "IBX1010",
                    span,
                    "`checkedBrand<Target>(x, lo, hi)` expects exactly 3 arguments",
                    "Pass `checkedBrand<B>(x, lo, hi)` matching `B`'s declared range for 3-way C11/JS/`@ibex/prelude` parity.",
                    format!("Call `checkedBrand<Target>(x, {lo}, {hi})`."),
                );
            }
            return Expr::branded(Ty::Error, span, ExprKind::LitI32(0), Some(tag_sym));
        }
        let arg = self.check_arg(&c.arguments[0], Some(target_ty), ctx);
        self.expect_type(target_ty, arg.ty, arg.span, "`checkedBrand<...>` argument");
        if let Some(arg_brand) = arg.brand
            && arg_brand != tag_sym
        {
            self.expect_brand(
                Some(tag_sym),
                Some(arg_brand),
                arg.ty,
                arg.span,
                "`checkedBrand<...>` argument",
            );
        }
        let got_lo = c.arguments[1]
            .as_expression()
            .and_then(extract_const_i128_value);
        let got_hi = c.arguments[2]
            .as_expression()
            .and_then(extract_const_i128_value);
        if got_lo != Some(lo) || got_hi != Some(hi) {
            let s1 = c.arguments[1].span().start;
            let e2 = c.arguments[2].span().end;
            self.diags.error_with_edit(
                "IBX1046",
                span,
                format!(
                    "`checkedBrand` explicit bounds do not match target range `[{lo}, {hi}]`"
                ),
                "Explicit `(lo, hi)` arguments must exactly match the declared `Ranged` bounds so C11, compiled JS, and `@ibex/prelude` enforce the exact same interval.",
                format!("Pass `checkedBrand<Target>(x, {lo}, {hi})`."),
                crate::diag::TextEdit {
                    start: s1,
                    end: e2,
                    replacement: format!("{lo}, {hi}"),
                },
            );
        }
        Expr::branded(
            arg.ty,
            span,
            ExprKind::RangedCheck {
                expr: Box::new(arg),
                lo,
                hi,
                runtime_checked: true,
                unchecked: false,
            },
            Some(tag_sym),
        )
    }

    /// Check explicit 53-bit integer `idiv53(a, b)` / `imod53(a, b)` calls (LLP 0020.007 §2.5).
    pub(crate) fn check_idiv53_call(
        &mut self,
        c: &CallExpression<'_>,
        is_div: bool,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = c.span.start;
        let name = if is_div { "idiv53" } else { "imod53" };
        if c.arguments.len() != 2 {
            self.diags.error(
                "IBX1010",
                span,
                format!("`{name}(a, b)` expects 2 `i53` arguments"),
                "Performs exact-or-trap 53-bit signed integer division/modulo.",
                format!("Call `{name}(a, b)` with two `i53` operands."),
            );
            return err_expr(span);
        }
        let a = self.check_arg(&c.arguments[0], Some(Ty::I53), ctx);
        let b = self.check_arg(&c.arguments[1], Some(Ty::I53), ctx);
        self.expect_type(Ty::I53, a.ty, a.span, name);
        self.expect_type(Ty::I53, b.ty, b.span, name);
        if let Some(br) = a.brand {
            self.expect_brand(None, Some(br), a.ty, a.span, name);
        }
        if let Some(br) = b.brand {
            self.expect_brand(None, Some(br), b.ty, b.span, name);
        }
        Expr::unbranded(
            Ty::I53,
            span,
            ExprKind::IntDiv {
                op: if is_div {
                    IntDivOp::CheckedI53Div
                } else {
                    IntDivOp::CheckedI53Mod
                },
                left: Box::new(a),
                right: Box::new(b),
                unchecked: false,
            },
        )
    }

    /// Check `ValueArray<T>` methods: `push`, `get`, `pop`, `clear` (and guide `set` to statement position).
    pub(crate) fn check_value_array_method(
        &mut self,
        obj: Expr,
        elem: ValueElem,
        method: &str,
        args: &[Argument<'_>],
        span: u32,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        if matches!(method, "push" | "pop" | "clear" | "set")
            && !matches!(
                obj.kind,
                ExprKind::Local(_)
                    | ExprKind::Global(_)
                    | ExprKind::NewValueArray { .. }
                    | ExprKind::Call { .. }
            )
        {
            self.diags.error(
                "IBX1044",
                span,
                format!("Cannot call mutating `.{method}()` on a conditional `ValueArray<T>` expression"),
                "Mutating a `ValueArray<T>` requires an addressable owner or hoisted temporary.",
                "Use `if`/`else` to select the `ValueArray<T>` before calling `.push`/`.pop`/`.clear`/`.set`.",
            );
            return Some(err_expr(span));
        }
        match method {
            "push" => {
                if args.len() != 1 {
                    self.diags.error(
                        "IBX1010",
                        span,
                        "`ValueArray.push` expects exactly 1 argument",
                        "Push appends one POD `Value<T>` struct or discriminated union element.",
                        "Pass a single `Value<T>` struct or union value.",
                    );
                    return Some(err_expr(span));
                }
                let val = self.check_arg(&args[0], Some(elem.ty()), ctx);
                self.expect_type(elem.ty(), val.ty, val.span, "`ValueArray.push`");
                Some(Expr::unbranded(
                    Ty::I32,
                    span,
                    ExprKind::ValueArrayPush {
                        arr: Box::new(obj),
                        value: Box::new(val),
                    },
                ))
            }
            "get" => {
                if args.len() != 1 {
                    self.diags.error(
                        "IBX1010",
                        span,
                        "`ValueArray.get(i)` expects exactly 1 integer index argument",
                        "Reads element `i` by value with bounds checking.",
                        "Call `arr.get(i)` or `arr[i]`.",
                    );
                    return Some(err_expr(span));
                }
                let Some(idx_ast) = args[0].as_expression() else {
                    self.diags.error("IBX1010", span, "Spread arguments are not supported in `ValueArray.get`", "Pass a single integer index.", "Call `arr.get(i)`.");
                    return Some(err_expr(span));
                };
                let idx = self.check_index_expr(idx_ast, ctx);
                Some(Expr::unbranded(
                    elem.ty(),
                    span,
                    ExprKind::IndexGet {
                        buf: Box::new(obj),
                        index: Box::new(idx),
                        unchecked: false,
                    },
                ))
            }
            "pop" => {
                if !args.is_empty() {
                    self.diags.error(
                        "IBX1010",
                        span,
                        "`ValueArray.pop()` expects 0 arguments",
                        "Removes and returns the last POD element (traps bounds on empty array).",
                        "Call `arr.pop()`.",
                    );
                    return Some(err_expr(span));
                }
                Some(Expr::unbranded(
                    elem.ty(),
                    span,
                    ExprKind::ValueArrayPop { arr: Box::new(obj) },
                ))
            }
            "clear" => {
                if !args.is_empty() {
                    self.diags.error(
                        "IBX1010",
                        span,
                        "`ValueArray.clear()` expects 0 arguments",
                        "Resets length to 0 in O(1) without freeing capacity.",
                        "Call `arr.clear()`.",
                    );
                    return Some(err_expr(span));
                }
                Some(Expr::unbranded(
                    Ty::Void,
                    span,
                    ExprKind::ValueArrayClear { arr: Box::new(obj) },
                ))
            }
            "set" => {
                self.diags.error(
                    "IBX1005",
                    span,
                    "`ValueArray.set(i, v)` returns `void` and must be used as a standalone statement",
                    "Mutations cannot be nested inside value expressions.",
                    "Write `arr.set(i, v);` as its own statement.",
                );
                Some(err_expr(span))
            }
            _ => None,
        }
    }

    /// Lower statement-position `va.set(i, v);` into `Stmt::IndexAssign`.
    pub(crate) fn try_check_va_set_stmt(
        &mut self,
        expr: &Expression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let Expression::CallExpression(c) = expr else {
            return false;
        };
        let Expression::StaticMemberExpression(m) = &c.callee else {
            return false;
        };
        if m.property.name != "set" {
            return false;
        }
        // Only intercept when receiver resolves to `Ty::ValueArray(_)`.
        let is_va = if let Expression::Identifier(id) = &m.object
            && let Some(sym) = self.interner.get(id.name.as_str())
            && let Some((_, ty, _)) = self.lookup_binding(sym, ctx)
        {
            matches!(ty, Ty::ValueArray(_))
        } else {
            false
        };
        if !is_va {
            return false;
        }
        let span = c.span.start;
        let obj = self.check_expr(&m.object, None, ctx);
        let Ty::ValueArray(elem) = obj.ty else {
            return false;
        };
        if c.arguments.len() != 2 {
            self.diags.error(
                "IBX1010",
                span,
                "`ValueArray.set(i, v)` expects exactly 2 arguments",
                "Assigns element `v` at index `i` with bounds checking.",
                "Call `arr.set(i, value);`.",
            );
            return true;
        }
        let Some(idx_ast) = c.arguments[0].as_expression() else {
            self.diags.error("IBX1010", span, "Spread arguments are not supported in `ValueArray.set`", "Pass `(index, value)`.", "Call `arr.set(i, value);`.");
            return true;
        };
        let idx = self.check_index_expr(idx_ast, ctx);
        let val = self.check_arg(&c.arguments[1], Some(elem.ty()), ctx);
        self.expect_type(elem.ty(), val.ty, val.span, "`ValueArray.set` value");
        out.push(Stmt::IndexAssign {
            buf: obj,
            index: idx,
            value: val,
            unchecked: false,
            span,
        });
        true
    }

    /// Check `.slice(start, end)` and `.subarray(start, end?)` on byte sources (`Bytes`, `StrSlice`, `Uint8Array`).
    pub(crate) fn check_bytes_slice_method(
        &mut self,
        obj: Expr,
        method: &str,
        args: &[Argument<'_>],
        span: u32,
        ctx: &mut FnCtx,
    ) -> Expr {
        let allow_one = method == "subarray";
        if (allow_one && (args.is_empty() || args.len() > 2)) || (!allow_one && args.len() != 2) {
            self.diags.error(
                "IBX1010",
                span,
                if allow_one {
                    "`.subarray(start, end?)` expects 1 or 2 integer arguments"
                } else {
                    "`.slice(start, end)` expects 2 integer arguments"
                },
                "Returns a bounds-checked zero-copy byte slice `[start..end)` (negative bounds trap).",
                if allow_one {
                    "Call `buf.subarray(start)` or `buf.subarray(start, end)`."
                } else {
                    "Call `buf.slice(start, end)`."
                },
            );
            return err_expr(span);
        }
        let start = self.check_arg(&args[0], Some(Ty::I32), ctx);
        let start_label = if allow_one { "`.subarray` start" } else { "`.slice` start" };
        let end_label = if allow_one { "`.subarray` end" } else { "`.slice` end" };
        if !start.ty.is_index_int() && start.ty != Ty::Error {
            self.expect_type(Ty::I32, start.ty, start.span, start_label);
        }
        let end = if let Some(arg1) = args.get(1) {
            let e = self.check_arg(arg1, Some(Ty::I32), ctx);
            if !e.ty.is_index_int() && e.ty != Ty::Error {
                self.expect_type(Ty::I32, e.ty, e.span, end_label);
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
            Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::LengthGet {
                    buf: Box::new(obj.clone()),
                },
            )
        };
        Expr::unbranded(
            Ty::StrSlice,
            span,
            ExprKind::StrSlice {
                base: Box::new(obj),
                start: Box::new(start),
                end: Box::new(end),
                unchecked: false,
            },
        )
    }

    /// Public-crate helper to detect whether `ty` mentions any name in `names`.
    pub(crate) fn ts_type_mentions_unresolved_pub(
        ty: &TSType<'_>,
        names: &rustc_hash::FxHashSet<String>,
    ) -> bool {
        if names.is_empty() {
            return false;
        }
        ts_type_mentions_unresolved(ty, names)
    }

    /// Resolve type aliases order-independently (fixpoint over forward alias references).
    pub(crate) fn resolve_pending_aliases<'a>(&mut self, pending_aliases: Vec<(SymId, &'a TSType<'a>, u32)>) {
        let mut remaining = pending_aliases;
        while !remaining.is_empty() {
            let unresolved: rustc_hash::FxHashSet<String> = remaining
                .iter()
                .map(|(s, _, _)| self.interner.resolve(*s).to_owned())
                .collect();
            let mut next = Vec::new();
            let mut progressed = false;
            for (sym, ts_ty, alias_span) in remaining {
                if ts_type_mentions_unresolved(ts_ty, &unresolved) {
                    next.push((sym, ts_ty, alias_span));
                    continue;
                }
                progressed = true;
                self.resolve_one_alias(sym, ts_ty, alias_span);
            }
            remaining = next;
            if !progressed {
                // Compute exact cycle membership via DFS so self-cycles (`type A = A;`) emit IBX1007
                // while downstream non-cycle dependents (`type C = A;`) are not falsely blamed.
                let names: Vec<String> = remaining
                    .iter()
                    .map(|(s, _, _)| self.interner.resolve(*s).to_owned())
                    .collect();
                let mut edges: Vec<Vec<usize>> = vec![Vec::new(); remaining.len()];
                for (i, (_, ts_ty, _)) in remaining.iter().enumerate() {
                    for (j, name_j) in names.iter().enumerate() {
                        let mut one = rustc_hash::FxHashSet::default();
                        one.insert(name_j.clone());
                        if ts_type_mentions_unresolved(ts_ty, &one) {
                            edges[i].push(j);
                        }
                    }
                }
                let mut in_cycle = vec![false; remaining.len()];
                for start in 0..remaining.len() {
                    let mut stack = edges[start].clone();
                    let mut seen = vec![false; remaining.len()];
                    while let Some(u) = stack.pop() {
                        if u == start {
                            in_cycle[start] = true;
                            break;
                        }
                        if !seen[u] {
                            seen[u] = true;
                            stack.extend_from_slice(&edges[u]);
                        }
                    }
                }
                for (i, (sym, _ts_ty, alias_span)) in remaining.into_iter().enumerate() {
                    if in_cycle[i] {
                        let aname = &names[i];
                        self.diags.error(
                            "IBX1007",
                            alias_span,
                            format!("Cyclic type alias definition involving `{aname}`"),
                            "Type aliases in Ibex TS must be acyclic so scalar, brand, and range resolution terminates.",
                            format!("Break the cycle in `type {aname} = ...`."),
                        );
                    }
                    self.type_aliases.insert(sym, Ty::Error);
                }
                break;
            }
        }
    }

    fn resolve_one_alias(&mut self, sym: SymId, ts_ty: &TSType<'_>, alias_span: u32) {
        let resolved = self.resolve_type(ts_ty);
        if let Some(explicit_mode) = self.extract_explicit_param_mode(ts_ty) {
            self.type_alias_modes.insert(sym, explicit_mode);
        }
        let range = self.extract_type_range(ts_ty);
        if let Some(r) = range {
            self.type_alias_ranges.insert(sym, r);
        }
        if let Some(brand) = self.extract_type_brand(ts_ty) {
            self.type_alias_brands.insert(sym, brand);
            if resolved != Ty::Error {
                let aname = self.interner.resolve(sym).to_owned();
                let direct = is_direct_brand_type(ts_ty);
                self.register_brand_def(brand, Some(&aname), direct, resolved, range, alias_span);
            }
        }
        self.type_aliases.insert(sym, resolved);
    }

    /// Recursively verify `return` ownership for `ValueArray<T>` values (rejects borrowed
    /// parameters and globals even inside nested `Ternary` expressions).
    pub(crate) fn check_va_return_ownership(&mut self, e: &Expr, span: u32, ctx: &FnCtx) {
        if !matches!(e.ty, Ty::ValueArray(_)) {
            return;
        }
        match &e.kind {
            ExprKind::Local(l) => {
                if ctx.locals[l.0 as usize].is_param {
                    self.diags.error(
                        "IBX1044",
                        span,
                        "Cannot return a borrowed `ValueArray<T>` parameter",
                        "Returning a `ValueArray<T>` parameter would create two C11 owners for the same heap allocation.",
                        "Mutate the caller's `ValueArray<T>` parameter in place and return `void` or a scalar.",
                    );
                }
            }
            ExprKind::Global(_) => {
                self.diags.error(
                    "IBX1044",
                    span,
                    "Cannot return a global `ValueArray<T>`",
                    "Returning a global `ValueArray<T>` would alias ownership between the caller and global state.",
                    "Return a newly allocated `ValueArray<T>` or scalar instead.",
                );
            }
            ExprKind::Ternary {
                then_expr,
                else_expr,
                ..
            } => {
                self.check_va_return_ownership(then_expr, span, ctx);
                self.check_va_return_ownership(else_expr, span, ctx);
            }
            ExprKind::NewValueArray { .. } | ExprKind::Call { .. } => {}
            _ => {
                self.diags.error(
                    "IBX1044",
                    span,
                    "Cannot return a non-owned `ValueArray<T>` expression",
                    "`ValueArray<T>` returns must transfer unique heap ownership.",
                    "Return an owned local `ValueArray<T>` or a fresh `new ValueArray<T>(...)` / factory call.",
                );
            }
        }
    }

    /// Reject reassigning a borrowed `ValueArray<T>` parameter or aliasing a `ValueArray<T>` via `=`.
    pub(crate) fn check_va_assign_ownership(
        &mut self,
        lid: LocalId,
        lhs_ty: Ty,
        value: &Expr,
        span: u32,
        ctx: &FnCtx,
    ) {
        if !matches!(lhs_ty, Ty::ValueArray(_)) {
            return;
        }
        if ctx.locals[lid.0 as usize].is_param {
            self.diags.error(
                "IBX1044",
                span,
                "Cannot reassign a borrowed `ValueArray<T>` parameter",
                "Rebinding a `ValueArray<T>` parameter would overwrite the caller's owned buffer pointer.",
                "Mutate the parameter in place with `.clear()` / `.push(...)` instead.",
            );
            return;
        }
        if !va_expr_is_fresh_owned(value) {
            self.diags.error(
                "IBX1044",
                span,
                "`ValueArray<T>` cannot be aliased via assignment",
                "Assigning an existing `ValueArray<T>` to another variable would create two C11 owners.",
                "Assign a fresh `new ValueArray<T>(...)` or factory call result instead.",
            );
        }
    }

    /// Reject non-addressable conditional `ValueArray<T>` expressions passed to `ValueArray<T>` parameters.
    pub(crate) fn check_va_call_arg(&mut self, expected_ty: Ty, arg: &Expr) {
        if matches!(expected_ty, Ty::ValueArray(_))
            && matches!(arg.kind, ExprKind::Ternary { .. })
        {
            self.diags.error(
                "IBX1044",
                arg.span,
                "Cannot pass a conditional `ValueArray<T>` expression by reference",
                "C11 passes `ValueArray<T>` parameters by pointer (`IbxVA_* *`), which requires a single addressable owner.",
                "Use an `if`/`else` statement to pass each `ValueArray<T>` directly.",
            );
        }
    }
}

/// True when `e` produces a freshly owned `ValueArray<T>` on every control-flow arm.
pub(crate) fn va_expr_is_fresh_owned(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::NewValueArray { .. } | ExprKind::Call { .. } => true,
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => va_expr_is_fresh_owned(then_expr) && va_expr_is_fresh_owned(else_expr),
        _ => false,
    }
}
