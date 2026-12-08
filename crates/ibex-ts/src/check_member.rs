//! Object literals, struct field resolution, member access, and indexing (split from `check_call.rs`).

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx, extract_const_i32_expr};
use crate::check_expr::err_expr;
use crate::ir::*;
use crate::types::*;

impl Checker {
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
                    |fidx, fty| Expr::branded(
                        fty,
                        sp_span,
                        ExprKind::SlabAtField {
                            slab: Box::new(cursor.slab.clone()),
                            struct_id: sid,
                            index: Box::new(cursor.index.clone()),
                            field_idx: fidx,
                            unchecked: false,
                            range: sfields.get(fidx).and_then(|f| f.range),
                        },
                        sfields.get(fidx).and_then(|f| f.brand),
                    ),
                );
                let eval_order = compute_eval_order(self.types.struct_def(sid), &props);
                return Expr {
                    ty: Ty::Struct(sid),
                    span,
                    brand: None,
                    kind: ExprKind::StructLit {
                        struct_id: sid,
                        fields,
                        eval_order,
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
            let sfields = self.types.struct_def(sid).fields.clone();
            let fields = self.check_struct_fields_with_spread(sid, &props, span, ctx, |fidx, fty| {
                Expr::branded(
                    fty,
                    sp_span,
                    ExprKind::FieldGet {
                        base: Box::new(base.clone()),
                        struct_id: sid,
                        field_idx: fidx,
                    },
                    sfields.get(fidx).and_then(|f| f.brand),
                )
            });
            let eval_order = compute_eval_order(self.types.struct_def(sid), &props);
            return Expr {
                ty: Ty::Struct(sid),
                span,
                brand: None,
                kind: ExprKind::StructLit {
                    struct_id: sid,
                    fields,
                    eval_order,
                },
            };
        }

        match expected {
            Some(Ty::Struct(sid)) => {
                if self.types.struct_def(sid).is_skolem {
                    self.diags.error(
                        "IBX1005",
                        span,
                        format!(
                            "Cannot construct object literal of opaque generic type parameter `{}`",
                            self.types.struct_def(sid).name
                        ),
                        "Generic functions in Ibex TS are strictly parametric and cannot construct values of an opaque type parameter `T`.",
                        "Pass a value of type `T` as a parameter or callback result.",
                    );
                    return err_expr(span);
                }
                let fields = self.check_struct_fields_lit(sid, &props, None, span, ctx);
                let eval_order = compute_eval_order(self.types.struct_def(sid), &props);
                Expr {
                    ty: Ty::Struct(sid),
                    span,
                    brand: None,
                    kind: ExprKind::StructLit {
                        struct_id: sid,
                        fields,
                        eval_order,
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
                let eval_order = compute_eval_order(self.types.struct_def(arm_sid), &props);
                Expr {
                    ty: Ty::Union(uid),
                    span,
                    brand: None,
                    kind: ExprKind::UnionLit {
                        union_id: uid,
                        arm_tag: tag,
                        struct_id: arm_sid,
                        fields,
                        eval_order,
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
                        brand: None,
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

        // Fold `Token.Ident` from an erasable `as const` constant namespace directly to `LitI32` (`LLP 0020.009 M1.4`).
        if let Expression::Identifier(id) = &m.object
            && let Some(ns_sym) = self.interner.get(id.name.as_str())
            && ctx.lookup(ns_sym).is_none()
            && let Some(ns) = self.const_namespaces.get(&ns_sym)
        {
            if let Some(psym) = self.interner.get(prop)
                && let Some(&val) = ns.members.get(&psym)
            {
                return Expr::unbranded(Ty::I32, span, ExprKind::LitI32(val));
            }
            self.diags.error(
                "IBX1009",
                span,
                format!("Unknown member `{prop}` on `as const` namespace `{}`", id.name),
                "Constant namespaces are closed compile-time integer tables.",
                "Check the member name declared in the `as const` object literal.",
            );
            return err_expr(span);
        }

        // Resolve compile-time SROA `ViewBundle<T>` field access (`st.pool` or `st.sub.keys`, `LLP 0020.021 §2.3`).
        if let Some(bundle_expr) = self.try_resolve_bundle_member_expr(m, ctx) {
            return bundle_expr;
        }

        // Recognize zero-copy `row.field` on bindable `SlabView` row cursor (`const row = slab.at(i)` / `slab[i]`)!
        if let Expression::Identifier(id) = &m.object
            && let Some(sym) = self.interner.get(id.name.as_str())
            && let Some(cursor) = ctx.lookup_slab_cursor(sym).cloned()
        {
            let fsym = self.interner.intern(prop);
            let Some((fidx, fty, frange, fbrand)) = self
                .types
                .struct_def(cursor.struct_id)
                .find_field(fsym)
                .map(|(i, f)| (i, f.ty, f.range, f.brand))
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
            return Expr::branded(
                fty,
                span,
                ExprKind::SlabAtField {
                    slab: Box::new(cursor.slab),
                    struct_id: cursor.struct_id,
                    index: Box::new(cursor.index),
                    field_idx: fidx,
                    unchecked: false,
                    range: frange,
                },
                fbrand,
            );
        }

        // Recognize zero-copy `StructView<Row>` members (`view.length`, `view.byteLength`, `view.stride`, `view[i].field`).
        if let Some(sv_expr) = self.try_check_struct_view_member(m, ctx) {
            return sv_expr;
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
            return Expr::branded(
                fty,
                span,
                ExprKind::SlabAtField {
                    slab: Box::new(slab),
                    struct_id: sid,
                    index: Box::new(idx),
                    field_idx: fidx,
                    unchecked: false,
                    range: frange,
                },
                fbrand,
            );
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
                        return Expr::branded(
                            fty,
                            span,
                            ExprKind::SlabAtField {
                                slab: Box::new(slab),
                                struct_id: sid,
                                index: Box::new(idx),
                                field_idx: fidx,
                                unchecked: false,
                                range: frange,
                            },
                            fbrand,
                        );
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
                        brand: None,
                        kind: ExprKind::LitF64(v),
                    };
                }
            }

        let base = self.check_expr(&m.object, None, ctx);
        if prop == "length" && (base.ty.is_buffer() || matches!(base.ty, Ty::FixedArray(_, _))) {
            return Expr::unbranded(Ty::I32, span, ExprKind::LengthGet { buf: Box::new(base) });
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
                    Expr::branded(
                        fty,
                        span,
                        ExprKind::FieldGet {
                            base: Box::new(base),
                            struct_id: sid,
                            field_idx: fidx,
                        },
                        fbrand,
                    )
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
                    return Expr::unbranded(
                        Ty::I32,
                        span,
                        ExprKind::UnionTag {
                            base: Box::new(base),
                            union_id: uid,
                        },
                    );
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
                                return Expr::branded(
                                    fty,
                                    span,
                                    ExprKind::UnionFieldGet {
                                        base: Box::new(base),
                                        union_id: uid,
                                        arm_tag: tag,
                                        struct_id: arm_sid,
                                        field_idx: fidx,
                                    },
                                    fbrand,
                                );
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
        if let Some(err) = self.try_reject_bare_struct_view_index(m, ctx) {
            return err;
        }
        let span = m.span.start;
        let buf = self.check_expr(&m.object, None, ctx);
        let elem_ty = match buf.ty {
            Ty::TypedArray(k) => k.elem_ty(),
            Ty::ValueArray(elem) => elem.ty(),
            Ty::FixedArray(fid, _) => self.types.fixed_array_def(fid).elem,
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
            brand: None,
            kind: ExprKind::IndexGet {
                buf: Box::new(buf),
                index: Box::new(index),
                unchecked: false,
            },
        }
    }

    pub(crate) fn check_index_expr(&mut self, expr: &Expression<'_>, ctx: &mut FnCtx) -> Expr {
        let idx = self.check_expr(expr, Some(Ty::I32), ctx);
        if !idx.ty.is_index_int() && idx.ty != Ty::Error {
            self.diags.error(
                if idx.ty.is_int64() { "IBX1092" } else { "IBX1003" },
                idx.span,
                format!("Buffer index must be `i32`, `u32`, or `i53`, found `{}`", idx.ty.display(&self.types)),
                "64-bit `i64`/`u64` and floating-point values cannot directly index TypedArrays or Views.",
                "Annotate the index variable as `i32` or convert explicitly with `i32(idx)`.",
            );
        }
        idx
    }

    pub(crate) fn check_arg(&mut self, arg: &Argument<'_>, expected: Option<Ty>, ctx: &mut FnCtx) -> Expr {
        match arg.as_expression() {
            Some(e) => {
                let prev = self.in_fn_call_arg;
                self.in_fn_call_arg = matches!(expected, Some(Ty::Fn(_)));
                let res = self.check_expr(e, expected, ctx);
                self.in_fn_call_arg = prev;
                res
            }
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

/// Compute source evaluation order of struct fields when written out of canonical layout order (`LLP 0020.009 M1.2`).
/// Returns an empty `Vec` when source order matches canonical `0..fields.len()` order.
fn compute_eval_order(
    sdef: &StructDef,
    props: &[(SymId, String, &Expression<'_>, u32)],
) -> Vec<usize> {
    let mut order = Vec::with_capacity(sdef.fields.len());
    for (i, f) in sdef.fields.iter().enumerate() {
        if !props.iter().any(|(s, _, _, _)| *s == f.sym) {
            order.push(i);
        }
    }
    for (psym, _, _, _) in props {
        if let Some((fidx, _)) = sdef.find_field(*psym) {
            if let Some(pos) = order.iter().position(|&x| x == fidx) {
                order.remove(pos);
            }
            order.push(fidx);
        }
    }
    if order.len() == sdef.fields.len() && order.iter().enumerate().all(|(i, &x)| i == x) {
        Vec::new()
    } else {
        order
    }
}
