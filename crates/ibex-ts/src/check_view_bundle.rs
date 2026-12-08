//! `ViewBundle<T>` (compile-time SROA disjoint buffer bundles) & Typed Zero-TBAA `BumpArena`
//! frontend checking and lowering (`LLP 0020.021`).
//!
//! - `ViewBundle<T>` flattens non-escaping readonly buffer bundles directly into constituent
//!   buffer parameters and direct-local bindings (zero alias copy locals -> zero spurious `IBX2010`),
//!   preserving exact `ParamMode` and recording `Function::bundle_params` metadata for C11/Rust/
//!   JS/Wasm/Seam/spec-lock wrappers.
//! - Typed `BumpArena` (`openU8Arena`, `openI32Arena`, `openU32Arena`, `openF64Arena`, `arenaAlloc`)
//!   carves strictly disjoint, zero-filled `InOut` typed slices from a single caller-owned buffer
//!   with zero C11 TBAA punning, zero runtime alignment traps, and pre+post parent exclusivity (`IBX1162`).
//!
//! @ref LLP 0020.021#2-pillar-1--viewbundlet-compile-time-sroa-disjoint-buffer-bundles
//! @ref LLP 0020.021#3-pillar-2--typed-zero-tbaa-bumparena-panel-settled-redesign

use oxc_ast::ast::*;
use oxc_span::GetSpan;
use rustc_hash::FxHashMap as HashMap;

use crate::check::{Checker, FnCtx, FnSig};
use crate::check_expr::err_expr;
use crate::ir::*;
use crate::types::*;

/// Maximum flattened buffer views permitted in a single `ViewBundle<T>` (`LLP 0020.021 §2.2`).
pub(crate) const MAX_VIEW_BUNDLE_FIELDS: usize = 32;
/// Maximum `ViewBundle` nesting depth (`LLP 0020.021 §2.2`).
pub(crate) const MAX_VIEW_BUNDLE_DEPTH: usize = 2;

/// One flattened leaf field inside a `ViewBundle<T>` definition.
#[derive(Clone, Debug)]
pub(crate) struct ViewBundleLeaf {
    pub path: Vec<String>,
    pub path_syms: Vec<SymId>,
    pub ty: Ty,
    pub mode: ParamMode,
    pub is_readonly: bool,
}

/// Tree shape of a `ViewBundle<T>` so nested `st.sub.field` accesses resolve cleanly.
#[derive(Clone, Debug)]
pub(crate) enum ViewBundleEntry {
    Leaf(usize),
    Nested {
        bundle_sym: SymId,
        start: usize,
        len: usize,
    },
}

/// Registered `type MyBundle = ViewBundle<{ ... }>` definition.
#[derive(Clone, Debug)]
pub(crate) struct ViewBundleDef {
    pub name: String,
    pub sym: SymId,
    pub leaves: Vec<ViewBundleLeaf>,
    pub top_fields: Vec<(String, SymId, ViewBundleEntry)>,
}

/// Compile-time local binding for a `ViewBundle<T>` parameter or `const b: MyBundle = { ... }`.
#[derive(Clone, Debug)]
pub(crate) struct LocalBundleBinding {
    pub bundle_sym: SymId,
    /// One `LocalId` per leaf in `ViewBundleDef::leaves` (direct-local: never copies writable params!).
    pub leaf_lids: Vec<LocalId>,
}

/// Logical parameter entry on `FnSig` so call sites accept bundle identifiers or object literals.
#[derive(Clone, Debug)]
pub(crate) enum LogicalParam {
    Single(usize),
    Bundle {
        name: String,
        bundle_sym: SymId,
        flat_start: usize,
        flat_len: usize,
    },
}

impl FnCtx {
    pub(crate) fn lookup_bundle(&self, sym: SymId) -> Option<&LocalBundleBinding> {
        for depth in (0..self.bundle_locals.len()).rev() {
            if let Some(b) = self.bundle_locals[depth].get(&sym) {
                return Some(b);
            }
            if self.scopes.get(depth).is_some_and(|s| s.contains_key(&sym))
                || self.arenas.get(depth).is_some_and(|s| s.contains_key(&sym))
                || self
                    .struct_views
                    .get(depth)
                    .is_some_and(|s| s.contains_key(&sym))
            {
                return None;
            }
        }
        None
    }
}

/// Return the inner object literal members if `ty` is `ViewBundle<{ ... }>`.
pub(crate) fn unwrap_view_bundle_literal<'a>(ty: &'a TSType<'a>) -> Option<&'a [TSSignature<'a>]> {
    let TSType::TSTypeReference(tr) = ty else {
        return None;
    };
    let TSTypeName::IdentifierReference(id) = &tr.type_name else {
        return None;
    };
    if id.name != "ViewBundle" {
        return None;
    }
    let params = tr.type_arguments.as_ref()?;
    if params.params.len() != 1 {
        return None;
    }
    if let TSType::TSTypeLiteral(lit) = &params.params[0] {
        Some(&lit.members)
    } else {
        None
    }
}

/// If `ty` names a registered `ViewBundle<T>` type alias, return its `SymId`.
pub(crate) fn named_view_bundle_sym(checker: &Checker, ty: &TSType<'_>) -> Option<SymId> {
    let TSType::TSTypeReference(tr) = ty else {
        return None;
    };
    let TSTypeName::IdentifierReference(id) = &tr.type_name else {
        return None;
    };
    if tr.type_arguments.is_some() {
        return None;
    }
    let sym = checker.interner.get(id.name.as_str())?;
    checker.view_bundles.contains_key(&sym).then_some(sym)
}

impl Checker {
    /// Resolve pending `type X = ViewBundle<{ ... }>` declarations (supports nesting up to depth 2).
    pub(crate) fn resolve_pending_view_bundles(
        &mut self,
        pending: &[(SymId, String, &[TSSignature<'_>], u32)],
    ) {
        // Multi-pass so nested bundles referencing later-declared bundles resolve cleanly.
        let mut resolved_order: Vec<SymId> = Vec::new();
        for pass in 0..=MAX_VIEW_BUNDLE_DEPTH {
            let mut progress = false;
            for &(sym, ref name, members, span) in pending {
                if self.view_bundles.contains_key(&sym) {
                    continue;
                }
                let final_pass = pass == MAX_VIEW_BUNDLE_DEPTH;
                if let Some(def) = self.try_build_view_bundle_def(sym, name, members, span, 0, final_pass) {
                    self.view_bundles.insert(sym, def);
                    resolved_order.push(sym);
                    progress = true;
                }
            }
            if !progress {
                if pass < MAX_VIEW_BUNDLE_DEPTH {
                    // Diagnose any unresolved cyclic or invalid ViewBundle definitions immediately!
                    for &(sym, ref name, members, span) in pending {
                        if self.view_bundles.contains_key(&sym) {
                            continue;
                        }
                        if let Some(def) =
                            self.try_build_view_bundle_def(sym, name, members, span, 0, true)
                        {
                            self.view_bundles.insert(sym, def);
                            resolved_order.push(sym);
                        }
                    }
                }
                break;
            }
        }
        let _ = resolved_order;
    }

    fn try_build_view_bundle_def(
        &mut self,
        sym: SymId,
        name: &str,
        members: &[TSSignature<'_>],
        span: u32,
        depth: usize,
        report_unresolved: bool,
    ) -> Option<ViewBundleDef> {
        // Pre-scan for unresolved sibling ViewBundle references so we defer cleanly BEFORE
        // emitting structural diagnostics (ensuring every structural check runs unconditionally
        // once sibling references are resolved or on the final diagnostic pass!).
        if !report_unresolved {
            for m in members {
                if let TSSignature::TSPropertySignature(prop) = m
                    && let Some(ann) = &prop.type_annotation
                    && let TSType::TSTypeReference(tr) = &ann.type_annotation
                    && tr.type_arguments.is_none()
                    && let TSTypeName::IdentifierReference(rid) = &tr.type_name
                {
                    let rsym = self.interner.intern(rid.name.as_str());
                    if self.pending_view_bundle_syms.contains(&rsym)
                        && !self.view_bundles.contains_key(&rsym)
                    {
                        return None;
                    }
                }
            }
        }

        let mut leaves: Vec<ViewBundleLeaf> = Vec::new();
        let mut top_fields: Vec<(String, SymId, ViewBundleEntry)> = Vec::new();
        let mut seen_names: rustc_hash::FxHashSet<SymId> = rustc_hash::FxHashSet::default();

        for m in members {
            let TSSignature::TSPropertySignature(prop) = m else {
                self.diags.error(
                    "IBX1160",
                    m.span().start,
                    format!("`ViewBundle` `{name}` may only contain `readonly` property fields"),
                    "Bundles group disjoint caller-owned buffer views with no methods or index signatures (`LLP 0020.021 §2.2`).",
                    "Declare each view as `readonly fieldName: InOut<Int32Array>;`.",
                );
                continue;
            };
            let PropertyKey::StaticIdentifier(id) = &prop.key else {
                self.diags.error(
                    "IBX1160",
                    prop.span.start,
                    "`ViewBundle` field keys must be plain identifiers",
                    "Computed or numeric property keys are not supported in `ViewBundle<T>`.",
                    "Use a plain identifier field name.",
                );
                continue;
            };
            let fname = id.name.to_string();
            let fsym = self.interner.intern(&fname);
            if !seen_names.insert(fsym) {
                self.diags.error(
                    "IBX1160",
                    prop.span.start,
                    format!("Duplicate field `{fname}` in `ViewBundle` `{name}`"),
                    "Every view field in a `ViewBundle` must have a distinct name.",
                    "Remove or rename the duplicate field.",
                );
                continue;
            }
            if !prop.readonly {
                self.diags.error(
                    "IBX1160",
                    prop.span.start,
                    format!("Field `{fname}` in `ViewBundle` `{name}` must be marked `readonly`"),
                    "`ViewBundle` field references cannot be reassigned inside kernels (`LLP 0020.021 §2.2`).",
                    format!("Write `readonly {fname}: ...;`."),
                );
            }
            let Some(ann) = &prop.type_annotation else {
                self.diags.error(
                    "IBX1002",
                    prop.span.start,
                    format!("Field `{fname}` in `ViewBundle` `{name}` is missing a type annotation"),
                    "Every `ViewBundle` field requires an explicit buffer view type.",
                    format!("Annotate `readonly {fname}: InOut<Int32Array>;`."),
                );
                continue;
            };

            // Check if this field references another `ViewBundle` (nesting up to depth 2).
            if let Some(sub_sym) = named_view_bundle_sym(self, &ann.type_annotation) {
                let sub = self.view_bundles[&sub_sym].clone();
                let sub_depth = sub.leaves.iter().map(|l| l.path.len()).max().unwrap_or(1);
                if depth + 1 + sub_depth > MAX_VIEW_BUNDLE_DEPTH {
                    self.diags.error(
                        "IBX1160",
                        prop.span.start,
                        format!("`ViewBundle` `{name}.{fname}` exceeds maximum nesting depth ({MAX_VIEW_BUNDLE_DEPTH})"),
                        "Bundle nesting is capped at depth 2 to keep FFI and SROA layouts flat (`LLP 0020.021 §2.2`).",
                        "Flatten nested bundles to at most 2 levels.",
                    );
                    continue;
                }
                let start = leaves.len();
                for leaf in &sub.leaves {
                    let mut path = vec![fname.clone()];
                    path.extend(leaf.path.iter().cloned());
                    let mut path_syms = vec![fsym];
                    path_syms.extend(leaf.path_syms.iter().copied());
                    leaves.push(ViewBundleLeaf {
                        path,
                        path_syms,
                        ty: leaf.ty,
                        mode: leaf.mode,
                        is_readonly: leaf.is_readonly,
                    });
                }
                top_fields.push((
                    fname,
                    fsym,
                    ViewBundleEntry::Nested {
                        bundle_sym: sub_sym,
                        start,
                        len: sub.leaves.len(),
                    },
                ));
                continue;
            }
            // Cyclic / unresolved sibling ViewBundle reference on the final pass!
            if let TSType::TSTypeReference(tr) = &ann.type_annotation
                && tr.type_arguments.is_none()
                && let TSTypeName::IdentifierReference(rid) = &tr.type_name
            {
                let rsym = self.interner.intern(rid.name.as_str());
                if self.pending_view_bundle_syms.contains(&rsym)
                    && !self.view_bundles.contains_key(&rsym)
                {
                    self.diags.error(
                        "IBX1160",
                        prop.span.start,
                        format!(
                            "Cyclic or unresolvable nested `ViewBundle` reference `{}` in `{name}.{fname}`",
                            rid.name
                        ),
                        "`ViewBundle<T>` nesting must be acyclic and at most depth 2 (`LLP 0020.021 §2.2`).",
                        "Break the cycle between `ViewBundle` definitions.",
                    );
                    continue;
                }
            }

            let fty = self.resolve_type(&ann.type_annotation);
            let fmode = self.resolve_param_mode(&ann.type_annotation, fty);
            let valid_view = matches!(
                fty,
                Ty::TypedArray(_) | Ty::StrSlice | Ty::BytesView | Ty::SlabView(_)
            );
            if !valid_view && fty != Ty::Error {
                self.diags.error(
                    "IBX1160",
                    prop.span.start,
                    format!(
                        "Field `{fname}` in `ViewBundle` `{name}` has unsupported type `{}`",
                        fty.display(&self.types)
                    ),
                    "`ViewBundle<T>` fields may only be `In`/`InOut`/`Out<TypedArray>`, `StrSlice`, `BytesView`, `SlabView<Row>`, or a nested `ViewBundle` (`LLP 0020.021 §2.2`).",
                    "Move scalar fields into a separate `Value<T>` parameter and keep only buffer views in `ViewBundle<T>`.",
                );
                continue;
            }
            if matches!(fty, Ty::SlabView(sid) if self.types.struct_def(sid).is_internal_only) {
                self.diags.error(
                    "IBX1160",
                    prop.span.start,
                    format!("`SlabView` field `{fname}` in `ViewBundle` `{name}` uses an internal-only row struct"),
                    "`ViewBundle` fields must be valid exportable views.",
                    "Use a named flat scalar `Value<Row>` for `SlabView<Row>`.",
                );
                continue;
            }
            let leaf_idx = leaves.len();
            leaves.push(ViewBundleLeaf {
                path: vec![fname.clone()],
                path_syms: vec![fsym],
                ty: fty,
                mode: fmode,
                is_readonly: fmode == ParamMode::In,
            });
            top_fields.push((fname, fsym, ViewBundleEntry::Leaf(leaf_idx)));
        }

        if leaves.is_empty() {
            self.diags.error(
                "IBX1160",
                span,
                format!("`ViewBundle` `{name}` must declare at least one buffer view field"),
                "Empty `ViewBundle` definitions have no views to flatten.",
                "Add at least one `readonly` buffer view field.",
            );
            return None;
        }
        if leaves.len() > MAX_VIEW_BUNDLE_FIELDS {
            self.diags.error(
                "IBX1160",
                span,
                format!(
                    "`ViewBundle` `{name}` has {} flattened views (cap is {MAX_VIEW_BUNDLE_FIELDS})",
                    leaves.len()
                ),
                "Flattened bundle arity is capped at 32 views to bound pairwise overlap checks (`LLP 0020.021 §2.2`).",
                "Split large bundles into cohesive sub-bundles of at most 32 views.",
            );
        }

        Some(ViewBundleDef {
            name: name.to_owned(),
            sym,
            leaves,
            top_fields,
        })
    }

    /// Resolve a `ViewBundle` member chain (`st.pool` or `st.sub.keys`) to its direct `LocalId`.
    pub(crate) fn try_resolve_bundle_member_expr(
        &mut self,
        m: &StaticMemberExpression<'_>,
        ctx: &FnCtx,
    ) -> Option<Expr> {
        let mut chain: Vec<(String, SymId)> = Vec::new();
        let mut cur: &Expression<'_> = &m.object;
        let last_name = m.property.name.to_string();
        let last_sym = self.interner.intern(&last_name);
        chain.push((last_name, last_sym));

        loop {
            match cur {
                Expression::Identifier(id) => {
                    let root_sym = self.interner.get(id.name.as_str())?;
                    let binding = ctx.lookup_bundle(root_sym)?;
                    chain.reverse();
                    return self.resolve_bundle_path(binding, &chain, m.span.start, ctx);
                }
                Expression::StaticMemberExpression(inner) => {
                    let pname = inner.property.name.to_string();
                    let psym = self.interner.intern(&pname);
                    chain.push((pname, psym));
                    cur = &inner.object;
                }
                _ => return None,
            }
        }
    }

    fn resolve_bundle_path(
        &mut self,
        binding: &LocalBundleBinding,
        chain: &[(String, SymId)],
        span: u32,
        ctx: &FnCtx,
    ) -> Option<Expr> {
        let def = self.view_bundles.get(&binding.bundle_sym)?.clone();
        // Exact leaf match against flattened path_syms:
        for (idx, leaf) in def.leaves.iter().enumerate() {
            if leaf.path_syms.len() == chain.len()
                && leaf
                    .path_syms
                    .iter()
                    .zip(chain.iter())
                    .all(|(&a, (_, b))| a == *b)
            {
                let lid = binding.leaf_lids[idx];
                if ctx.arena_owned_bufs.contains(&lid) && !ctx.in_spec {
                    let bname = ctx.local(lid).name.clone();
                    self.diags.error(
                        "IBX1162",
                        span,
                        format!("Buffer `{bname}` is exclusively owned by a `BumpArena` and cannot be accessed directly"),
                        "Direct reads, writes, or subviews on an arena's backing buffer would alias carved arena slices (`LLP 0020.021 §3.3`).",
                        "Access memory strictly through slices returned by `arenaAlloc(...)`.",
                    );
                }
                let ty = ctx.local(lid).ty;
                return Some(Expr::unbranded(ty, span, ExprKind::Local(lid)));
            }
        }
        // Check if `chain` stops at a nested `ViewBundle` (illegal as bare value except in call arg):
        if chain.len() == 1 {
            if let Some((_, _, ViewBundleEntry::Nested { .. })) =
                def.top_fields.iter().find(|(_, s, _)| *s == chain[0].1)
            {
                self.diags.error(
                    "IBX1160",
                    span,
                    format!("Nested `ViewBundle` `{}` cannot be used as a first-class runtime value", chain[0].0),
                    "`ViewBundle<T>` values are non-escaping compile-time groups (`LLP 0020.021 §2.2`).",
                    "Access a leaf buffer field (e.g., `.field`) or pass the nested bundle directly as a call argument.",
                );
                return Some(err_expr(span));
            }
            // Unknown field on bundle -> report clean error instead of falling through to unknown ident!
            self.diags.error(
                "IBX1009",
                span,
                format!("Unknown field `{}` on `ViewBundle` `{}`", chain[0].0, def.name),
                "Every field access on a `ViewBundle<T>` must match a declared `readonly` view field.",
                format!(
                    "Available fields on `{}`: {}.",
                    def.name,
                    def.top_fields
                        .iter()
                        .map(|(n, _, _)| n.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            );
            return Some(err_expr(span));
        }
        None
    }

    /// Resolve a bundle expression (`st`, `st.sub`, or `{ pool: p, keys: k }`) to its flattened
    /// `Vec<Expr>` for a call argument expecting `bundle_sym`.
    pub(crate) fn check_bundle_call_arg(
        &mut self,
        bundle_sym: SymId,
        arg: &Argument<'_>,
        ctx: &mut FnCtx,
    ) -> Vec<Expr> {
        let def = self.view_bundles[&bundle_sym].clone();
        let Some(expr_ast) = arg.as_expression() else {
            self.diags.error(
                "IBX1160",
                arg.span().start,
                "Spread arguments are not supported for `ViewBundle<T>` parameters",
                "Pass a `ViewBundle` identifier or an explicit object literal `{ field: buf, ... }`.",
                "Pass the bundle directly without `...`.",
            );
            return def
                .leaves
                .iter()
                .map(|_| err_expr(arg.span().start))
                .collect();
        };

        // Case 1: Identifier referencing an in-scope `ViewBundle` local/param.
        if let Expression::Identifier(id) = expr_ast
            && let Some(sym) = self.interner.get(id.name.as_str())
            && let Some(binding) = ctx.lookup_bundle(sym).cloned()
        {
            return self.expand_bundle_binding_to_exprs(&def, &binding, id.span.start, ctx);
        }

        // Case 2: Nested bundle path `outer.sub`.
        if let Expression::StaticMemberExpression(m) = expr_ast
            && let Expression::Identifier(root_id) = &m.object
            && let Some(root_sym) = self.interner.get(root_id.name.as_str())
            && let Some(binding) = ctx.lookup_bundle(root_sym).cloned()
            && let Some(outer_def) = self.view_bundles.get(&binding.bundle_sym).cloned()
        {
            let prop_sym = self.interner.intern(m.property.name.as_str());
            if let Some((_, _, ViewBundleEntry::Nested { bundle_sym: sub_sym, start, len })) =
                outer_def.top_fields.iter().find(|(_, s, _)| *s == prop_sym)
            {
                let sub_binding = LocalBundleBinding {
                    bundle_sym: *sub_sym,
                    leaf_lids: binding.leaf_lids[*start..(*start + *len)].to_vec(),
                };
                return self.expand_bundle_binding_to_exprs(&def, &sub_binding, m.span.start, ctx);
            }
        }

        // Case 3: Inline object literal `{ pool: p, keys: k, ... }`.
        if let Expression::ObjectExpression(obj) = expr_ast {
            return self.check_bundle_object_literal(&def, obj, ctx);
        }

        self.diags.error(
            "IBX1160",
            expr_ast.span().start,
            format!("Expected `ViewBundle` `{}` (bundle identifier or object literal)", def.name),
            "`ViewBundle<T>` parameters accept an existing bundle binding or an explicit `{ field: view }` literal.",
            format!("Pass a `{}` binding or `{{ ... }}` with matching view fields.", def.name),
        );
        def.leaves.iter().map(|_| err_expr(expr_ast.span().start)).collect()
    }

    fn expand_bundle_binding_to_exprs(
        &mut self,
        expected: &ViewBundleDef,
        actual: &LocalBundleBinding,
        span: u32,
        ctx: &FnCtx,
    ) -> Vec<Expr> {
        let actual_def = self.view_bundles[&actual.bundle_sym].clone();
        if actual_def.sym != expected.sym {
            // Structural compatibility check when names differ: same paths, types, compatible modes!
            let same_shape = actual_def.leaves.len() == expected.leaves.len()
                && actual_def
                    .leaves
                    .iter()
                    .zip(expected.leaves.iter())
                    .all(|(a, e)| a.path == e.path && a.ty == e.ty);
            if !same_shape {
                self.diags.error(
                    "IBX1003",
                    span,
                    format!(
                        "Type mismatch: expected `ViewBundle` `{}`, found `{}`",
                        expected.name, actual_def.name
                    ),
                    "`ViewBundle<T>` arguments must match the declared bundle fields and buffer types.",
                    format!("Pass a `{}` bundle.", expected.name),
                );
                return expected.leaves.iter().map(|_| err_expr(span)).collect();
            }
        }
        let mut out = Vec::with_capacity(expected.leaves.len());
        for (idx, exp_leaf) in expected.leaves.iter().enumerate() {
            let lid = actual.leaf_lids[idx];
            let decl = ctx.local(lid);
            if ctx.arena_owned_bufs.contains(&lid) {
                let bname = decl.name.clone();
                self.diags.error(
                    "IBX1162",
                    span,
                    format!("Buffer `{bname}` is exclusively owned by a `BumpArena` and cannot be passed via `ViewBundle`"),
                    "Passing an arena's backing buffer to a callee would alias carved arena slices (`LLP 0020.021 §3.3`).",
                    "Pass slices from `arenaAlloc(...)` instead of the arena's parent buffer.",
                );
            }
            self.check_bundle_field_mode(
                &exp_leaf.path.join("."),
                exp_leaf.mode,
                decl.param_mode,
                decl.is_readonly,
                span,
            );
            out.push(Expr::unbranded(decl.ty, span, ExprKind::Local(lid)));
        }
        out
    }

    fn check_bundle_field_mode(
        &mut self,
        field_label: &str,
        expected: ParamMode,
        actual: ParamMode,
        actual_readonly: bool,
        span: u32,
    ) {
        if expected != ParamMode::In && (actual == ParamMode::In || actual_readonly) {
            self.diags.error(
                "IBX1161",
                span,
                format!(
                    "Cannot pass read-only `In<T>` view to writable `ViewBundle` field `{field_label}`"
                ),
                "Writable `InOut`/`Out` fields in a `ViewBundle<T>` cannot accept read-only `In<T>` buffers (`LLP 0020.021 §2.2`).",
                "Declare the source buffer as `InOut<T>` / `Out<T>` or mark the bundle field `In<T>`.",
            );
        } else if actual == ParamMode::Out && expected != ParamMode::Out {
            self.diags.error(
                "IBX1044",
                span,
                format!(
                    "Cannot pass write-only `Out<T>` buffer to readable `ViewBundle` field `{field_label}`"
                ),
                "`Out<T>` parameters are strictly write-only and may contain uninitialized caller memory.",
                "Declare the source parameter `InOut<T>` or mark the bundle field `Out<T>`.",
            );
        }
    }

    fn check_bundle_object_literal(
        &mut self,
        def: &ViewBundleDef,
        obj: &ObjectExpression<'_>,
        ctx: &mut FnCtx,
    ) -> Vec<Expr> {
        let mut by_field: HashMap<SymId, &Expression<'_>> = HashMap::default();
        for prop in &obj.properties {
            let ObjectPropertyKind::ObjectProperty(p) = prop else {
                self.diags.error(
                    "IBX1160",
                    prop.span().start,
                    "Spread properties are forbidden in `ViewBundle<T>` literals",
                    "Every `ViewBundle` field must be provided explicitly.",
                    "List each buffer field explicitly.",
                );
                continue;
            };
            let PropertyKey::StaticIdentifier(id) = &p.key else {
                self.diags.error(
                    "IBX1160",
                    p.span.start,
                    "Computed keys are forbidden in `ViewBundle<T>` literals",
                    "Use plain identifier field names matching the bundle definition.",
                    "Write `{ fieldName: buf }`.",
                );
                continue;
            };
            let fsym = self.interner.intern(id.name.as_str());
            if by_field.insert(fsym, &p.value).is_some() {
                self.diags.error(
                    "IBX1160",
                    p.span.start,
                    format!("Duplicate field `{}` in `ViewBundle` `{}` literal", id.name, def.name),
                    "Each bundle field may only be specified once.",
                    "Remove the duplicate field.",
                );
            }
        }
        let known_top: rustc_hash::FxHashSet<SymId> = def.top_fields.iter().map(|(_, s, _)| *s).collect();
        for (&fsym, &val_ast) in &by_field {
            if !known_top.contains(&fsym) {
                let fname = self.interner.resolve(fsym).to_owned();
                self.diags.error(
                    "IBX1009",
                    val_ast.span().start,
                    format!("Unknown field `{fname}` in `ViewBundle` `{}` literal", def.name),
                    "Bundle literals must match the declared `ViewBundle<T>` fields exactly.",
                    "Remove the unknown field.",
                );
            }
        }
        let mut out = Vec::with_capacity(def.leaves.len());
        for (fname, fsym, entry) in &def.top_fields {
            let Some(&val_ast) = by_field.get(fsym) else {
                self.diags.error(
                    "IBX1003",
                    obj.span.start,
                    format!("Missing field `{fname}` in `ViewBundle` `{}` literal", def.name),
                    "Every declared view in a `ViewBundle<T>` must be initialized.",
                    format!("Provide `{fname}: ...` in the bundle literal."),
                );
                match entry {
                    ViewBundleEntry::Leaf(_) => out.push(err_expr(obj.span.start)),
                    ViewBundleEntry::Nested { len, .. } => {
                        for _ in 0..*len {
                            out.push(err_expr(obj.span.start));
                        }
                    }
                }
                continue;
            };
            match entry {
                ViewBundleEntry::Leaf(leaf_idx) => {
                    let leaf = &def.leaves[*leaf_idx];
                    let e = self.check_expr(val_ast, Some(leaf.ty), ctx);
                    self.expect_type(leaf.ty, e.ty, e.span, &format!("`ViewBundle` field `{fname}`"));
                    // Walk through nested `.subarray()` / `strSlice()` to enforce mode & readonly
                    // soundness against the true underlying buffer root (prevents `ro.subarray()` -> `InOut`
                    // and `out.subarray()` -> `In`/`InOut` bypasses!).
                    let mut root = &e;
                    while let ExprKind::Subarray { base, .. } | ExprKind::StrSlice { base, .. } =
                        &root.kind
                    {
                        root = base;
                    }
                    let (actual_mode, actual_ro) = match &root.kind {
                        ExprKind::Local(lid) => {
                            let d = ctx.local(*lid);
                            (d.param_mode, d.is_readonly || self.is_readonly_buf(&e, ctx))
                        }
                        ExprKind::NewTypedArray { .. } => (ParamMode::InOut, false),
                        _ => (ParamMode::In, true),
                    };
                    self.check_bundle_field_mode(fname, leaf.mode, actual_mode, actual_ro, e.span);
                    out.push(e);
                }
                ViewBundleEntry::Nested { bundle_sym, .. } => {
                    let sub_def = self.view_bundles[bundle_sym].clone();
                    if let Expression::Identifier(id) = val_ast
                        && let Some(sym) = self.interner.get(id.name.as_str())
                        && let Some(binding) = ctx.lookup_bundle(sym).cloned()
                    {
                        out.extend(self.expand_bundle_binding_to_exprs(&sub_def, &binding, id.span.start, ctx));
                    } else if let Expression::ObjectExpression(sub_obj) = val_ast {
                        out.extend(self.check_bundle_object_literal(&sub_def, sub_obj, ctx));
                    } else {
                        self.diags.error(
                            "IBX1160",
                            val_ast.span().start,
                            format!("Nested `ViewBundle` field `{fname}` requires a `{}` binding or object literal", sub_def.name),
                            "Nested bundle fields cannot be arbitrary expressions.",
                            format!("Pass a `{}` bundle or inline object literal.", sub_def.name),
                        );
                        for _ in 0..sub_def.leaves.len() {
                            out.push(err_expr(val_ast.span().start));
                        }
                    }
                }
            }
        }
        out
    }

    /// Match `const b: MyBundle = { pool: p, keys: k.subarray(0, n) }` (`LLP 0020.021 §2.3`).
    /// Direct-local SROA: identifier fields reuse their source `LocalId` directly (ZERO alias copy -> ZERO `IBX2010`!).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_match_local_view_bundle_decl(
        &mut self,
        sym: SymId,
        name: &str,
        is_const: bool,
        type_ann: Option<&TSTypeAnnotation<'_>>,
        init_ast: &Expression<'_>,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let Some(ann) = type_ann else {
            // Also detect `const b = existingBundle;` (unannotated alias of a bundle)!
            if let Expression::Identifier(id) = init_ast
                && let Some(src_sym) = self.interner.get(id.name.as_str())
                && let Some(existing) = ctx.lookup_bundle(src_sym).cloned()
            {
                if !is_const {
                    self.diags.error(
                        "IBX1160",
                        span,
                        format!("`ViewBundle` binding `{name}` must be declared `const`"),
                        "Reassignable `let` `ViewBundle` bindings are forbidden (`LLP 0020.021 §2.2`).",
                        format!("Use `const {name} = ...;`."),
                    );
                }
                if let Some(scope) = ctx.bundle_locals.last_mut() {
                    scope.insert(sym, existing);
                }
                return true;
            }
            return false;
        };
        let Some(bundle_sym) = named_view_bundle_sym(self, &ann.type_annotation) else {
            return false;
        };
        if !is_const {
            self.diags.error(
                "IBX1160",
                span,
                format!("`ViewBundle` binding `{name}` must be declared `const`"),
                "Reassignable `let` `ViewBundle` bindings are forbidden (`LLP 0020.021 §2.2`).",
                format!("Use `const {name}: {} = ...;`.", self.view_bundles[&bundle_sym].name),
            );
        }
        let def = self.view_bundles[&bundle_sym].clone();
        let exprs = if let Expression::ObjectExpression(obj) = init_ast {
            self.check_bundle_object_literal(&def, obj, ctx)
        } else if let Expression::Identifier(id) = init_ast
            && let Some(src_sym) = self.interner.get(id.name.as_str())
            && let Some(binding) = ctx.lookup_bundle(src_sym).cloned()
        {
            self.expand_bundle_binding_to_exprs(&def, &binding, id.span.start, ctx)
        } else {
            self.diags.error(
                "IBX1160",
                init_ast.span().start,
                format!("`ViewBundle` `{name}` must be initialized with an object literal or existing `{}` binding", def.name),
                "`ViewBundle<T>` values are compile-time SROA groups and cannot come from function returns (`LLP 0020.021 §2.2`).",
                "Initialize with `{ field: buf, ... }`.",
            );
            return true;
        };

        // Direct-local binding: reuse existing `LocalId` when field expr is `ExprKind::Local(lid)`
        // and does not narrow a writable local into a read-only `In<T>` view; synthesize a local
        // for subview expressions or `In<T>` views over writable buffers so `is_readonly` is enforced!
        let mut leaf_lids = Vec::with_capacity(def.leaves.len());
        for (idx, expr) in exprs.into_iter().enumerate() {
            let leaf = &def.leaves[idx];
            match expr.kind {
                ExprKind::Local(lid)
                    if !(leaf.mode == ParamMode::In && !ctx.local(lid).is_readonly) =>
                {
                    leaf_lids.push(lid);
                }
                _ => {
                    let eff_ro = leaf.mode == ParamMode::In || self.is_readonly_buf(&expr, ctx);
                    let lname = format!("__vb_{name}_{}_{}", idx, leaf.path.join("_"));
                    let lsym = self.interner.intern(&lname);
                    let lid = ctx.add_local_with_mode(
                        lname,
                        lsym,
                        leaf.ty,
                        true,
                        false,
                        leaf.mode,
                        eff_ro,
                    );
                    out.push(Stmt::Let {
                        local: lid,
                        init: expr,
                        span,
                    });
                    leaf_lids.push(lid);
                }
            }
        }
        if let Some(scope) = ctx.bundle_locals.last_mut() {
            scope.insert(sym, LocalBundleBinding { bundle_sym, leaf_lids });
        }
        true
    }

    /// Check call-site arguments for a function whose `FnSig` contains `ViewBundle` params.
    pub(crate) fn check_fn_call_with_bundles(
        &mut self,
        sig: &FnSig,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
    ) -> Option<Vec<Expr>> {
        if sig.bundle_params.is_empty() {
            return None;
        }
        let span = c.span.start;
        if c.arguments.len() != sig.logical_params.len() {
            self.diags.error(
                "IBX1010",
                span,
                format!(
                    "Function `{}` expects {} argument(s), got {}",
                    sig.name,
                    sig.logical_params.len(),
                    c.arguments.len()
                ),
                "Function calls must supply the exact declared number of arguments.",
                format!("Pass {} argument(s) to `{}`.", sig.logical_params.len(), sig.name),
            );
            return Some(sig.params.iter().map(|_| err_expr(span)).collect());
        }
        let mut flat_args = Vec::with_capacity(sig.params.len());
        for (arg_idx, lp) in sig.logical_params.iter().enumerate() {
            match lp {
                LogicalParam::Single(flat_idx) => {
                    let (ref pname, _, pty, pmode, _) = sig.params[*flat_idx];
                    let prev_cb = self.in_fn_call_arg;
                    if matches!(pty, Ty::Fn(_)) {
                        self.in_fn_call_arg = true;
                    }
                    let e = self.check_arg(&c.arguments[arg_idx], Some(pty), ctx);
                    self.in_fn_call_arg = prev_cb;
                    self.expect_type(
                        pty,
                        e.ty,
                        e.span,
                        &format!("argument `{pname}` of `{}`", sig.name),
                    );
                    if let Some(pbrand) = sig.param_brands.get(*flat_idx).copied().flatten() {
                        self.expect_brand(
                            Some(pbrand),
                            self.infer_expr_brand(&e, ctx),
                            pty,
                            e.span,
                            &format!("argument `{pname}` of `{}`", sig.name),
                        );
                    }
                    if pty.is_buffer() && pmode != ParamMode::In
                        && let ExprKind::Local(lid) = e.kind
                        && (ctx.local(lid).is_readonly || ctx.local(lid).param_mode == ParamMode::In)
                    {
                        self.diags.error(
                            "IBX1040",
                            e.span,
                            format!("Cannot pass read-only buffer to writable parameter `{pname}` of `{}`", sig.name),
                            "`In<T>` buffers are strictly read-only.",
                            "Declare the source buffer `InOut<T>` or `Out<T>`.",
                        );
                    }
                    flat_args.push(e);
                }
                LogicalParam::Bundle { bundle_sym, .. } => {
                    let b_exprs = self.check_bundle_call_arg(*bundle_sym, &c.arguments[arg_idx], ctx);
                    flat_args.extend(b_exprs);
                }
            }
        }
        Some(flat_args)
    }

    /// If `ty_ast` names a registered `ViewBundle<T>`, flatten its leaf views into `params` and
    /// record `LogicalParam::Bundle` + `BundleParamMeta` (`LLP 0020.021 §2.3`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_expand_bundle_param_in_sig(
        &mut self,
        pname: &str,
        pspan: u32,
        ty_ast: &TSType<'_>,
        logical_idx: usize,
        params: &mut Vec<(String, SymId, Ty, ParamMode, u32)>,
        param_brands: &mut Vec<Option<SymId>>,
        param_ranges: &mut Vec<Option<(i128, i128)>>,
        logical_params: &mut Vec<LogicalParam>,
        bundle_params: &mut Vec<BundleParamMeta>,
    ) -> bool {
        let Some(bsym) = named_view_bundle_sym(self, ty_ast) else {
            return false;
        };
        let def = self.view_bundles[&bsym].clone();
        let flat_start = params.len();
        let mut fields = Vec::with_capacity(def.leaves.len());
        for leaf in &def.leaves {
            let flat_idx = params.len();
            let flat_name = format!("__vb_{flat_idx}_{pname}_{}", leaf.path.join("_"));
            let flat_sym = self.interner.intern(&flat_name);
            params.push((flat_name, flat_sym, leaf.ty, leaf.mode, pspan));
            param_brands.push(None);
            param_ranges.push(None);
            fields.push(BundleFieldMeta {
                path: leaf.path.clone(),
                flat_param_idx: flat_idx,
                ty: leaf.ty,
                mode: leaf.mode,
            });
        }
        let flat_len = params.len() - flat_start;
        logical_params.push(LogicalParam::Bundle {
            name: pname.to_owned(),
            bundle_sym: bsym,
            flat_start,
            flat_len,
        });
        bundle_params.push(BundleParamMeta {
            name: pname.to_owned(),
            type_name: def.name,
            logical_param_idx: logical_idx,
            flat_start,
            flat_len,
            fields,
        });
        true
    }

    /// Populate `ctx.bundle_locals` for every `ViewBundle<T>` parameter in `sig`.
    pub(crate) fn bind_bundle_params_in_ctx(
        &mut self,
        sig: &FnSig,
        param_ids: &[LocalId],
        ctx: &mut FnCtx,
    ) {
        for lp in &sig.logical_params {
            if let LogicalParam::Bundle {
                name,
                bundle_sym,
                flat_start,
                flat_len,
            } = lp
            {
                let bsym = self.interner.intern(name);
                let leaf_lids = param_ids[*flat_start..(*flat_start + *flat_len)].to_vec();
                if let Some(scope) = ctx.bundle_locals.last_mut() {
                    scope.insert(
                        bsym,
                        LocalBundleBinding {
                            bundle_sym: *bundle_sym,
                            leaf_lids,
                        },
                    );
                }
            }
        }
    }
}
