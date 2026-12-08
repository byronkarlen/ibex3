//! Ibex TS v0.11 (`LLP 0020.009`) checker extensions:
//! - Nominal `NomTy` vs refinement `QualTy` unification & variance-checked `FnSigDef`,
//! - Internal generic POD type aliases (`Option<T>`, `Result<T, E>`, `Pair<A, B>`),
//! - Inline anonymous `Value<{ readonly ... }>` structural interning,
//! - C++17-safe single-underscore deterministic mangling (zero `__` identifiers).
//!
//! @ref LLP 0020.009#3-milestone-1--core-v011a-deliverables — v0.11a type system & generics

pub(crate) use crate::check_const::{ConstNamespace, ConstScalar};

use oxc_ast::ast::*;
use oxc_span::GetSpan;
use rustc_hash::FxHashSet as HashSet;

use crate::check::Checker;
use crate::check_refine::{
    extract_int_literal_type, extract_str_literal_type, unwrap_value_struct_literal,
};
use crate::trap::sha256_hex;
use crate::types::*;

pub(crate) const MAX_GENERIC_DEPTH: usize = 16;
pub(crate) const MAX_GENERIC_INSTANCES: usize = 256;

#[derive(Clone, Debug)]
pub(crate) struct GenericFieldDef {
    pub name: String,
    pub sym: SymId,
    pub ty_expr: GenericTypeExpr,
    pub span: u32,
}

#[derive(Clone, Debug)]
pub(crate) struct GenericUnionArmDef {
    pub kind_tag: Option<i32>,
    pub kind_str_tag: Option<String>,
    pub fields: Vec<GenericFieldDef>,
    pub span: u32,
}

#[derive(Clone, Debug)]
pub(crate) enum GenericTypeExpr {
    Param(usize),
    Concrete(QualTy),
    Apply {
        template: SymId,
        args: Vec<GenericTypeExpr>,
        span: u32,
    },
    InlineStruct {
        fields: Vec<GenericFieldDef>,
        kind_tag: Option<i32>,
        kind_str_tag: Option<String>,
        span: u32,
    },
    FixedArray {
        elem: Box<GenericTypeExpr>,
        len: u16,
        span: u32,
    },
}

#[derive(Clone, Debug)]
pub(crate) enum GenericTypeDef {
    Struct {
        name: String,
        #[allow(dead_code)]
        sym: SymId,
        type_params: Vec<SymId>,
        fields: Vec<GenericFieldDef>,
        kind_tag: Option<i32>,
        kind_str_tag: Option<String>,
        span: u32,
    },
    Union {
        name: String,
        #[allow(dead_code)]
        sym: SymId,
        type_params: Vec<SymId>,
        arms: Vec<GenericUnionArmDef>,
        span: u32,
    },
    Alias {
        #[allow(dead_code)]
        name: String,
        #[allow(dead_code)]
        sym: SymId,
        type_params: Vec<SymId>,
        target: GenericTypeExpr,
        #[allow(dead_code)]
        span: u32,
    },
}

impl GenericTypeDef {
    pub(crate) fn arity(&self) -> usize {
        match self {
            Self::Struct { type_params, .. }
            | Self::Union { type_params, .. }
            | Self::Alias { type_params, .. } => type_params.len(),
        }
    }
}

/// Produce a deterministic C11/C++17-safe identifier containing ZERO `__` double underscores
/// (satisfying C++17 `[lex.name]/3`). Uses single-underscore joins and appends a short deterministic
/// SHA-256 hash suffix whenever sanitization changes any component or length exceeds 56 chars.
pub(crate) fn c_safe_mangle(base: &str, parts: &[String]) -> String {
    let mut needs_hash = false;
    let clean = |s: &str, dirty: &mut bool| -> String {
        let mut out = String::with_capacity(s.len());
        let mut prev_us = false;
        for ch in s.chars() {
            if ch.is_ascii_alphanumeric() {
                out.push(ch);
                prev_us = false;
            } else {
                *dirty = true;
                if ch == '_' && !prev_us && !out.is_empty() {
                    // Replace internal `_` with `u` inside a part so parts stay unambiguously single-`_` separated.
                    out.push('u');
                    prev_us = false;
                }
            }
        }
        if out.is_empty() {
            *dirty = true;
            out.push('x');
        }
        out
    };

    let mut clean_base = String::with_capacity(base.len());
    let mut prev_us = false;
    for ch in base.chars() {
        if ch.is_ascii_alphanumeric() {
            clean_base.push(ch);
            prev_us = false;
        } else if ch == '_' && !prev_us && !clean_base.is_empty() {
            clean_base.push('_');
            prev_us = true;
        } else {
            needs_hash = true;
        }
    }
    while clean_base.ends_with('_') {
        clean_base.pop();
        needs_hash = true;
    }
    if clean_base.is_empty() || clean_base.as_bytes()[0].is_ascii_digit() {
        clean_base.insert(0, 't');
        needs_hash = true;
    }

    let mut result = clean_base;
    for p in parts {
        let cp = clean(p, &mut needs_hash);
        if result.len() + 1 + cp.len() > 56 {
            needs_hash = true;
        } else {
            result.push('_');
            result.push_str(&cp);
        }
    }

    if needs_hash {
        let mut payload = String::with_capacity(base.len() + parts.len() * 16 + 8);
        payload.push_str(base);
        for p in parts {
            payload.push('\0');
            payload.push_str(p);
        }
        let h = sha256_hex(payload.as_bytes());
        result.push('_');
        result.push_str(&h[..8]);
    }
    // Guarantee invariant: zero `__` and no leading `_`.
    while result.contains("__") {
        result = result.replace("__", "_");
    }
    if result.starts_with('_') {
        result.insert(0, 't');
    }
    result
}

/// Format a `NomTy` into a human-readable mangling component (preserving nominal `Brand` names).
pub(crate) fn nom_ty_mangle_part(nom: NomTy, types: &TypeArena, interner: &Interner) -> String {
    if let Some(b) = nom.brand {
        return format!("B{}", interner.resolve(b));
    }
    match nom.ty {
        Ty::Void => "void".into(),
        Ty::Bool => "bool".into(),
        Ty::I32 => "i32".into(),
        Ty::U32 => "u32".into(),
        Ty::I53 => "i53".into(),
        Ty::I64 => "i64".into(),
        Ty::U64 => "u64".into(),
        Ty::F64 => "f64".into(),
        Ty::Simd(k) => k.ts_name().into(),
        Ty::BytesView => "BytesView".into(),
        Ty::StrSlice => "StrSlice".into(),
        Ty::Struct(sid) => types.struct_def(sid).name.clone(),
        Ty::Union(uid) => types.union_def(uid).name.clone(),
        Ty::FixedArray(fid, n) => format!(
            "FA{n}_{}",
            nom_ty_mangle_part(NomTy::plain(types.fixed_array_def(fid).elem), types, interner)
        ),
        Ty::TypedArray(k) => k.js_name().into(),
        Ty::ValueArray(e) => format!("VA{}", e.display(types)),
        Ty::SlabView(sid) => format!("Slab{}", types.struct_def(sid).name),
        Ty::Fn(fid) => format!("Fn{}", fid.0),
        Ty::Error => "err".into(),
    }
}

impl Checker {
    /// Unified single-call resolver returning full `(Ty, Option<brand>, Option<range>)`.
    pub(crate) fn resolve_qual_type(&mut self, ty: &TSType<'_>) -> QualTy {
        let base = self.resolve_type(ty);
        let brand = self.extract_type_brand(ty);
        let mut range = self.extract_type_range(ty);
        if range.is_none()
            && let Some(b) = brand
            && let Some(bd) = self.types.brand_def(b)
        {
            range = bd.range;
        }
        QualTy::new(base, brand, range)
    }

    /// Check `Ty::Fn` compatibility with nominal `NomTy` matching and variance-checked `Ranged` bounds
    /// (contravariant parameter ranges, covariant return range — `LLP 0020.009 M1.1`).
    pub(crate) fn expect_fn_sig(
        &mut self,
        expected_id: FnSigId,
        actual_id: FnSigId,
        span: u32,
        where_msg: &str,
    ) {
        if expected_id == actual_id {
            return;
        }
        let exp = self.types.fn_sig(expected_id).clone();
        let act = self.types.fn_sig(actual_id).clone();
        if exp.params.len() != act.params.len() {
            self.diags.error(
                "IBX1003",
                span,
                format!(
                    "Type mismatch in {where_msg}: expected callback with {} parameter(s), got {}",
                    exp.params.len(),
                    act.params.len()
                ),
                "Compile-time callbacks must match the declared function parameter arity.",
                "Adjust the callback parameter list to match the expected signature.",
            );
            return;
        }
        for (i, (ep, ap)) in exp.params.iter().zip(act.params.iter()).enumerate() {
            let ctx_msg = format!("parameter {} of callback in {where_msg}", i + 1);
            self.expect_type(ep.nom.ty, ap.nom.ty, span, &ctx_msg);
            self.expect_brand(ep.nom.brand, ap.nom.brand, ep.nom.ty, span, &ctx_msg);
            // Contravariant parameter range: callback must accept at least what the caller promises.
            if let Some((alo, ahi)) = ap.range {
                let ok = matches!(ep.range, Some((elo, ehi)) if alo <= elo && ehi <= ahi);
                if !ok {
                    self.diags.error(
                        "IBX1003",
                        span,
                        format!(
                            "Callback {ctx_msg} requires narrower range `Ranged<{alo}, {ahi}>` than caller guarantees"
                        ),
                        "Function parameters are contravariant in `Ranged<Lo, Hi>`: a callback may accept a wider range, not demand a narrower one.",
                        "Widen the callback parameter type or tighten the higher-order parameter's `Ranged` annotation.",
                    );
                }
            }
        }
        let ret_msg = format!("return value of callback in {where_msg}");
        self.expect_type(exp.ret.nom.ty, act.ret.nom.ty, span, &ret_msg);
        self.expect_brand(exp.ret.nom.brand, act.ret.nom.brand, exp.ret.nom.ty, span, &ret_msg);
        // Covariant return range: callback return must stay within expected return range.
        if let Some((elo, ehi)) = exp.ret.range {
            let ok = matches!(act.ret.range, Some((alo, ahi)) if elo <= alo && ahi <= ehi);
            if !ok {
                self.diags.error(
                    "IBX1003",
                    span,
                    format!(
                        "Callback {ret_msg} does not guarantee required return range `Ranged<{elo}, {ehi}>`"
                    ),
                    "Function return types are covariant in `Ranged<Lo, Hi>`.",
                    format!("Annotate the callback return as `Ranged<{elo}, {ehi}>` (or a narrower subrange)."),
                );
            }
        }
    }

    /// Lower inline anonymous `Value<{ readonly ... }>` into a structurally interned, internal-only
    /// `StructId` with C++17-safe single-underscore name (`LLP 0020.009 M1.2`).
    pub(crate) fn resolve_inline_anon_struct(
        &mut self,
        members: &[TSSignature<'_>],
        span: u32,
    ) -> Ty {
        let (mut fields, kind_tag, kind_str_tag) = self.resolve_struct_members(members);
        if fields.is_empty() {
            return Ty::Error;
        }
        // Canonical alphabetical ordering so `{ a: i32; b: f64 }` and `{ b: f64; a: i32 }` share one StructId.
        fields.sort_by(|a, b| a.name.cmp(&b.name));
        let key: Vec<(String, QualTy)> = fields
            .iter()
            .map(|f| (f.name.clone(), QualTy::new(f.ty, f.brand, f.range)))
            .collect();
        if let Some(&sid) = self.anon_struct_cache.get(&key) {
            return Ty::Struct(sid);
        }
        let parts: Vec<String> = fields
            .iter()
            .map(|f| {
                format!(
                    "{}_{}",
                    f.name,
                    nom_ty_mangle_part(NomTy::new(f.ty, f.brand), &self.types, &self.interner)
                )
            })
            .collect();
        let name = c_safe_mangle("ibx_anon", &parts);
        let sym = self.interner.intern(&name);
        let sid = self.types.add_struct(StructDef {
            id: StructId(0),
            name,
            sym,
            fields,
            kind_tag,
            kind_str_tag,
            c_size: 0,
            c_align: 1,
            slab_stride: None,
            is_internal_only: true,
            is_skolem: false,
            span_start: span,
        });
        let _ = self.types.solve_layouts();
        self.anon_struct_cache.insert(key, sid);
        Ty::Struct(sid)
    }

    /// Pre-register a generic `type Name<T, ...> = ...` alias's parameter names in Pass 0.
    pub(crate) fn preregister_generic_type_alias(&mut self, alias: &TSTypeAliasDeclaration<'_>) -> Option<SymId> {
        let tparams = alias.type_parameters.as_ref()?;
        if tparams.params.is_empty() {
            return None;
        }
        let name = alias.id.name.to_string();
        let sym = self.interner.intern(&name);
        let mut param_syms = Vec::with_capacity(tparams.params.len());
        let mut seen = HashSet::default();
        for p in &tparams.params {
            if p.constraint.is_some() || p.default.is_some() {
                self.diags.error(
                    "IBX1005",
                    p.span.start,
                    format!("Type parameter constraints/defaults on `{name}` are not supported in v0.11"),
                    "Ibex TS v0.11 generic POD templates are strictly parametric over value types (`Option<T>`, `Result<T, E>`, `Pair<A, B>`).",
                    format!("Declare unconstrained type parameters, e.g. `type {name}<T> = ...`."),
                );
            }
            let psym = self.interner.intern(p.name.name.as_str());
            if !seen.insert(psym) {
                self.diags.error(
                    "IBX1006",
                    p.span.start,
                    format!("Duplicate type parameter `{}` in generic type `{name}`", p.name.name),
                    "Every type parameter of a generic type alias must be unique.",
                    "Rename the duplicate type parameter.",
                );
            }
            param_syms.push(psym);
        }
        self.generic_type_param_names.insert(sym, param_syms);
        Some(sym)
    }

    /// Lower collected generic type alias ASTs into owned `GenericTypeDef` templates (Pass 1).
    pub(crate) fn lower_pending_generic_types<'a>(
        &mut self,
        pending: Vec<(SymId, &'a TSTypeAliasDeclaration<'a>)>,
    ) {
        for (sym, alias) in pending {
            let name = alias.id.name.to_string();
            let type_params = self
                .generic_type_param_names
                .get(&sym)
                .cloned()
                .unwrap_or_default();
            let def = if let Some(members) = unwrap_value_struct_literal(&alias.type_annotation) {
                let (fields, kind_tag, kind_str_tag) =
                    self.lower_generic_struct_members(members, &type_params);
                GenericTypeDef::Struct {
                    name,
                    sym,
                    type_params,
                    fields,
                    kind_tag,
                    kind_str_tag,
                    span: alias.span.start,
                }
            } else if let TSType::TSUnionType(u) = &alias.type_annotation {
                let mut arms = Vec::with_capacity(u.types.len());
                for vty in &u.types {
                    if let Some(members) = unwrap_value_struct_literal(vty) {
                        let (fields, kind_tag, kind_str_tag) =
                            self.lower_generic_struct_members(members, &type_params);
                        arms.push(GenericUnionArmDef {
                            kind_tag,
                            kind_str_tag,
                            fields,
                            span: vty.span().start,
                        });
                    } else {
                        self.diags.error(
                            "IBX1006",
                            vty.span().start,
                            format!(
                                "Generic union `{name}` arm must be an inline `Value<{{ readonly kind: ... }}>` struct"
                            ),
                            "Generic discriminated unions in v0.11 require inline tagged `Value<{ readonly kind: ... }>` arms.",
                            "Wrap each union arm in `Value<{ readonly kind: \"tag\"; ... }>`.",
                        );
                    }
                }
                GenericTypeDef::Union {
                    name,
                    sym,
                    type_params,
                    arms,
                    span: alias.span.start,
                }
            } else {
                let target = self.lower_generic_type_expr(&alias.type_annotation, &type_params);
                GenericTypeDef::Alias {
                    name,
                    sym,
                    type_params,
                    target,
                    span: alias.span.start,
                }
            };
            self.generic_type_defs.insert(sym, def);
        }
    }

    fn lower_generic_struct_members(
        &mut self,
        members: &[TSSignature<'_>],
        type_params: &[SymId],
    ) -> (Vec<GenericFieldDef>, Option<i32>, Option<String>) {
        let mut fields = Vec::with_capacity(members.len());
        let mut seen = HashSet::default();
        let mut kind_tag = None;
        let mut kind_str_tag = None;
        for sig in members {
            let TSSignature::TSPropertySignature(prop) = sig else {
                self.diags.error(
                    "IBX1005",
                    sig.span().start,
                    "Only `readonly` data fields are allowed in generic `Value<T>` structs",
                    "Methods and index signatures are outside the zero-GC POD core.",
                    "Use free functions taking this type as a parameter.",
                );
                continue;
            };
            if !prop.readonly {
                self.diags.error(
                    "IBX1006",
                    prop.span.start,
                    "Generic `Value<T>` struct fields must be declared `readonly`",
                    "Ibex TS `Value<T>` types are immutable flat POD values.",
                    "Prefix the field with `readonly`.",
                );
            }
            if prop.optional {
                self.diags.error(
                    "IBX1006",
                    prop.span.start,
                    "Optional fields (`?`) are forbidden in `Value<T>` structs",
                    "Every `Value<T>` field must have a fixed statically known layout.",
                    "Use `Option<T>` for optional payloads.",
                );
            }
            let fname_str = match &prop.key {
                PropertyKey::StaticIdentifier(id) => id.name.to_string(),
                _ => {
                    self.diags.error(
                        "IBX1006",
                        prop.span.start,
                        "Struct field keys must be plain identifiers in generic `Value<T>` structs",
                        "Use static identifier field names.",
                        "Replace with a plain identifier field name.",
                    );
                    continue;
                }
            };
            let fsym = self.interner.intern(&fname_str);
            if !seen.insert(fsym) {
                self.diags.error(
                    "IBX1006",
                    prop.span.start,
                    format!("Duplicate field `{fname_str}` in generic `Value<T>` struct"),
                    "Each struct field must be unique.",
                    "Remove or rename the duplicate field.",
                );
                continue;
            }
            let Some(ann) = &prop.type_annotation else {
                self.diags.error(
                    "IBX1002",
                    prop.span.start,
                    format!("Field `{fname_str}` is missing a type annotation"),
                    "Every `Value<T>` field must have an explicit type.",
                    format!("Annotate `readonly {fname_str}: T`."),
                );
                continue;
            };
            if fsym == self.kind_sym {
                if let Some(tag) = extract_int_literal_type(&ann.type_annotation) {
                    kind_tag = Some(tag);
                    fields.push(GenericFieldDef {
                        name: fname_str,
                        sym: fsym,
                        ty_expr: GenericTypeExpr::Concrete(QualTy::plain(Ty::I32)),
                        span: prop.span.start,
                    });
                    continue;
                }
                if let Some(stag) = extract_str_literal_type(&ann.type_annotation) {
                    kind_str_tag = Some(stag);
                    fields.push(GenericFieldDef {
                        name: fname_str,
                        sym: fsym,
                        ty_expr: GenericTypeExpr::Concrete(QualTy::plain(Ty::I32)),
                        span: prop.span.start,
                    });
                    continue;
                }
            }
            let ty_expr = self.lower_generic_type_expr(&ann.type_annotation, type_params);
            fields.push(GenericFieldDef {
                name: fname_str,
                sym: fsym,
                ty_expr,
                span: prop.span.start,
            });
        }
        (fields, kind_tag, kind_str_tag)
    }

    fn lower_generic_type_expr(
        &mut self,
        ty: &TSType<'_>,
        type_params: &[SymId],
    ) -> GenericTypeExpr {
        match ty {
            TSType::TSParenthesizedType(p) => self.lower_generic_type_expr(&p.type_annotation, type_params),
            TSType::TSTypeReference(r) => {
                if let Some(members) = unwrap_value_struct_literal(ty) {
                    let (fields, kind_tag, kind_str_tag) =
                        self.lower_generic_struct_members(members, type_params);
                    return GenericTypeExpr::InlineStruct {
                        fields,
                        kind_tag,
                        kind_str_tag,
                        span: r.span.start,
                    };
                }
                if let TSTypeName::IdentifierReference(id) = &r.type_name {
                    let name = id.name.as_str();
                    if name == "FixedArray"
                        && let Some(ta) = &r.type_arguments
                        && ta.params.len() == 2
                        && let Some(n) = self.eval_fixed_len_ts_type(&ta.params[1])
                    {
                        let elem = self.lower_generic_type_expr(&ta.params[0], type_params);
                        return GenericTypeExpr::FixedArray {
                            elem: Box::new(elem),
                            len: n as u16,
                            span: r.span.start,
                        };
                    }
                    if let Some(sym) = self.interner.get(name) {
                        if let Some(idx) = type_params.iter().position(|&p| p == sym) {
                            return GenericTypeExpr::Param(idx);
                        }
                        if self.generic_type_param_names.contains_key(&sym) {
                            let args = r
                                .type_arguments
                                .as_ref()
                                .map(|a| {
                                    a.params
                                        .iter()
                                        .map(|arg| self.lower_generic_type_expr(arg, type_params))
                                        .collect()
                                })
                                .unwrap_or_default();
                            return GenericTypeExpr::Apply {
                                template: sym,
                                args,
                                span: r.span.start,
                            };
                        }
                    }
                }
                GenericTypeExpr::Concrete(self.resolve_qual_type(ty))
            }
            _ => GenericTypeExpr::Concrete(self.resolve_qual_type(ty)),
        }
    }

    /// Instantiate a generic POD type alias (`Option<T>`, `Result<T, E>`, `Pair<A, B>`) from AST type args.
    pub(crate) fn instantiate_generic_type_ast(
        &mut self,
        template_sym: SymId,
        type_args: Option<&TSTypeParameterInstantiation<'_>>,
        span: u32,
    ) -> Ty {
        let Some(expected_arity) = self.generic_type_defs.get(&template_sym).map(GenericTypeDef::arity) else {
            return Ty::Error;
        };
        let tname = self.interner.resolve(template_sym).to_owned();
        let Some(args_ast) = type_args else {
            self.diags.error(
                "IBX1010",
                span,
                format!("Generic type `{tname}` requires {expected_arity} type argument(s)"),
                "Generic POD aliases must be instantiated with concrete value types.",
                format!("Provide explicit type arguments, e.g. `{tname}<i32>`."),
            );
            return Ty::Error;
        };
        if args_ast.params.len() != expected_arity {
            self.diags.error(
                "IBX1010",
                span,
                format!(
                    "Generic type `{tname}` expects {expected_arity} type argument(s), got {}",
                    args_ast.params.len()
                ),
                "Type argument count must match the generic declaration.",
                format!("Pass exactly {expected_arity} type argument(s) to `{tname}`."),
            );
            return Ty::Error;
        }
        let mut nom_args = Vec::with_capacity(expected_arity);
        for arg_ty in &args_ast.params {
            let q = self.resolve_qual_type(arg_ty);
            if !self.validate_generic_value_arg(q, arg_ty.span().start, &tname) {
                return Ty::Error;
            }
            nom_args.push(q.nom);
        }
        self.instantiate_generic_type_nom(template_sym, nom_args, span)
    }

    /// Validate that `q` is an admitted v0.11 generic POD type argument (value kind; no bare anonymous `Ranged`).
    pub(crate) fn validate_generic_value_arg(&mut self, q: QualTy, span: u32, ctx_name: &str) -> bool {
        if q.nom.ty == Ty::Error {
            return false;
        }
        // Reject bare anonymous `Ranged<Lo, Hi>` directly as a generic type argument (`LLP 0020.009 M1.1`).
        if q.nom.brand.is_none() && q.range.is_some() {
            self.diags.error(
                "IBX1005",
                span,
                format!(
                    "Bare anonymous `Ranged<Lo, Hi>` cannot be used directly as a type argument to `{ctx_name}`"
                ),
                "Generic specialization keys on nominal `(Ty, Brand)` to prevent interval fragmentation across containers.",
                "Declare a named branded range first, e.g. `type Pct = Brand<Ranged<0, 100>, \"Pct\">`, and use `Pct` as the type argument.",
            );
            return false;
        }
        match q.nom.ty {
            Ty::Bool
            | Ty::I32
            | Ty::U32
            | Ty::I53
            | Ty::I64
            | Ty::U64
            | Ty::F64
            | Ty::Struct(_)
            | Ty::Union(_)
            | Ty::FixedArray(_, _)
            | Ty::StrSlice
            | Ty::BytesView => true,
            other => {
                self.diags.error(
                    "IBX1005",
                    span,
                    format!(
                        "Type `{}` is not a valid generic value argument for `{ctx_name}`",
                        other.display(&self.types)
                    ),
                    "Generic POD type arguments must be buffer-free value kinds: scalars, `Brand`ed scalars, `Value<T>` structs/unions, `StrSlice`, or `BytesView`.",
                    "Pass buffers (`TypedArray`, `ValueArray`, `SlabView`) or callbacks directly as function parameters instead.",
                );
                false
            }
        }
    }

    /// Core demand-driven instantiation keyed strictly on `(template_sym, Vec<NomTy>)`.
    pub(crate) fn instantiate_generic_type_nom(
        &mut self,
        template_sym: SymId,
        args: Vec<NomTy>,
        span: u32,
    ) -> Ty {
        let key = (template_sym, args.clone());
        if let Some(&ty) = self.generic_type_cache.get(&key) {
            return ty;
        }
        let tname = self.interner.resolve(template_sym).to_owned();
        if self.generic_inst_stack.contains(&key)
            || self.generic_inst_stack.len() >= MAX_GENERIC_DEPTH
        {
            self.diags.error(
                "IBX1047",
                span,
                format!("Cyclic or excessively deep generic type instantiation involving `{tname}` (max depth {MAX_GENERIC_DEPTH})"),
                "Generic `Value<T>` structs and unions must be strictly acyclic with statically bounded inline size.",
                "Break the recursive generic type cycle or model recursive data via flat `ValueArray<Node>` pool indices.",
            );
            return Ty::Error;
        }
        if self.generic_inst_count >= MAX_GENERIC_INSTANCES {
            self.diags.error(
                "IBX1047",
                span,
                format!("Generic type instantiation budget exceeded ({MAX_GENERIC_INSTANCES} distinct instantiations)"),
                "AOT monomorphization bounds total specialized types per module to keep compile times and binary sizes predictable.",
                "Reduce the number of distinct generic type instantiations in this module.",
            );
            return Ty::Error;
        }
        let Some(def) = self.generic_type_defs.get(&template_sym).cloned() else {
            return Ty::Error;
        };

        self.generic_inst_stack.push(key.clone());
        self.generic_inst_count += 1;

        let parts: Vec<String> = args
            .iter()
            .map(|&a| nom_ty_mangle_part(a, &self.types, &self.interner))
            .collect();
        let has_skolem = args.iter().any(|a| {
            matches!(a.ty, Ty::Struct(sid) if self.types.struct_def(sid).is_skolem)
        });

        let result = match def {
            GenericTypeDef::Alias { target, .. } => {
                let q = self.eval_generic_type_expr(&target, &args, span);
                q.nom.ty
            }
            GenericTypeDef::Struct {
                name,
                fields,
                kind_tag,
                kind_str_tag,
                span: def_span,
                ..
            } => {
                let mangled = c_safe_mangle(&name, &parts);
                let sym = self.interner.intern(&mangled);
                let resolved_fields = self.instantiate_generic_fields(&fields, &args, span);
                let sid = self.types.add_struct(StructDef {
                    id: StructId(0),
                    name: mangled,
                    sym,
                    fields: resolved_fields,
                    kind_tag,
                    kind_str_tag,
                    c_size: 0,
                    c_align: 1,
                    slab_stride: None,
                    is_internal_only: true,
                    is_skolem: false,
                    span_start: def_span,
                });
                let _ = self.types.solve_layouts();
                Ty::Struct(sid)
            }
            GenericTypeDef::Union {
                name,
                arms,
                span: def_span,
                ..
            } => {
                let mangled = c_safe_mangle(&name, &parts);
                let usym = self.interner.intern(&mangled);
                let uid = self.types.add_union(UnionDef {
                    id: UnionId(0),
                    name: mangled.clone(),
                    sym: usym,
                    tag_field: self.kind_sym,
                    arms: Vec::new(),
                    c_size: 0,
                    c_align: 4,
                    is_internal_only: true,
                    span_start: def_span,
                });
                let mut resolved_arms = Vec::with_capacity(arms.len());
                let mut seen_tags = HashSet::default();
                let mut seen_str_tags = HashSet::default();
                let mut next_str_tag = 0i32;
                for (arm_idx, arm) in arms.iter().enumerate() {
                    let resolved_fields = self.instantiate_generic_fields(&arm.fields, &args, span);
                    let arm_name = c_safe_mangle(&format!("{mangled}_a{arm_idx}"), &[]);
                    let arm_sym = self.interner.intern(&arm_name);
                    let sid = self.types.add_struct(StructDef {
                        id: StructId(0),
                        name: arm_name,
                        sym: arm_sym,
                        fields: resolved_fields,
                        kind_tag: arm.kind_tag,
                        kind_str_tag: arm.kind_str_tag.clone(),
                        c_size: 0,
                        c_align: 1,
                        slab_stride: None,
                        is_internal_only: true,
                        is_skolem: false,
                        span_start: arm.span,
                    });
                    let (tag, tag_str) = if let Some(t) = arm.kind_tag {
                        if !seen_tags.insert(t) {
                            self.diags.error(
                                "IBX1006",
                                arm.span,
                                format!("Duplicate discriminant tag `kind: {t}` in generic union `{name}`"),
                                "Every arm of a discriminated union must have a distinct `kind`.",
                                "Assign a unique tag to each arm.",
                            );
                            continue;
                        }
                        (t, None)
                    } else if let Some(ref s) = arm.kind_str_tag {
                        if !seen_str_tags.insert(s.clone()) {
                            self.diags.error(
                                "IBX1006",
                                arm.span,
                                format!("Duplicate discriminant tag `kind: \"{s}\"` in generic union `{name}`"),
                                "Every arm of a discriminated union must have a distinct `kind`.",
                                "Assign a unique string tag to each arm.",
                            );
                            continue;
                        }
                        let t = next_str_tag;
                        next_str_tag += 1;
                        seen_tags.insert(t);
                        (t, Some(s.clone()))
                    } else {
                        self.diags.error(
                            "IBX1006",
                            arm.span,
                            format!("Generic union `{name}` arm is missing a literal `readonly kind` tag"),
                            "Discriminated unions compile to C tagged unions + dense `switch` tables.",
                            "Add `readonly kind: \"arm\"` or `readonly kind: 0`.",
                        );
                        continue;
                    };
                    resolved_arms.push(UnionArm {
                        tag,
                        tag_str,
                        struct_id: sid,
                    });
                }
                self.types.unions[uid.0 as usize].arms = resolved_arms;
                let _ = self.types.solve_layouts();
                Ty::Union(uid)
            }
        };

        self.generic_inst_stack.pop();
        let _ = has_skolem;
        if result != Ty::Error {
            self.generic_type_cache.insert(key, result);
            self.generic_type_origin.insert(result, (template_sym, args));
        }
        result
    }

    fn instantiate_generic_fields(
        &mut self,
        fields: &[GenericFieldDef],
        args: &[NomTy],
        use_span: u32,
    ) -> Vec<FieldDef> {
        let mut out = Vec::with_capacity(fields.len());
        for f in fields {
            let q = self.eval_generic_type_expr(&f.ty_expr, args, use_span);
            if matches!(
                q.nom.ty,
                Ty::TypedArray(_) | Ty::ValueArray(_) | Ty::SlabView(_) | Ty::Fn(_)
            ) {
                self.diags.error(
                    "IBX1006",
                    f.span,
                    format!(
                        "Field `{}` of generic `Value<T>` struct cannot hold buffer/function type `{}`",
                        f.name,
                        q.nom.ty.display(&self.types)
                    ),
                    "`Value<T>` structs must be flat POD values.",
                    "Store only scalars, nested `Value<T>` structs/unions, `StrSlice`, or `BytesView`.",
                );
            }
            out.push(FieldDef {
                name: f.name.clone(),
                sym: f.sym,
                ty: q.nom.ty,
                brand: q.nom.brand,
                range: q.range,
                c_offset: 0,
                slab_offset: 0,
            });
        }
        out
    }

    fn eval_generic_type_expr(
        &mut self,
        expr: &GenericTypeExpr,
        args: &[NomTy],
        use_span: u32,
    ) -> QualTy {
        match expr {
            GenericTypeExpr::Param(idx) => {
                let nom = args.get(*idx).copied().unwrap_or(NomTy::plain(Ty::Error));
                let range = nom
                    .brand
                    .and_then(|b| self.types.brand_def(b))
                    .and_then(|bd| bd.range);
                QualTy { nom, range }
            }
            GenericTypeExpr::Concrete(q) => *q,
            GenericTypeExpr::Apply {
                template,
                args: sub_args,
                span,
            } => {
                let expected = self
                    .generic_type_defs
                    .get(template)
                    .map(GenericTypeDef::arity)
                    .unwrap_or(0);
                let tname = self.interner.resolve(*template).to_owned();
                if sub_args.len() != expected {
                    self.diags.error(
                        "IBX1010",
                        *span,
                        format!(
                            "Generic type `{tname}` expects {expected} type argument(s), got {}",
                            sub_args.len()
                        ),
                        "Type argument count must match the generic declaration.",
                        format!("Pass {expected} type argument(s) to `{tname}`."),
                    );
                    return QualTy::plain(Ty::Error);
                }
                let mut resolved_args = Vec::with_capacity(sub_args.len());
                for sa in sub_args {
                    let q = self.eval_generic_type_expr(sa, args, use_span);
                    if !self.validate_generic_value_arg(q, *span, &tname) {
                        return QualTy::plain(Ty::Error);
                    }
                    resolved_args.push(q.nom);
                }
                let ty = self.instantiate_generic_type_nom(*template, resolved_args, use_span);
                QualTy::plain(ty)
            }
            GenericTypeExpr::FixedArray { elem, len, span } => {
                let eq = self.eval_generic_type_expr(elem, args, use_span);
                let elem_ty = eq.nom.ty;
                if elem_ty == Ty::Error {
                    return QualTy::plain(Ty::Error);
                }
                if !self.validate_fixed_elem_ty(elem_ty, *span) {
                    return QualTy::plain(Ty::Error);
                }
                let fid = self.types.intern_fixed_array(elem_ty, *len);
                let c_sz = self.types.fixed_array_def(fid).c_size;
                if c_sz > crate::check_fixed::FIXED_ARRAY_MAX_BYTES {
                    self.diags.error(
                        "IBX1080",
                        use_span,
                        format!(
                            "`FixedArray<{}, {len}>` size ({c_sz} bytes) exceeds 4,096-byte value cap",
                            elem_ty.display(&self.types)
                        ),
                        "Single `FixedArray<T, N>` values are capped at 4,096 bytes (`LLP 0020.014 §2.1`).",
                        "Reduce `N` or use a caller-owned buffer.",
                    );
                    return QualTy::plain(Ty::Error);
                }
                QualTy::plain(Ty::FixedArray(fid, *len))
            }
            GenericTypeExpr::InlineStruct {
                fields,
                kind_tag,
                kind_str_tag,
                span,
            } => {
                let mut resolved_fields = self.instantiate_generic_fields(fields, args, use_span);
                resolved_fields.sort_by(|a, b| a.name.cmp(&b.name));
                let key: Vec<(String, QualTy)> = resolved_fields
                    .iter()
                    .map(|f| (f.name.clone(), QualTy::new(f.ty, f.brand, f.range)))
                    .collect();
                if let Some(&sid) = self.anon_struct_cache.get(&key) {
                    return QualTy::plain(Ty::Struct(sid));
                }
                let parts: Vec<String> = resolved_fields
                    .iter()
                    .map(|f| {
                        format!(
                            "{}_{}",
                            f.name,
                            nom_ty_mangle_part(NomTy::new(f.ty, f.brand), &self.types, &self.interner)
                        )
                    })
                    .collect();
                let name = c_safe_mangle("ibx_anon", &parts);
                let sym = self.interner.intern(&name);
                let sid = self.types.add_struct(StructDef {
                    id: StructId(0),
                    name,
                    sym,
                    fields: resolved_fields,
                    kind_tag: *kind_tag,
                    kind_str_tag: kind_str_tag.clone(),
                    c_size: 0,
                    c_align: 1,
                    slab_stride: None,
                    is_internal_only: true,
                    is_skolem: false,
                    span_start: *span,
                });
                let _ = self.types.solve_layouts();
                self.anon_struct_cache.insert(key, sid);
                QualTy::plain(Ty::Struct(sid))
            }
        }
    }
}

/// Pure type-only prelude names (`IBEX_TS_PRELUDE_DTS`) that have NO runtime export in
/// `IBEX_TS_PRELUDE_JS` and therefore MUST use `import type` or inline `type` (`verbatimModuleSyntax`).
const PRELUDE_PURE_TYPES: &[&str] = &[
    "IntIndex",
    "Brand",
    "Ranged",
    "OutBuffer",
    "In",
    "Out",
    "InOut",
    "Value",
    "FixedArray",
    "SlabView",
    "StructView",
    "StructViewFieldKind",
    "StructViewLayoutEntry",
    "MutableRow",
    "Bytes",
    "BytesView",
    "StrSlice",
    "ParseF64Result",
    "f32x4",
    "i32x4",
    "u8x16",
    "SlabFieldSpec",
    "CertProperty",
    "ViewBundle",
    "U8Arena",
    "I32Arena",
    "U32Arena",
    "F64Arena",
    "Generator",
];

/// Names exported as BOTH types (`IBEX_TS_PRELUDE_DTS`) AND runtime values (`IBEX_TS_PRELUDE_JS`).
const PRELUDE_DUAL_EXPORTS: &[&str] = &["i32", "u32", "i53", "i64", "u64", "f64", "ValueArray"];

/// Runtime value exports of `IBEX_TS_PRELUDE_JS` (`@ibex/prelude`).
const PRELUDE_VALUE_EXPORTS: &[&str] = &[
    "i32",
    "u32",
    "i53",
    "i64",
    "u64",
    "f64",
    "i32Wrap",
    "u32Wrap",
    "i64Wrap",
    "u64Wrap",
    "i64AddWrap",
    "i64SubWrap",
    "i64MulWrap",
    "u64AddWrap",
    "u64SubWrap",
    "u64MulWrap",
    "i64Shl",
    "i64Shr",
    "u64Shl",
    "u64Shr",
    "u64Rotl",
    "u64Rotr",
    "u64Not",
    "clz64",
    "ctz64",
    "popcnt64",
    "f32ToBits",
    "f32FromBits",
    "f64ToBits",
    "f64FromBits",
    "f64Hi",
    "f64Lo",
    "f64FromWords",
    "brand",
    "checkedBrand",
    "unbrand",
    "clamp",
    "idiv",
    "imod",
    "idiv53",
    "imod53",
    "udiv",
    "umod",
    "checkedDiv",
    "checkedMod",
    "f64TotalCmp",
    "certify",
    "requires",
    "maxOut",
    "ensures",
    "invariant",
    "decreases",
    "assert",
    "fail",
    "old",
    "result",
    "forall",
    "exists",
    "bytes",
    "asBytes",
    "openSlab",
    "openStructView",
    "openPackedStructView",
    "openU8Arena",
    "openI32Arena",
    "openU32Arena",
    "openF64Arena",
    "arenaAlloc",
    "subview",
    "strSlice",
    "strEq",
    "strStartsWith",
    "strContains",
    "strContainsAsciiFold",
    "strCompare",
    "strHash32",
    "readU16LE",
    "readI16LE",
    "readI32LE",
    "readU32LE",
    "readF32LE",
    "readF64LE",
    "writeU16LE",
    "writeI16LE",
    "writeI32LE",
    "writeU32LE",
    "writeF32LE",
    "writeF64LE",
    "readI64LE",
    "readU64LE",
    "writeI64LE",
    "writeU64LE",
    "readU16BE",
    "readI16BE",
    "readI32BE",
    "readU32BE",
    "readF32BE",
    "readF64BE",
    "writeU16BE",
    "writeI16BE",
    "writeI32BE",
    "writeU32BE",
    "writeF32BE",
    "writeF64BE",
    "readI64BE",
    "readU64BE",
    "writeI64BE",
    "writeU64BE",
    "f64Table",
    "f32Table",
    "i32Table",
    "u32Table",
    "u8Table",
    "comptimeU8Table",
    "comptimeI32Table",
    "comptimeU32Table",
    "comptimeF64Table",
    "assertTableRange",
    "ValueArray",
    "fixedArray",
    "fixedArrayOf",
    "fixedArrayInit",
    "fixedArrayWith",
    "writeBytes",
    "writeI32Dec",
    "writeU32Dec",
    "writeF64Dec",
    "writeJsonStr",
    "fmt",
    "jsonFmt",
    "matchBytes",
    "matchBytesRange",
    "parseF64",
    "f32x4Splat",
    "f32x4Make",
    "f32x4Load",
    "f32x4Store",
    "likely",
    "unlikely",
    "sha256CompressBlock",
    "f32x4Lane",
    "f32x4Add",
    "f32x4Sub",
    "f32x4Mul",
    "f32x4Div",
    "f32x4Neg",
    "f32x4Abs",
    "f32x4Sqrt",
    "f32x4Min",
    "f32x4Max",
    "f32x4Sum",
    "i32x4Splat",
    "i32x4Make",
    "i32x4Load",
    "i32x4Store",
    "i32x4Lane",
    "i32x4AddWrap",
    "i32x4SubWrap",
    "i32x4MulWrap",
    "i32x4NegWrap",
    "i32x4And",
    "i32x4Or",
    "i32x4Xor",
    "i32x4Min",
    "i32x4Max",
    "i32x4Eq",
    "i32x4Lt",
    "i32x4Select",
    "u8x16Splat",
    "u8x16Load",
    "u8x16Store",
    "u8x16Lane",
    "u8x16AddWrap",
    "u8x16SubWrap",
    "u8x16And",
    "u8x16Or",
    "u8x16Xor",
    "u8x16Eq",
    "u8x16Lt",
    "u8x16Select",
    "u8x16Bitmask",
    "print",
];

/// Validate a `@ibex/prelude` (or `"ibex-ts"`) import declaration under strict `verbatimModuleSyntax`
/// (`LLP 0020.009 M1.6`). Returns `true` if the import targets `@ibex/prelude` / `ibex-ts`
/// (whether valid or rejected with `IBX1015`), `false` for all other module specifiers.
pub(crate) fn validate_prelude_import(
    imp: &oxc_ast::ast::ImportDeclaration<'_>,
    diags: &mut crate::diag::DiagBag,
) -> bool {
    let spec = imp.source.value.as_str().unwrap_or("");
    if spec != "@ibex/prelude" && spec != "ibex-ts" {
        return false;
    }
    let Some(specifiers) = &imp.specifiers else {
        diags.error(
            "IBX1015",
            imp.span.start,
            format!("Bare side-effect import from `{spec}` is not allowed"),
            "Use named imports from `@ibex/prelude` so Node native type-stripping and `ibex3c --ibx` resolve identical bindings.",
            "Import explicit named bindings: `import { i32, type Value } from \"@ibex/prelude\";`.",
        );
        return true;
    };
    let decl_is_type = imp.import_kind == oxc_ast::ast::ImportOrExportKind::Type;
    for sp in specifiers {
        match sp {
            oxc_ast::ast::ImportDeclarationSpecifier::ImportSpecifier(s) => {
                let imported = s.imported.name().as_str();
                let local = s.local.name.as_str();
                if imported != local {
                    diags.error(
                        "IBX1015",
                        s.span.start,
                        format!("Aliased `@ibex/prelude` import `{imported} as {local}` is not supported"),
                        "Builtin intrinsics are resolved by their canonical prelude identifier.",
                        format!("Import `{imported}` directly without renaming."),
                    );
                    continue;
                }
                let is_type_only =
                    decl_is_type || s.import_kind == oxc_ast::ast::ImportOrExportKind::Type;
                if is_type_only {
                    if !PRELUDE_PURE_TYPES.contains(&imported)
                        && !PRELUDE_DUAL_EXPORTS.contains(&imported)
                    {
                        diags.error(
                            "IBX1015",
                            s.span.start,
                            format!("Unknown type `{imported}` in `{spec}`"),
                            "`import type` from `@ibex/prelude` may only import declared Ibex TS prelude types.",
                            "Check the spelling or import runtime helpers without `type`.",
                        );
                    }
                } else if PRELUDE_PURE_TYPES.contains(&imported) {
                    diags.error_with_edit(
                        "IBX1015",
                        s.span.start,
                        format!(
                            "Pure type `{imported}` from `{spec}` must be imported with `import type` or inline `type {imported}`"
                        ),
                        "Under `verbatimModuleSyntax` and stock Node native type-stripping, value-position imports of pure types fail at runtime because `@ibex/prelude` exports no JS value for them.",
                        format!("Change to `import {{ type {imported} }} from \"{spec}\";` (or run `ibex3c --ibx --fix`)."),
                        crate::diag::TextEdit {
                            start: s.span.start,
                            end: s.span.start,
                            replacement: "type ".to_owned(),
                        },
                    );
                } else if !PRELUDE_VALUE_EXPORTS.contains(&imported) {
                    let fix = if let Some(std_mod) = crate::guide::find_std_symbol_module(imported) {
                        format!("`{imported}` is exported by `{std_mod}`, not `{spec}`. Import from `{std_mod}` (see `ibex3c --ibx --guide {std_mod}`).")
                    } else {
                        "Verify the export name against `ibex3c --ibx --guide` or `--ibx-prelude`.".to_owned()
                    };
                    diags.error(
                        "IBX1015",
                        s.span.start,
                        format!("Unknown runtime export `{imported}` in `{spec}`"),
                        "Every value import from `@ibex/prelude` must correspond to a real export of `IBEX_TS_PRELUDE_JS`.",
                        fix,
                    );
                }
            }
            other => {
                diags.error(
                    "IBX1015",
                    other.span().start,
                    format!("Only named imports are supported from `{spec}`"),
                    "Default and namespace (`* as`) imports from `@ibex/prelude` are rejected so intrinsic resolution matches stock Node.",
                    "Use named imports: `import { i32, type Value } from \"@ibex/prelude\";`.",
                );
            }
        }
    }
    true
}
