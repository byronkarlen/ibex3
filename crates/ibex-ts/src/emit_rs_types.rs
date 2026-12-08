//! First-class `Brand<T, Tag>` & `Ranged<Lo, Hi>` foreign wrapper emission for Rust (`emit_rs.rs`)
//! and TypeScript caller declarations (`emit_dts`) (LLP 0020.006 §2.3).

use std::fmt::Write as _;

use crate::ir::Module;
use crate::types::{BrandDef, StructId, SymId, Ty};
use crate::verify_dbm::{I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, U32_MAX_128};

/// Collect all nominal brand tags referenced by exported function params, returns, or exported POD struct fields.
pub(crate) fn collect_exported_brands(module: &Module) -> Vec<SymId> {
    let mut brands = Vec::new();
    let mut push = |b: Option<SymId>| {
        if let Some(sym) = b
            && !brands.contains(&sym)
        {
            brands.push(sym);
        }
    };
    let mut seen_structs = Vec::new();
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        for &pid in &f.params {
            let p = &f.locals[pid.0 as usize];
            push(p.brand);
            if let Ty::Struct(sid) | Ty::SlabView(sid) = p.ty
                && !seen_structs.contains(&sid)
            {
                seen_structs.push(sid);
            }
        }
        push(f.ret_brand);
        if let Ty::Struct(sid) = f.ret_ty
            && !seen_structs.contains(&sid)
        {
            seen_structs.push(sid);
        }
    }
    for sid in seen_structs {
        for fld in &module.types.struct_def(sid).fields {
            push(fld.brand);
        }
    }
    brands
}

/// True if `sid` requires a private `IbxRaw{Name}` C-layout shadow struct in Rust FFI
/// (either a `bool` field or any branded field whose wrapper hides/validates its inner scalar).
pub(crate) fn struct_needs_rust_raw_shadow(module: &Module, sid: StructId) -> bool {
    module
        .types
        .struct_def(sid)
        .fields
        .iter()
        .any(|f| f.ty == Ty::Bool || f.brand.is_some())
}

/// True if `sid` contains any ranged-brand field (which intentionally omits `Default`).
pub(crate) fn struct_has_ranged_brand_field(module: &Module, sid: StructId) -> bool {
    module.types.struct_def(sid).fields.iter().any(|f| {
        f.brand
            .and_then(|b| module.types.brand_def(b))
            .is_some_and(|bd| bd.range.is_some())
    })
}

pub(crate) fn rust_scalar_prim(ty: Ty) -> &'static str {
    match ty {
        Ty::Bool => "bool",
        Ty::I32 => "i32",
        Ty::U32 => "u32",
        Ty::I53 => "i64",
        Ty::I64 => "i64",
        Ty::U64 => "u64",
        Ty::F64 => "f64",
        _ => "()",
    }
}

pub(crate) fn rust_brand_alias(module: &Module, brand: Option<SymId>) -> Option<&str> {
    brand
        .and_then(|sym| module.types.brand_def(sym))
        .map(|bd| bd.alias_name.as_str())
}

pub(crate) fn brand_is_ranged(module: &Module, brand: Option<SymId>) -> bool {
    brand
        .and_then(|sym| module.types.brand_def(sym))
        .is_some_and(|bd| bd.range.is_some())
}

fn rust_int_limits(ty: Ty) -> Option<(i128, i128)> {
    match ty {
        Ty::I32 => Some((I32_MIN_128, I32_MAX_128)),
        Ty::U32 => Some((0, U32_MAX_128)),
        Ty::I53 => Some((I53_MIN_128, I53_MAX_128)),
        _ => None,
    }
}

/// Emit `#[repr(transparent)]` nominal Rust newtypes for every exported `Brand<T, Tag>`.
pub(crate) fn emit_rs_brand_types(module: &Module, out: &mut String) {
    let brands = collect_exported_brands(module);
    for bsym in brands {
        let Some(bd) = module.types.brand_def(bsym) else {
            continue;
        };
        emit_one_rs_brand(bd, out);
    }
}

fn emit_one_rs_brand(bd: &BrandDef, out: &mut String) {
    let name = &bd.alias_name;
    let prim = rust_scalar_prim(bd.ty);
    if let Some((lo, hi)) = bd.range {
        let _ = writeln!(out, "/// Nominal ranged brand `Ranged<{lo}, {hi}>` (validated at construction).");
        out.push_str("#[repr(transparent)]\n");
        if bd.ty == Ty::F64 {
            out.push_str("#[derive(Copy, Clone, Debug, PartialEq, PartialOrd)]\n");
        } else {
            out.push_str("#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]\n");
        }
        let _ = writeln!(out, "pub struct {name}({prim});\n");
        let _ = writeln!(out, "impl {name} {{");
        let _ = writeln!(out, "    pub const MIN: {prim} = {lo};");
        let _ = writeln!(out, "    pub const MAX: {prim} = {hi};");
        let _ = writeln!(out, "    pub fn try_new(value: {prim}) -> Result<Self, TrapError> {{");
        let mut conds = Vec::with_capacity(2);
        if let Some((tlo, thi)) = rust_int_limits(bd.ty) {
            if lo > tlo {
                conds.push("value < Self::MIN");
            }
            if hi < thi {
                conds.push("value > Self::MAX");
            }
        }
        if !conds.is_empty() {
            let cond = conds.join(" || ");
            let _ = writeln!(
                out,
                "        if {cond} {{\n            return Err(TrapError {{\n                code: TrapCode::Contract,\n                raw_code: TrapCode::Contract as u32,\n                message: \"ranged brand out of bounds\",\n            }});\n        }}"
            );
        }
        out.push_str("        Ok(Self(value))\n    }\n");
        let _ = writeln!(out, "    pub const fn get(self) -> {prim} {{\n        self.0\n    }}\n}}\n");
        let _ = writeln!(
            out,
            "impl TryFrom<{prim}> for {name} {{\n    type Error = TrapError;\n    fn try_from(value: {prim}) -> Result<Self, TrapError> {{\n        Self::try_new(value)\n    }}\n}}\n"
        );
    } else {
        out.push_str("#[repr(transparent)]\n");
        if bd.ty == Ty::F64 {
            out.push_str("#[derive(Copy, Clone, Debug, Default, PartialEq, PartialOrd)]\n");
        } else {
            out.push_str("#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]\n");
        }
        let _ = writeln!(out, "pub struct {name}(pub {prim});\n");
        let _ = writeln!(
            out,
            "impl {name} {{\n    pub const fn get(self) -> {prim} {{\n        self.0\n    }}\n}}\n"
        );
    }
}

/// Emit standalone strict TypeScript `.d.ts` declarations preserving exported scalar widths,
/// `Brand` aliases (interoperable with `IBEX_TS_PRELUDE_DTS` via shared `__ibx_brand__`),
/// and assignable phantom `Ranged<T, Lo, Hi>` bounds (LLP 0020.007 §2.5).
pub(crate) fn emit_dts_v09(module: &Module) -> String {
    let mut out = String::with_capacity(2048);
    out.push_str("// Generated by ibex-ts (LLP 0020.007) — TypeScript caller declarations.\n\n");
    out.push_str("export type i32 = number;\nexport type u32 = number;\nexport type i53 = number;\nexport type i64 = bigint;\nexport type u64 = bigint;\nexport type f64 = number;\n");
    let mut needed_slab = false;
    let mut needed_ranged = false;
    let mut emitted_structs = Vec::new();
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        if f.ret_range.is_some() {
            needed_ranged = true;
        }
        for &pid in &f.params {
            let p = &f.locals[pid.0 as usize];
            if p.range.is_some() {
                needed_ranged = true;
            }
            match p.ty {
                Ty::SlabView(sid) => {
                    needed_slab = true;
                    if !emitted_structs.contains(&sid) {
                        emitted_structs.push(sid);
                    }
                }
                Ty::Struct(sid) if !emitted_structs.contains(&sid) => {
                    emitted_structs.push(sid);
                }
                _ => {}
            }
        }
        if let Ty::Struct(sid) = f.ret_ty
            && !emitted_structs.contains(&sid)
        {
            emitted_structs.push(sid);
        }
    }
    for gm in &module.gen_sms {
        if !gm.exported {
            continue;
        }
        for ty in [gm.yield_ty, gm.ret_ty, gm.next_ty] {
            if let Ty::Struct(sid) = ty
                && !emitted_structs.contains(&sid)
            {
                emitted_structs.push(sid);
            }
        }
    }
    for &sid in &emitted_structs {
        if module.types.struct_def(sid).fields.iter().any(|fld| fld.range.is_some()) {
            needed_ranged = true;
        }
    }

    let exported_brands = collect_exported_brands(module);
    if exported_brands.iter().any(|s| module.types.brand_def(*s).is_some_and(|b| b.range.is_some())) {
        needed_ranged = true;
    }
    if needed_ranged {
        out.push_str(
            "export type Ranged<T extends number, Lo extends number, Hi extends number> = T & {\n  readonly __ibx_range__?: readonly [Lo, Hi];\n};\n",
        );
    }
    if !exported_brands.is_empty() {
        out.push_str(
            "export type Brand<T extends number, Tag extends string> = T & {\n  readonly __ibx_brand__: { readonly tag: Tag; readonly base: T };\n};\n",
        );
        for bsym in &exported_brands {
            if let Some(bd) = module.types.brand_def(*bsym) {
                let tag = module.interner.resolve(bd.tag);
                let scalar = dts_scalar_name(bd.ty);
                if let Some((lo, hi)) = bd.range {
                    let _ = writeln!(
                        out,
                        "export type {} = Brand<{scalar}, \"{tag}\"> & Ranged<{scalar}, {lo}, {hi}>;",
                        bd.alias_name
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "export type {} = Brand<{scalar}, \"{tag}\">;",
                        bd.alias_name
                    );
                }
            }
        }
    }
    out.push('\n');

    if needed_slab {
        out.push_str(
            "export interface SlabView<Row> {\n  readonly length: number;\n  readonly [index: number]: Row;\n  at(index: number): Row;\n  rowRev(index: number): number;\n}\n\n",
        );
    }
    for sid in emitted_structs {
        let s = module.types.struct_def(sid);
        let _ = writeln!(out, "export interface {} {{", s.name);
        for field in &s.fields {
            let fty = dts_ty_annotated(module, field.ty, field.brand, field.range);
            let _ = writeln!(out, "  readonly {}: {fty};", field.name);
        }
        out.push_str("}\n\n");
    }
    crate::emit_view_bundle::emit_dts_bundle_interfaces(module, false, &mut out);
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        let _ = write!(out, "export declare function {}(", f.name);
        let slots = crate::emit_view_bundle::logical_param_slots(f);
        for (idx, slot) in slots.iter().enumerate() {
            if idx > 0 {
                out.push_str(", ");
            }
            match slot {
                crate::emit_view_bundle::LogicalParamSlot::Single(flat_idx) => {
                    let p = &f.locals[f.params[*flat_idx].0 as usize];
                    let pty = dts_ty_annotated(module, p.ty, p.brand, p.range);
                    let _ = write!(out, "{}: {pty}", p.name);
                }
                crate::emit_view_bundle::LogicalParamSlot::Bundle(bp) => {
                    let _ = write!(out, "{}: {}", bp.name, bp.type_name);
                }
            }
        }
        let rty = dts_ty_annotated(module, f.ret_ty, f.ret_brand, f.ret_range);
        let _ = writeln!(out, "): {rty};");
        for spec in &f.max_out_specs {
            let helper = if f.max_out_specs.len() == 1 {
                format!("{}_max_out", f.name)
            } else {
                format!("{}_{}_max_out", f.name, spec.out_param_name)
            };
            let params: Vec<String> = spec
                .terms
                .iter()
                .map(|t| match t {
                    crate::ir::MaxOutTerm::ParamLen { param_name, .. } => {
                        format!("{param_name}_len: number")
                    }
                    crate::ir::MaxOutTerm::ParamScalar { param_name, .. } => {
                        format!("{param_name}: number")
                    }
                })
                .collect();
            let _ = writeln!(out, "export declare function {helper}({}): number;", params.join(", "));
        }
    }
    crate::emit_gen_sm::emit_dts_gen_sm_decls(module, &mut out);
    out
}

fn dts_scalar_name(ty: Ty) -> &'static str {
    match ty {
        Ty::I32 => "i32",
        Ty::U32 => "u32",
        Ty::I53 => "i53",
        Ty::I64 => "i64",
        Ty::U64 => "u64",
        Ty::F64 => "f64",
        _ => "number",
    }
}

fn dts_ty_annotated(
    module: &Module,
    ty: Ty,
    brand: Option<SymId>,
    range: Option<(i128, i128)>,
) -> String {
    if let Some(alias) = rust_brand_alias(module, brand) {
        return alias.to_owned();
    }
    let base = match ty {
        Ty::Void | Ty::Error => "void".into(),
        Ty::Bool => "boolean".into(),
        Ty::I32 | Ty::U32 | Ty::I53 | Ty::I64 | Ty::U64 | Ty::F64 => dts_scalar_name(ty).into(),
        Ty::TypedArray(k) => k.js_name().into(),
        Ty::BytesView | Ty::StrSlice => "Uint8Array".into(),
        Ty::SlabView(sid) => format!("SlabView<{}> | Uint8Array", module.types.struct_def(sid).name),
        Ty::Struct(sid) => module.types.struct_def(sid).name.clone(),
        Ty::Union(uid) => module.types.union_def(uid).name.clone(),
        _ => "never".into(),
    };
    if let Some((lo, hi)) = range {
        format!("Ranged<{base}, {lo}, {hi}>")
    } else {
        base
    }
}
