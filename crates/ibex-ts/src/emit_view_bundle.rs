//! Target wrapper & `--spec-lock` emission helpers for `ViewBundle<T>` (`LLP 0020.021 §2.4`).
//!
//! Centralizes single-snapshot JS/Wasm/SEAM unpacking, C11 `typedef struct` + `static inline`
//! wrappers, safe Rust `&mut` bundle structs + wrappers, strict TypeScript `.d.ts` interfaces,
//! and canonical `--spec-lock` signature encoding across all emitters.
//!
//! @ref LLP 0020.021#23-direct-local-frontend-sroa--target-lowering-panel-fix-neon-5-grok-3

use std::fmt::Write as _;

use crate::emit_c::c_fn_symbol;
use crate::emit_c_contracts::c_pod_struct_name;
use crate::emit_c_rt::{c_export_ret_ty, c_scalar_ty, c_ta_elem};
use crate::emit_rs::to_snake_case;
use crate::ir::{BundleFieldMeta, BundleParamMeta, Function, Module};
use crate::trap::sanitize_c_stem;
use crate::types::{ParamMode, TaKind, Ty, TypeArena};

/// Logical parameter slot of a function whose `ViewBundle<T>` params were SROA-flattened.
pub(crate) enum LogicalParamSlot<'a> {
    Single(usize),
    Bundle(&'a BundleParamMeta),
}

/// Reconstruct the ordered logical parameter list of `f` from its flattened `f.params` + `f.bundle_params`.
pub(crate) fn logical_param_slots(f: &Function) -> Vec<LogicalParamSlot<'_>> {
    let mut slots = Vec::new();
    let mut flat_idx = 0usize;
    while flat_idx < f.params.len() {
        if let Some(bp) = f.bundle_params.iter().find(|b| b.flat_start == flat_idx && b.flat_len > 0) {
            slots.push(LogicalParamSlot::Bundle(bp));
            flat_idx += bp.flat_len;
        } else {
            slots.push(LogicalParamSlot::Single(flat_idx));
            flat_idx += 1;
        }
    }
    slots
}

/// Emit single-snapshot JS unpacking statements for every `ViewBundle<T>` parameter of `f`,
/// returning `(logical_param_names, flat_arg_var_names)` (`LLP 0020.021 §2.4`, Fable #1 / Astra #3).
///
/// Each top-level property and nested sub-bundle object is read **exactly once** in declaration
/// order into `const` bindings, eliminating getter/Proxy TOCTOU across JS, Wasm, and SEAM.
pub(crate) fn emit_js_single_snapshot_unpack(
    f: &Function,
    use_positional_a: bool,
    indent: &str,
    out: &mut String,
) -> (Vec<String>, Vec<String>) {
    let slots = logical_param_slots(f);
    let mut logical_names = Vec::with_capacity(slots.len());
    let mut flat_vars = vec![String::new(); f.params.len()];

    for (lidx, slot) in slots.iter().enumerate() {
        match slot {
            LogicalParamSlot::Single(flat_idx) => {
                let name = if use_positional_a {
                    format!("a{flat_idx}")
                } else {
                    let raw = &f.locals[f.params[*flat_idx].0 as usize].name;
                    if raw.starts_with("__ibx_") {
                        format!("__ibx_p{flat_idx}")
                    } else {
                        raw.clone()
                    }
                };
                logical_names.push(name.clone());
                flat_vars[*flat_idx] = name;
            }
            LogicalParamSlot::Bundle(bp) => {
                let bvar = if use_positional_a || bp.name.starts_with("__ibx_") {
                    format!("__ibx_b{lidx}")
                } else {
                    bp.name.clone()
                };
                logical_names.push(bvar.clone());
                let _ = writeln!(
                    out,
                    "{indent}if ({bvar} === null || typeof {bvar} !== \"object\") throw new TypeError(\"expected ViewBundle object for {}\");",
                    bp.name
                );
                let mut seen_subs: Vec<(String, String)> = Vec::new();
                for fld in &bp.fields {
                    let fvar = if use_positional_a {
                        format!("a{}", fld.flat_param_idx)
                    } else {
                        format!("__ibx_vb_f{}", fld.flat_param_idx)
                    };
                    if fld.path.len() == 1 {
                        let _ = writeln!(out, "{indent}const {fvar} = {bvar}.{};", fld.path[0]);
                    } else {
                        let sub_key = &fld.path[0];
                        let sub_var = if let Some((_, sv)) = seen_subs.iter().find(|(k, _)| k == sub_key) {
                            sv.clone()
                        } else {
                            let sv = format!("__ibx_vb_sub_{lidx}_{}", seen_subs.len());
                            let _ = writeln!(out, "{indent}const {sv} = {bvar}.{sub_key};");
                            let _ = writeln!(
                                out,
                                "{indent}if ({sv} === null || typeof {sv} !== \"object\") throw new TypeError(\"expected nested ViewBundle object for {}.{sub_key}\");",
                                bp.name
                            );
                            seen_subs.push((sub_key.clone(), sv.clone()));
                            sv
                        };
                        let leaf = fld.path.last().map(String::as_str).unwrap_or("");
                        let _ = writeln!(out, "{indent}const {fvar} = {sub_var}.{leaf};");
                    }
                    flat_vars[fld.flat_param_idx] = fvar;
                }
            }
        }
    }
    (logical_names, flat_vars)
}

/// Compute collision-free, C11-keyword-safe `(ptr_field, len_field)` names for all fields of a bundle.
/// Preserves clean `<path>` / `<path>_len` names when collision-free, disambiguating keywords or
/// `<x>` + `<x>_len` / `<a.b>` + `<a_b>` conflicts deterministically.
fn c_bundle_field_names(fields: &[BundleFieldMeta]) -> Vec<(String, String)> {
    let mut used: rustc_hash::FxHashSet<String> = rustc_hash::FxHashSet::default();
    let mut out = Vec::with_capacity(fields.len());
    for (idx, fld) in fields.iter().enumerate() {
        let mut base = fld.path.join("_");
        if is_c_keyword(&base) {
            base = format!("f_{base}");
        }
        let mut ptr_name = base.clone();
        let mut len_name = format!("{base}_len");
        if used.contains(&ptr_name) || used.contains(&len_name) {
            ptr_name = format!("f{idx}_{base}");
            len_name = format!("f{idx}_{base}_len");
        }
        used.insert(ptr_name.clone());
        used.insert(len_name.clone());
        out.push((ptr_name, len_name));
    }
    out
}

fn is_c_keyword(s: &str) -> bool {
    matches!(
        s,
        "auto" | "break" | "case" | "char" | "const" | "continue" | "default" | "do" | "double"
            | "else" | "enum" | "extern" | "float" | "for" | "goto" | "if" | "inline" | "int"
            | "long" | "register" | "restrict" | "return" | "short" | "signed" | "sizeof"
            | "static" | "struct" | "switch" | "typedef" | "union" | "unsigned" | "void"
            | "volatile" | "while" | "_Alignas" | "_Alignof" | "_Atomic" | "_Bool" | "_Complex"
            | "_Generic" | "_Imaginary" | "_Noreturn" | "_Static_assert" | "_Thread_local"
    )
}

fn rs_bundle_ident(raw: &str) -> String {
    let s = to_snake_case(raw);
    match s.as_str() {
        "as" | "async" | "await" | "break" | "const" | "continue" | "crate" | "dyn" | "else"
        | "enum" | "extern" | "false" | "fn" | "for" | "if" | "impl" | "in" | "let" | "loop"
        | "match" | "mod" | "move" | "mut" | "pub" | "ref" | "return" | "self" | "Self"
        | "static" | "struct" | "super" | "trait" | "true" | "type" | "unsafe" | "use"
        | "where" | "while" | "abstract" | "become" | "box" | "do" | "final" | "macro"
        | "override" | "priv" | "try" | "typeof" | "unsized" | "virtual" | "yield" => {
            format!("r#{s}")
        }
        _ => s,
    }
}

fn rs_bundle_field_names(fields: &[BundleFieldMeta]) -> Vec<String> {
    let mut used: rustc_hash::FxHashSet<String> = rustc_hash::FxHashSet::default();
    let mut out = Vec::with_capacity(fields.len());
    for (idx, fld) in fields.iter().enumerate() {
        let mut name = rs_bundle_ident(&fld.path.join("_"));
        if !used.insert(name.clone()) {
            name = format!("f{idx}_{}", to_snake_case(&fld.path.join("_")));
            used.insert(name.clone());
        }
        out.push(name);
    }
    out
}

/// Emit deduplicated C11 `typedef struct` definitions for every exported `ViewBundle<T>` type
/// and `static inline uint32_t <sym>_bundle(...)` convenience wrappers (`LLP 0020.021 §2.4`).
pub(crate) fn emit_c_bundle_structs_and_wrappers(
    module: &Module,
    stem_upper: &str,
    prefix: &str,
    out: &mut String,
) {
    let mut emitted_types: Vec<String> = Vec::new();
    for f in &module.functions {
        if !f.exported || f.bundle_params.is_empty() {
            continue;
        }
        for bp in &f.bundle_params {
            if emitted_types.contains(&bp.type_name) {
                continue;
            }
            emitted_types.push(bp.type_name.clone());
            let cname = c_pod_struct_name(&bp.type_name, prefix);
            let t_upper = sanitize_c_stem(&bp.type_name).to_ascii_uppercase();
            let guard = format!("IBX_VB_{stem_upper}_{t_upper}_H");
            let fnames = c_bundle_field_names(&bp.fields);
            let _ = writeln!(out, "\n#ifndef {guard}\n#define {guard}\ntypedef struct {{");
            for (fld, (ptr_name, len_name)) in bp.fields.iter().zip(fnames.iter()) {
                let (qual, c_elem) = c_bundle_field_ptr_ty(fld);
                let _ = writeln!(out, "    {qual}{c_elem} * IBX_NULLABLE {ptr_name};");
                let _ = writeln!(out, "    uint32_t {len_name};");
            }
            let _ = writeln!(out, "}} {cname};\n#endif");
        }
    }

    for f in &module.functions {
        if !f.exported || f.bundle_params.is_empty() {
            continue;
        }
        let sym = c_fn_symbol(f, prefix);
        let slots = logical_param_slots(f);
        let _ = write!(out, "\nstatic inline uint32_t {sym}_bundle(");
        let mut first = true;
        for (lidx, slot) in slots.iter().enumerate() {
            if !first {
                out.push_str(", ");
            }
            first = false;
            match slot {
                LogicalParamSlot::Bundle(bp) => {
                    let cname = c_pod_struct_name(&bp.type_name, prefix);
                    // Nullable in signature so the runtime NULL check below is never optimized away
                    // and never triggers `-Wnonnull-compare` under `-Wall -Wextra -Werror`!
                    let _ = write!(out, "const {cname} * IBX_NULLABLE b_{lidx}");
                }
                LogicalParamSlot::Single(idx) => {
                    let p = &f.locals[f.params[*idx].0 as usize];
                    let is_written = f.written_params.get(*idx).copied().unwrap_or(false);
                    emit_c_single_param(p.ty, is_written, *idx, &module.types, prefix, out);
                }
            }
        }
        if !matches!(f.ret_ty, Ty::Void | Ty::Error) {
            if !first {
                out.push_str(", ");
            }
            first = false;
            let rty = c_export_ret_ty(&module.types, f.ret_ty, prefix);
            let _ = write!(out, "{rty} * IBX_NONNULL out_result");
        }
        if !first {
            out.push_str(", ");
        }
        out.push_str("const char * IBX_NULLABLE * IBX_NULLABLE out_trap_msg) {\n");
        for (lidx, slot) in slots.iter().enumerate() {
            if matches!(slot, LogicalParamSlot::Bundle(_)) {
                let _ = writeln!(
                    out,
                    "    if (!b_{lidx}) {{ if (out_trap_msg) *out_trap_msg = \"null ViewBundle pointer\"; return {stem_upper}_IBX_TRAP_BOUNDS; }}"
                );
            }
        }
        let mut call_args = Vec::with_capacity(f.params.len() * 2 + 2);
        for (lidx, slot) in slots.iter().enumerate() {
            match slot {
                LogicalParamSlot::Bundle(bp) => {
                    for (ptr_name, len_name) in c_bundle_field_names(&bp.fields) {
                        call_args.push(format!("b_{lidx}->{ptr_name}"));
                        call_args.push(format!("b_{lidx}->{len_name}"));
                    }
                }
                LogicalParamSlot::Single(idx) => {
                    let p = &f.locals[f.params[*idx].0 as usize];
                    if p.ty.is_buffer() {
                        call_args.push(format!("p_{idx}_ptr"));
                        call_args.push(format!("p_{idx}_len"));
                    } else {
                        call_args.push(format!("p_{idx}"));
                    }
                }
            }
        }
        if !matches!(f.ret_ty, Ty::Void | Ty::Error) {
            call_args.push("out_result".to_owned());
        }
        call_args.push("out_trap_msg".to_owned());
        let _ = writeln!(out, "    return {sym}({});\n}}", call_args.join(", "));
    }
}

fn c_bundle_field_ptr_ty(fld: &BundleFieldMeta) -> (&'static str, &'static str) {
    let qual = if fld.mode == ParamMode::In { "const " } else { "" };
    match fld.ty {
        Ty::TypedArray(k) => (qual, c_ta_elem(k)),
        Ty::BytesView | Ty::StrSlice | Ty::SlabView(_) => ("const ", "uint8_t"),
        _ => ("const ", "uint8_t"),
    }
}

fn emit_c_single_param(
    ty: Ty,
    is_written: bool,
    idx: usize,
    types: &TypeArena,
    prefix: &str,
    out: &mut String,
) {
    match ty {
        Ty::TypedArray(k) => {
            let qual = if is_written { "" } else { "const " };
            let _ = write!(
                out,
                "{qual}{} * IBX_NULLABLE p_{idx}_ptr, uint32_t p_{idx}_len",
                c_ta_elem(k)
            );
        }
        Ty::BytesView | Ty::StrSlice | Ty::SlabView(_) => {
            let _ = write!(
                out,
                "const uint8_t * IBX_NULLABLE p_{idx}_ptr, uint32_t p_{idx}_len"
            );
        }
        Ty::Struct(sid) => {
            let cname = c_pod_struct_name(&types.struct_def(sid).name, prefix);
            let _ = write!(out, "{cname} p_{idx}");
        }
        other => {
            let _ = write!(out, "{} p_{idx}", c_scalar_ty(other));
        }
    }
}

/// Emit deduplicated safe Rust `pub struct <TypeName><'a>` definitions and `pub fn <fn>_bundle(...)`
/// wrappers forwarding to the flat safe Rust functions (`LLP 0020.021 §2.4`).
pub(crate) fn emit_rs_bundle_structs_and_wrappers(
    module: &Module,
    rust_safe_param_ty_fn: fn(&Module, Ty, bool) -> String,
    rust_safe_ret_ty_fn: fn(&Module, Ty) -> String,
    rust_brand_alias_fn: fn(&Module, Option<crate::types::SymId>) -> Option<&str>,
    out: &mut String,
) {
    let mut emitted_types: Vec<String> = Vec::new();
    for f in &module.functions {
        if !f.exported || f.bundle_params.is_empty() {
            continue;
        }
        for bp in &f.bundle_params {
            if emitted_types.contains(&bp.type_name) {
                continue;
            }
            emitted_types.push(bp.type_name.clone());
            let _ = writeln!(out, "pub struct {}<'a> {{", bp.type_name);
            let fnames = rs_bundle_field_names(&bp.fields);
            for (fld, fname) in bp.fields.iter().zip(fnames.iter()) {
                let writable = fld.mode != ParamMode::In;
                let fty = match fld.ty {
                    Ty::TypedArray(k) => {
                        if writable {
                            format!("&'a mut [{}]", k.rust_elem())
                        } else {
                            format!("&'a [{}]", k.rust_elem())
                        }
                    }
                    Ty::BytesView | Ty::StrSlice | Ty::SlabView(_) => "&'a [u8]".to_owned(),
                    _ => "&'a [u8]".to_owned(),
                };
                let _ = writeln!(out, "    pub {fname}: {fty},");
            }
            out.push_str("}\n\n");
        }
    }

    for f in &module.functions {
        if !f.exported || f.bundle_params.is_empty() {
            continue;
        }
        let rs_name = to_snake_case(&f.name);
        let slots = logical_param_slots(f);
        let mut param_names: Vec<String> = Vec::with_capacity(slots.len());
        let mut used_pnames: rustc_hash::FxHashSet<String> = rustc_hash::FxHashSet::default();
        for (i, slot) in slots.iter().enumerate() {
            let raw = match slot {
                LogicalParamSlot::Bundle(bp) => bp.name.as_str(),
                LogicalParamSlot::Single(idx) => f.locals[f.params[*idx].0 as usize].name.as_str(),
            };
            let mut pn = rs_bundle_ident(raw);
            if !used_pnames.insert(pn.clone()) {
                pn = format!("p_{i}");
                used_pnames.insert(pn.clone());
            }
            param_names.push(pn);
        }
        let _ = write!(out, "pub fn {rs_name}_bundle(");
        for (i, slot) in slots.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let pname = &param_names[i];
            match slot {
                LogicalParamSlot::Bundle(bp) => {
                    let any_mut = bp.fields.iter().any(|fld| fld.mode != ParamMode::In);
                    if any_mut {
                        let _ = write!(out, "{pname}: &mut {}<'_>", bp.type_name);
                    } else {
                        let _ = write!(out, "{pname}: &{}<'_>", bp.type_name);
                    }
                }
                LogicalParamSlot::Single(idx) => {
                    let p = &f.locals[f.params[*idx].0 as usize];
                    let is_written = f.written_params.get(*idx).copied().unwrap_or(false);
                    let pty = rust_brand_alias_fn(module, p.brand)
                        .map(str::to_owned)
                        .unwrap_or_else(|| rust_safe_param_ty_fn(module, p.ty, is_written));
                    let _ = write!(out, "{pname}: {pty}");
                }
            }
        }
        let safe_ret = rust_brand_alias_fn(module, f.ret_brand)
            .map(str::to_owned)
            .unwrap_or_else(|| rust_safe_ret_ty_fn(module, f.ret_ty));
        let _ = writeln!(out, ") -> Result<{safe_ret}, TrapError> {{");
        let mut args = Vec::with_capacity(f.params.len());
        for (i, slot) in slots.iter().enumerate() {
            let pname = &param_names[i];
            match slot {
                LogicalParamSlot::Bundle(bp) => {
                    let fnames = rs_bundle_field_names(&bp.fields);
                    for (fld, fname) in bp.fields.iter().zip(fnames.iter()) {
                        let is_written = f
                            .written_params
                            .get(fld.flat_param_idx)
                            .copied()
                            .unwrap_or(false);
                        let field_mut = fld.mode != ParamMode::In;
                        if field_mut && !is_written {
                            args.push(format!("&*{pname}.{fname}"));
                        } else if field_mut {
                            args.push(format!("&mut *{pname}.{fname}"));
                        } else {
                            args.push(format!("{pname}.{fname}"));
                        }
                    }
                }
                LogicalParamSlot::Single(_) => {
                    args.push(pname.clone());
                }
            }
        }
        let _ = writeln!(out, "    {rs_name}({})\n}}\n", args.join(", "));
    }
}

/// Emit TypeScript `export interface <TypeName>` declarations for every `ViewBundle<T>`
/// parameter used by exported functions (shared by `.d.ts` and `.wasm.d.ts`).
pub(crate) fn emit_dts_bundle_interfaces(module: &Module, wasm_slab: bool, out: &mut String) {
    let mut emitted: Vec<String> = Vec::new();
    for f in &module.functions {
        if !f.exported || f.bundle_params.is_empty() {
            continue;
        }
        for bp in &f.bundle_params {
            if emitted.contains(&bp.type_name) {
                continue;
            }
            emitted.push(bp.type_name.clone());
            let _ = writeln!(out, "export interface {} {{", bp.type_name);
            let mut idx = 0usize;
            while idx < bp.fields.len() {
                let fld = &bp.fields[idx];
                if fld.path.len() == 1 {
                    let _ = writeln!(
                        out,
                        "  readonly {}: {};",
                        fld.path[0],
                        dts_bundle_leaf_ty(fld.ty, &module.types, wasm_slab)
                    );
                    idx += 1;
                } else {
                    let group = &fld.path[0];
                    let _ = writeln!(out, "  readonly {group}: {{");
                    while idx < bp.fields.len()
                        && bp.fields[idx].path.len() > 1
                        && bp.fields[idx].path[0] == *group
                    {
                        let leaf = &bp.fields[idx];
                        let leaf_name = leaf.path.last().map(String::as_str).unwrap_or("");
                        let _ = writeln!(
                            out,
                            "    readonly {leaf_name}: {};",
                            dts_bundle_leaf_ty(leaf.ty, &module.types, wasm_slab)
                        );
                        idx += 1;
                    }
                    out.push_str("  };\n");
                }
            }
            out.push_str("}\n\n");
        }
    }
}

fn dts_bundle_leaf_ty(ty: Ty, types: &TypeArena, wasm_slab: bool) -> String {
    match ty {
        Ty::TypedArray(k) => match k {
            TaKind::F64 => "Float64Array",
            TaKind::F32 => "Float32Array",
            TaKind::I32 => "Int32Array",
            TaKind::U32 => "Uint32Array",
            TaKind::I64 => "BigInt64Array",
            TaKind::U64 => "BigUint64Array",
            TaKind::I16 => "Int16Array",
            TaKind::U16 => "Uint16Array",
            TaKind::I8 => "Int8Array",
            TaKind::U8 => "Uint8Array",
        }
        .to_owned(),
        Ty::BytesView | Ty::StrSlice => "Uint8Array".to_owned(),
        Ty::SlabView(sid) => {
            if wasm_slab {
                "Uint8Array | { readonly bytes: Uint8Array }".to_owned()
            } else {
                format!("SlabView<{}>", types.struct_def(sid).name)
            }
        }
        _ => "Uint8Array".to_owned(),
    }
}

/// Append canonical `ViewBundle<T>` metadata to a `--spec-lock` function signature string.
pub(crate) fn append_bundle_lock_sig(f: &Function, sig: &mut String) {
    if f.bundle_params.is_empty() {
        return;
    }
    sig.push_str("|bundles:");
    for (bi, bp) in f.bundle_params.iter().enumerate() {
        if bi > 0 {
            sig.push(';');
        }
        let _ = write!(sig, "{}:{}[", bp.logical_param_idx, bp.type_name);
        for (fi, fld) in bp.fields.iter().enumerate() {
            if fi > 0 {
                sig.push(',');
            }
            let mode = match fld.mode {
                ParamMode::In => "In",
                ParamMode::Out => "Out",
                ParamMode::InOut => "InOut",
            };
            let _ = write!(sig, "{}:{mode}", fld.path.join("."));
        }
        sig.push(']');
    }
}
