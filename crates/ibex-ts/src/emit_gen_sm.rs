//! Target wrappers & declarations for Zero-Alloc Compiled State Machines (`LLP 0020.022`).
//!
//! Emits:
//! - Snapshot-safe `export function* <name>(...)` JS wrappers for Compiled JS (`emit_js.rs`)
//!   and `.seam.mjs` (`emit_seam.rs`, driving native SEAM v3 `<name>_start`/`<name>_next`!),
//! - `#define <UPPER>_<FN>_FRAME_BYTES <N>u` in C11 `.h`,
//! - `pub const <FN>_FRAME_BYTES: usize = <N>;` in safe Rust `.rs`,
//! - `export declare const <name>_FRAME_BYTES: number;` & `export declare function <name>(...): Generator<Y, R, N>;`
//!   in `.d.ts` and `.wasm.d.ts`.
//!
//! @ref LLP 0020.022#21-why-byte-backed-frame--flat-step-works-on-all-7-arms--all-ffi-targets-immediately

use std::fmt::Write as _;

use crate::ir::{GenSmMeta, Module};
use crate::trap::sanitize_c_stem;
use crate::types::Ty;

/// Emit value-snapshot `function* <name>(...)` wrappers in Compiled JS (`emit_js.rs`),
/// `.seam.mjs` (`emit_seam.rs`), or `.wasm.mjs` (`emit_wasm_js.rs`).
pub(crate) fn emit_js_gen_sm_wrappers(module: &Module, esm_exports: bool, out: &mut String) {
    emit_js_gen_sm_wrappers_indented(module, esm_exports, "", out);
}

pub(crate) fn emit_js_gen_sm_wrappers_indented(
    module: &Module,
    esm_exports: bool,
    indent: &str,
    out: &mut String,
) {
    let exp = if esm_exports { "export " } else { "" };
    for gm in &module.gen_sms {
        if !gm.exported {
            continue;
        }
        let orig_params: Vec<&str> = gm.orig_param_order.iter().map(|(n, _)| n.as_str()).collect();
        let _ = writeln!(out, "{indent}{exp}function* {}({}) {{", gm.name, orig_params.join(", "));
        let _ = writeln!(out, "{indent}  const __ibxF = new Uint8Array({});", gm.frame_bytes);
        let mut start_args = vec!["__ibxF".to_owned()];
        for env_p in &gm.env_param_names {
            start_args.push(env_p.clone());
        }
        for sc_p in &gm.scalar_param_names {
            start_args.push(sc_p.clone());
        }
        let _ = writeln!(
            out,
            "{indent}  let __ibxS = {}({});",
            gm.start_fn,
            start_args.join(", ")
        );
        let _ = writeln!(out, "{indent}  while (__ibxS.status === 0) {{");
        let yield_val_js = reconstruct_step_payload_js(module, gm.yield_ty, "y_", "__ibxS");
        if matches!(gm.next_ty, Ty::Void | Ty::Error) {
            let _ = writeln!(out, "{indent}    yield {yield_val_js};");
            let mut next_args = vec!["__ibxF".to_owned()];
            for env_p in &gm.env_param_names {
                next_args.push(env_p.clone());
            }
            let _ = writeln!(out, "{indent}    __ibxS = {}({});", gm.next_fn, next_args.join(", "));
        } else {
            let _ = writeln!(out, "{indent}    const __ibxIn = yield {yield_val_js};");
            let mut next_args = vec!["__ibxF".to_owned(), "__ibxIn".to_owned()];
            for env_p in &gm.env_param_names {
                next_args.push(env_p.clone());
            }
            let _ = writeln!(out, "{indent}    __ibxS = {}({});", gm.next_fn, next_args.join(", "));
        }
        let _ = writeln!(out, "{indent}  }}");
        let _ = writeln!(
            out,
            "{indent}  if (__ibxS.status !== 1) throw new RangeError(\"ibex-ts trap: invalid generator frame\");"
        );
        if !matches!(gm.ret_ty, Ty::Void | Ty::Error) {
            let ret_val_js = reconstruct_step_payload_js(module, gm.ret_ty, "r_", "__ibxS");
            let _ = writeln!(out, "{indent}  return {ret_val_js};");
        }
        let _ = writeln!(out, "{indent}}}\n");
    }
}

fn reconstruct_step_payload_js(module: &Module, ty: Ty, prefix: &str, step_var: &str) -> String {
    match ty {
        Ty::Void | Ty::Error => "undefined".to_owned(),
        Ty::Struct(sid) => {
            let s = module.types.struct_def(sid);
            let mut parts = Vec::with_capacity(s.fields.len());
            for fld in &s.fields {
                parts.push(format!("{}: {step_var}.{prefix}{}", fld.name, fld.name));
            }
            format!("({{ {} }})", parts.join(", "))
        }
        _ => format!("{step_var}.{prefix}val"),
    }
}

/// Emit `#define <UPPER>_<FN>_FRAME_BYTES <N>u` macros in C11 `.h`.
pub(crate) fn emit_c_gen_sm_constants(module: &Module, stem_upper: &str, out: &mut String) {
    for gm in &module.gen_sms {
        if !gm.exported {
            continue;
        }
        let f_upper = sanitize_c_stem(&gm.name).to_ascii_uppercase();
        let _ = writeln!(
            out,
            "#define {stem_upper}_{f_upper}_FRAME_BYTES {}u",
            gm.frame_bytes
        );
    }
}

/// Emit `pub const <FN>_FRAME_BYTES: usize = <N>;` constants in safe Rust `.rs`.
pub(crate) fn emit_rs_gen_sm_constants(module: &Module, out: &mut String) {
    for gm in &module.gen_sms {
        if !gm.exported {
            continue;
        }
        let f_upper = sanitize_c_stem(&gm.name).to_ascii_uppercase();
        let _ = writeln!(
            out,
            "pub const {f_upper}_FRAME_BYTES: usize = {};",
            gm.frame_bytes
        );
    }
}

/// Emit `.d.ts` declarations for `<name>_FRAME_BYTES` and `function <name>(...): Generator<Y, R, N>`.
pub(crate) fn emit_dts_gen_sm_decls(module: &Module, out: &mut String) {
    for gm in &module.gen_sms {
        if !gm.exported {
            continue;
        }
        let _ = writeln!(out, "export declare const {}_FRAME_BYTES: number;", gm.name);
        let y_s = dts_gen_ty(module, gm.yield_ty);
        let r_s = dts_gen_ty(module, gm.ret_ty);
        let n_s = dts_gen_ty(module, gm.next_ty);
        let params: Vec<String> = gm
            .orig_param_order
            .iter()
            .map(|(pname, _)| {
                let ty_s = lookup_gen_orig_param_dts(module, gm, pname);
                format!("{pname}: {ty_s}")
            })
            .collect();
        let _ = writeln!(
            out,
            "export declare function {}({}): Generator<{y_s}, {r_s}, {n_s}>;",
            gm.name,
            params.join(", ")
        );
    }
}

pub(crate) fn emit_wasm_dts_gen_sm_methods(module: &Module, out: &mut String) {
    for gm in &module.gen_sms {
        if !gm.exported {
            continue;
        }
        let y_s = dts_wasm_gen_ty(module, gm.yield_ty);
        let r_s = dts_wasm_gen_ty(module, gm.ret_ty);
        let n_s = dts_wasm_gen_ty(module, gm.next_ty);
        let params: Vec<String> = gm
            .orig_param_order
            .iter()
            .map(|(pname, _)| {
                let ty_s = lookup_gen_orig_param_wasm_dts(module, gm, pname);
                format!("{pname}: {ty_s}")
            })
            .collect();
        let _ = writeln!(
            out,
            "  {}({}): Generator<{y_s}, {r_s}, {n_s}>;",
            gm.name,
            params.join(", ")
        );
    }
}

fn dts_wasm_gen_ty(module: &Module, ty: Ty) -> String {
    match ty {
        Ty::Void | Ty::Error => "void".to_owned(),
        Ty::Bool => "boolean".to_owned(),
        Ty::I32 | Ty::U32 | Ty::I53 | Ty::F64 => "number".to_owned(),
        Ty::I64 | Ty::U64 => "bigint".to_owned(),
        Ty::Struct(sid) => module.types.struct_def(sid).name.clone(),
        _ => "unknown".to_owned(),
    }
}

fn lookup_gen_orig_param_wasm_dts(module: &Module, gm: &GenSmMeta, pname: &str) -> String {
    if let Some(start_fn) = module.functions.iter().find(|f| f.name == gm.start_fn) {
        if let Some(bp) = start_fn.bundle_params.iter().find(|b| b.name == pname) {
            return bp.type_name.clone();
        }
        for &pid in &start_fn.params {
            let l = &start_fn.locals[pid.0 as usize];
            if l.name == pname {
                return match l.ty {
                    Ty::TypedArray(k) => k.js_name().to_owned(),
                    Ty::BytesView | Ty::StrSlice => "Uint8Array".to_owned(),
                    Ty::SlabView(_) => "Uint8Array | { readonly bytes: Uint8Array }".to_owned(),
                    other => dts_wasm_gen_ty(module, other),
                };
            }
        }
    }
    "unknown".to_owned()
}

fn dts_gen_ty(module: &Module, ty: Ty) -> String {
    match ty {
        Ty::Void | Ty::Error => "void".to_owned(),
        Ty::Bool => "boolean".to_owned(),
        Ty::I32 => "i32".to_owned(),
        Ty::U32 => "u32".to_owned(),
        Ty::I53 => "i53".to_owned(),
        Ty::I64 => "i64".to_owned(),
        Ty::U64 => "u64".to_owned(),
        Ty::F64 => "f64".to_owned(),
        Ty::Struct(sid) => module.types.struct_def(sid).name.clone(),
        _ => "unknown".to_owned(),
    }
}

fn lookup_gen_orig_param_dts(module: &Module, gm: &GenSmMeta, pname: &str) -> String {
    if let Some(start_fn) = module.functions.iter().find(|f| f.name == gm.start_fn) {
        if let Some(bp) = start_fn.bundle_params.iter().find(|b| b.name == pname) {
            return bp.type_name.clone();
        }
        for &pid in &start_fn.params {
            let l = &start_fn.locals[pid.0 as usize];
            if l.name == pname {
                return match l.ty {
                    Ty::TypedArray(k) => k.js_name().to_owned(),
                    Ty::BytesView | Ty::StrSlice => "Uint8Array".to_owned(),
                    Ty::SlabView(sid) => format!("SlabView<{}>", module.types.struct_def(sid).name),
                    other => dts_gen_ty(module, other),
                };
            }
        }
    }
    "unknown".to_owned()
}
