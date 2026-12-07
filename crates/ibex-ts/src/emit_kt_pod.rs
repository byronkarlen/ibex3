//! Flat POD struct marshaling helpers for Kotlin / Android / JVM JNI (`LLP 0020.006 §3.3`).
//!
//! Emits nested Kotlin `data class` definitions, `@JvmStatic private fun ibxMk{S}` return
//! factories, flattened scalar JNI arguments, KDoc `Brand`/`Ranged` metadata, and hardened
//! JNI C reconstruction/return paths (`GetStaticMethodID` + `CallStaticObjectMethod` +
//! `ExceptionCheck`) with zero `JNI_OnLoad` and zero static `jclass` caches (`P12`-clean).
//!
//! @ref LLP 0020.006#33-kotlin--android--jvm-jni-flat-pod-marshaling-emit_ktrs-emit_kt_podrs — JNI PODs

use std::fmt::Write as _;

use crate::emit_c_contracts::c_pod_struct_name;
use crate::emit_c_rt::c_scalar_ty;
use crate::ir::{Function, Module};
use crate::trap::escape_kotlin_ident;
use crate::types::{StructId, Ty, TypeArena};

/// Collect unique flat POD struct IDs appearing in exported function parameters or returns.
pub(crate) fn collect_exported_pod_structs(module: &Module) -> Vec<StructId> {
    let mut out = Vec::new();
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        for &pid in &f.params {
            if let Ty::Struct(sid) = f.locals[pid.0 as usize].ty
                && !out.contains(&sid)
            {
                out.push(sid);
            }
        }
        if let Ty::Struct(sid) = f.ret_ty
            && !out.contains(&sid)
        {
            out.push(sid);
        }
    }
    out
}

/// Emit nested Kotlin `data class` definitions and `@JvmStatic private fun ibxMk{S}` factories.
pub(crate) fn emit_kt_pod_classes(module: &Module, out: &mut String) {
    let sids = collect_exported_pod_structs(module);
    for sid in sids {
        let s = module.types.struct_def(sid);
        let has_meta = s
            .fields
            .iter()
            .any(|fld| fld.range.is_some() || fld.brand.is_some());
        if has_meta {
            out.push_str("    /**\n");
            for fld in &s.fields {
                if fld.range.is_some() || fld.brand.is_some() {
                    let meta = format_refinement_doc(&module.types, fld.brand, fld.range);
                    let _ = writeln!(out, "     * @property {} {meta}", fld.name);
                }
            }
            out.push_str("     */\n");
        }
        if s.fields.is_empty() {
            let _ = writeln!(out, "    class {}\n", s.name);
            let _ = writeln!(
                out,
                "    @JvmStatic\n    private fun ibxMk{}(): {} = {}()\n",
                s.name, s.name, s.name
            );
            continue;
        }
        let mut class_fields = Vec::with_capacity(s.fields.len());
        let mut mk_params = Vec::with_capacity(s.fields.len());
        let mut mk_args = Vec::with_capacity(s.fields.len());
        for (j, fld) in s.fields.iter().enumerate() {
            let fname = escape_kotlin_ident(&fld.name);
            class_fields.push(format!("val {fname}: {}", kt_pub_scalar_pod(fld.ty)));
            mk_params.push(format!("f{j}: {}", kt_jni_scalar_pod(fld.ty)));
            if fld.ty == Ty::U32 {
                mk_args.push(format!("f{j}.toUInt()"));
            } else if fld.ty == Ty::U64 {
                mk_args.push(format!("f{j}.toULong()"));
            } else {
                mk_args.push(format!("f{j}"));
            }
        }
        let _ = writeln!(
            out,
            "    data class {}({})\n",
            s.name,
            class_fields.join(", ")
        );
        let _ = writeln!(
            out,
            "    @JvmStatic\n    private fun ibxMk{}({}): {} =\n        {}({})\n",
            s.name,
            mk_params.join(", "),
            s.name,
            s.name,
            mk_args.join(", ")
        );
    }
}

/// Emit concise KDoc documenting `Brand` / `Ranged` contracts on exported Kotlin functions.
pub(crate) fn emit_kt_fn_kdoc(module: &Module, f: &Function, out: &mut String) {
    let any_param_meta = f.params.iter().any(|&pid| {
        let p = &f.locals[pid.0 as usize];
        p.brand.is_some() || p.range.is_some()
    });
    let has_ret_meta = f.ret_brand.is_some() || f.ret_range.is_some();
    if !any_param_meta && !has_ret_meta {
        return;
    }
    out.push_str("    /**\n");
    for &pid in &f.params {
        let p = &f.locals[pid.0 as usize];
        if p.brand.is_some() || p.range.is_some() {
            let meta = format_refinement_doc(&module.types, p.brand, p.range);
            let _ = writeln!(out, "     * @param {} {meta}", p.name);
        }
    }
    if has_ret_meta {
        let meta = format_refinement_doc(&module.types, f.ret_brand, f.ret_range);
        let _ = writeln!(out, "     * @return {meta}");
    }
    out.push_str("     */\n");
}

fn format_refinement_doc(
    types: &TypeArena,
    brand: Option<crate::types::SymId>,
    range: Option<(i128, i128)>,
) -> String {
    let mut parts = Vec::new();
    if let Some(tag) = brand {
        let name = types
            .brand_def(tag)
            .map(|b| b.alias_name.as_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("Brand");
        parts.push(format!("Brand `{name}`"));
    }
    if let Some((lo, hi)) = range {
        parts.push(format!("in [{lo}, {hi}]"));
    }
    parts.join(" ")
}

/// Append flattened primitive Kotlin JNI parameters `p{idx}_f{j}` for a POD struct parameter.
pub(crate) fn emit_kt_jni_pod_params(
    types: &TypeArena,
    sid: StructId,
    p_idx: usize,
    first: &mut bool,
    out: &mut String,
) {
    let s = types.struct_def(sid);
    for (j, fld) in s.fields.iter().enumerate() {
        if !*first {
            out.push_str(", ");
        }
        *first = false;
        let _ = write!(out, "p{p_idx}_f{j}: {}", kt_jni_scalar_pod(fld.ty));
    }
}

/// Push flattened Kotlin call arguments (`pname.field` / `pname.field.toInt()`) for a POD param.
pub(crate) fn push_kt_pod_call_args(
    types: &TypeArena,
    sid: StructId,
    pname: &str,
    call: &mut Vec<String>,
) {
    let s = types.struct_def(sid);
    for fld in &s.fields {
        let fname = escape_kotlin_ident(&fld.name);
        if fld.ty == Ty::U32 {
            call.push(format!("{pname}.{fname}.toInt()"));
        } else if fld.ty == Ty::U64 {
            call.push(format!("{pname}.{fname}.toLong()"));
        } else {
            call.push(format!("{pname}.{fname}"));
        }
    }
}

/// Append flattened JNI C signature parameters `, {jtype} p_{idx}_f_{j}` for a POD parameter.
pub(crate) fn emit_jni_c_pod_sig_params(
    types: &TypeArena,
    sid: StructId,
    p_idx: usize,
    out: &mut String,
) {
    let s = types.struct_def(sid);
    for (j, fld) in s.fields.iter().enumerate() {
        let _ = write!(out, ", {} p_{p_idx}_f_{j}", jni_c_scalar_pod(fld.ty));
    }
}

/// Emit stack reconstruction of a flat C POD struct from flattened JNI scalar arguments.
pub(crate) fn emit_jni_c_pod_reconstruct(
    types: &TypeArena,
    sid: StructId,
    p_idx: usize,
    prefix: &str,
    out: &mut String,
) -> String {
    let s = types.struct_def(sid);
    let cname = c_pod_struct_name(&s.name, prefix);
    let var = format!("s_{p_idx}");
    let _ = writeln!(out, "    {cname} {var};");
    let _ = writeln!(out, "    memset(&{var}, 0, sizeof({var}));");
    for (j, fld) in s.fields.iter().enumerate() {
        let rhs = jni_expr_to_c(fld.ty, &format!("p_{p_idx}_f_{j}"));
        let _ = writeln!(out, "    {var}.f_{} = {rhs};", fld.name);
    }
    var
}

/// Emit `out_val` declaration (with `memset` zero-init for flat POD structs).
pub(crate) fn emit_jni_c_out_val_decl(
    types: &TypeArena,
    ret_ty: Ty,
    prefix: &str,
    out: &mut String,
) {
    if let Ty::Struct(sid) = ret_ty {
        let cname = c_pod_struct_name(&types.struct_def(sid).name, prefix);
        let _ = writeln!(out, "    {cname} out_val;");
        out.push_str("    memset(&out_val, 0, sizeof(out_val));\n");
    } else {
        let _ = writeln!(out, "    {} out_val = 0;", c_scalar_ty(ret_ty));
    }
}

/// Emit hardened JNI C return path invoking `@JvmStatic private fun ibxMk{S}` on `cls`.
pub(crate) fn emit_jni_c_pod_return(
    types: &TypeArena,
    sid: StructId,
    pkg_slash: &str,
    pascal: &str,
    out: &mut String,
) {
    let s = types.struct_def(sid);
    let mut sig = String::with_capacity(s.fields.len() + 2);
    let mut call_args = Vec::with_capacity(s.fields.len());
    for fld in &s.fields {
        let (desc, arg) = match fld.ty {
            Ty::Bool => (
                'Z',
                format!("(jboolean)(out_val.f_{} != 0u ? JNI_TRUE : JNI_FALSE)", fld.name),
            ),
            Ty::I32 | Ty::U32 => ('I', format!("(jint)out_val.f_{}", fld.name)),
            Ty::I53 | Ty::I64 | Ty::U64 => ('J', format!("(jlong)out_val.f_{}", fld.name)),
            Ty::F64 => ('D', format!("(jdouble)out_val.f_{}", fld.name)),
            _ => ('I', format!("(jint)out_val.f_{}", fld.name)),
        };
        sig.push(desc);
        call_args.push(arg);
    }
    let full_sig = format!("({sig})L{pkg_slash}/{pascal}Kernel${};", s.name);
    let _ = writeln!(
        out,
        "    jmethodID mid = (*env)->GetStaticMethodID(env, cls, \"ibxMk{}\", \"{full_sig}\");",
        s.name
    );
    let _ = writeln!(
        out,
        "    if (!mid || (*env)->ExceptionCheck(env)) {{ if (!(*env)->ExceptionCheck(env)) ibx_jni_throw_trap(env, 8u, \"missing ibxMk{} factory\"); return NULL; }}",
        s.name
    );
    if call_args.is_empty() {
        out.push_str("    jobject obj = (*env)->CallStaticObjectMethod(env, cls, mid);\n");
    } else {
        let _ = writeln!(
            out,
            "    jobject obj = (*env)->CallStaticObjectMethod(env, cls, mid, {});",
            call_args.join(", ")
        );
    }
    out.push_str(
        "    if (!obj || (*env)->ExceptionCheck(env)) { if (obj) (*env)->DeleteLocalRef(env, obj); return NULL; }\n",
    );
    out.push_str("    return obj;\n");
}

pub(crate) fn jni_expr_to_c(ty: Ty, expr: &str) -> String {
    match ty {
        Ty::Bool => format!("(uint8_t)({expr} != JNI_FALSE ? 1u : 0u)"),
        Ty::I32 => format!("(int32_t){expr}"),
        Ty::U32 => format!("(uint32_t){expr}"),
        Ty::I53 | Ty::I64 => format!("(int64_t){expr}"),
        Ty::U64 => format!("(uint64_t){expr}"),
        Ty::F64 => format!("(double){expr}"),
        _ => format!("(int32_t){expr}"),
    }
}

fn kt_jni_scalar_pod(ty: Ty) -> &'static str {
    match ty {
        Ty::Bool => "Boolean",
        Ty::I32 | Ty::U32 => "Int",
        Ty::I53 | Ty::I64 | Ty::U64 => "Long",
        Ty::F64 => "Double",
        _ => "Int",
    }
}

fn kt_pub_scalar_pod(ty: Ty) -> &'static str {
    match ty {
        Ty::Bool => "Boolean",
        Ty::I32 => "Int",
        Ty::U32 => "UInt",
        Ty::I53 | Ty::I64 => "Long",
        Ty::U64 => "ULong",
        Ty::F64 => "Double",
        _ => "Int",
    }
}

fn jni_c_scalar_pod(ty: Ty) -> &'static str {
    match ty {
        Ty::Bool => "jboolean",
        Ty::I32 | Ty::U32 => "jint",
        Ty::I53 | Ty::I64 | Ty::U64 => "jlong",
        Ty::F64 => "jdouble",
        _ => "jint",
    }
}
