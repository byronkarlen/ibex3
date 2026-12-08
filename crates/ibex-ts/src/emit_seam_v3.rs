//! SEAM ABI v3 helpers for flat scalar-only `Value<T>` POD structs, exact `i64`/`u64` BigInt
//! marshaling, explicit fail-closed type allowlists, one-line `install_leaf(vm)` auto-wiring,
//! and `.seam.mjs` `ViewBundle` single-snapshot flattening + `<fn>_max_out` / `<fn>_utf8` wrappers
//! (`LLP 0020.023 §1`).
//!
//! @ref LLP 0020.023#12-seam-abi-v3-specification-ibx_seam_abi_version--3

use std::fmt::Write as _;

use crate::emit_view_bundle::{LogicalParamSlot, emit_js_single_snapshot_unpack, logical_param_slots};
use crate::ir::{Function, MaxOutTerm, Module};
use crate::types::{ParamMode, StructId, Ty, TypeArena};

/// Strict fail-closed parameter type allowlist for SEAM ABI v3 (`LLP 0020.023 §1.1`, Opus #1).
pub(crate) fn seam_param_allowed(ty: Ty, types: &TypeArena) -> bool {
    matches!(
        ty,
        Ty::Bool
            | Ty::I32
            | Ty::U32
            | Ty::I53
            | Ty::I64
            | Ty::U64
            | Ty::F64
            | Ty::TypedArray(_)
            | Ty::BytesView
            | Ty::StrSlice
            | Ty::SlabView(_)
    ) || ty.is_flat_pod_struct(types)
}

/// Strict fail-closed return type allowlist for SEAM ABI v3 (`LLP 0020.023 §1.1`, Opus #1).
pub(crate) fn seam_ret_allowed(ty: Ty, types: &TypeArena) -> bool {
    matches!(
        ty,
        Ty::Void | Ty::Bool | Ty::I32 | Ty::U32 | Ty::I53 | Ty::I64 | Ty::U64 | Ty::F64
    ) || ty.is_flat_pod_struct(types)
}

/// Returns `true` iff every parameter and the return type of `f` are explicitly supported by SEAM ABI v3.
pub(crate) fn seam_fn_allowed(f: &Function, types: &TypeArena) -> bool {
    seam_ret_allowed(f.ret_ty, types)
        && f.params
            .iter()
            .all(|&pid| seam_param_allowed(f.locals[pid.0 as usize].ty, types))
}

/// Rust `#[repr(C)]` FFI scalar type for a scalar field or return type.
pub(crate) fn seam_ffi_scalar(ty: Ty) -> &'static str {
    match ty {
        Ty::Void | Ty::Error => "()",
        Ty::Bool => "u8",
        Ty::I32 => "i32",
        Ty::U32 => "u32",
        Ty::I53 | Ty::I64 => "i64",
        Ty::U64 => "u64",
        Ty::F64 => "f64",
        _ => unreachable!("checked by seam_fn_allowed"),
    }
}

/// Rust `#[repr(C)]` mirror name for a flat POD `Value<T>` struct in `<stem>_seam.rs`.
pub(crate) fn seam_pod_struct_name(sid: StructId, types: &TypeArena) -> String {
    format!("IbxSeamPod_{}", types.struct_def(sid).name)
}

/// Rust `#[repr(C)]` FFI return/param type (scalar or flat POD struct).
pub(crate) fn seam_ffi_val_ty(ty: Ty, types: &TypeArena) -> String {
    match ty {
        Ty::Struct(sid) => seam_pod_struct_name(sid, types),
        other => seam_ffi_scalar(other).to_owned(),
    }
}

/// Emit `#[repr(C)]` Rust mirrors for every flat scalar-only `Value<T>` struct used in exported SEAM v3 functions.
pub(crate) fn emit_seam_pod_structs(exports: &[&Function], types: &TypeArena, out: &mut String) {
    let mut emitted: Vec<StructId> = Vec::new();
    for f in exports {
        if !seam_fn_allowed(f, types) {
            continue;
        }
        for &pid in &f.params {
            if let Ty::Struct(sid) = f.locals[pid.0 as usize].ty
                && !emitted.contains(&sid)
            {
                emitted.push(sid);
            }
        }
        if let Ty::Struct(sid) = f.ret_ty
            && !emitted.contains(&sid)
        {
            emitted.push(sid);
        }
    }
    for sid in emitted {
        let s = types.struct_def(sid);
        let rname = seam_pod_struct_name(sid, types);
        out.push_str("#[repr(C)]\n#[derive(Copy, Clone, Default)]\n");
        let _ = writeln!(out, "struct {rname} {{");
        for fld in &s.fields {
            let _ = writeln!(out, "    f_{}: {},", fld.name, seam_ffi_scalar(fld.ty));
        }
        out.push_str("}\n\n");
    }
}

/// Emit strict fail-closed extraction of a flat scalar-only `Value<T>` struct argument from `args[a_idx]`
/// using `read_own_slot` only (zero getters, zero `get_prop_result` re-entrancy, `LLP 0020.023 §1.2.1`).
pub(crate) fn emit_seam_extract_pod_param(
    p_idx: usize,
    a_idx: usize,
    sid: StructId,
    types: &TypeArena,
    out: &mut String,
) {
    let s = types.struct_def(sid);
    let rname = seam_pod_struct_name(sid, types);
    let _ = writeln!(
        out,
        "            let Some((pod_ptr_{p_idx}, pod_shape_{p_idx})) = extract_plain_pod_obj(vm, args[{a_idx}]) else {{\n                return Ok(decline);\n            }};"
    );
    for (fi, fld) in s.fields.iter().enumerate() {
        let _ = writeln!(
            out,
            "            let Ok(pod_atom_{p_idx}_{fi}) = vm.try_intern_atom(\"{}\") else {{\n                return Err(Value::UNDEFINED);\n            }};",
            fld.name
        );
        let _ = writeln!(
            out,
            "            let Some(pod_v_{p_idx}_{fi}) = read_own_data_prop(vm, pod_ptr_{p_idx}, pod_shape_{p_idx}, pod_atom_{p_idx}_{fi}) else {{\n                return Ok(decline);\n            }};"
        );
        match fld.ty {
            Ty::Bool => {
                let _ = writeln!(
                    out,
                    "            let Some(pod_f_{p_idx}_{fi}_b) = pod_v_{p_idx}_{fi}.as_bool() else {{\n                return Ok(decline);\n            }};"
                );
                let _ = writeln!(
                    out,
                    "            let pod_f_{p_idx}_{fi}: u8 = u8::from(pod_f_{p_idx}_{fi}_b);"
                );
            }
            Ty::I32 => {
                let _ = writeln!(
                    out,
                    "            let Some(pod_f_{p_idx}_{fi}) = extract_exact_i32(pod_v_{p_idx}_{fi}) else {{\n                return Ok(decline);\n            }};"
                );
            }
            Ty::U32 => {
                let _ = writeln!(
                    out,
                    "            let Some(pod_f_{p_idx}_{fi}) = extract_exact_u32(pod_v_{p_idx}_{fi}) else {{\n                return Ok(decline);\n            }};"
                );
            }
            Ty::I53 => {
                let _ = writeln!(
                    out,
                    "            let Some(pod_f_{p_idx}_{fi}) = extract_exact_i53(pod_v_{p_idx}_{fi}) else {{\n                return Ok(decline);\n            }};"
                );
            }
            Ty::I64 => {
                let _ = writeln!(
                    out,
                    "            let Some(pod_f_{p_idx}_{fi}) = extract_exact_i64(vm, pod_v_{p_idx}_{fi}) else {{\n                return Ok(decline);\n            }};"
                );
            }
            Ty::U64 => {
                let _ = writeln!(
                    out,
                    "            let Some(pod_f_{p_idx}_{fi}) = extract_exact_u64(vm, pod_v_{p_idx}_{fi}) else {{\n                return Ok(decline);\n            }};"
                );
            }
            Ty::F64 => {
                let _ = writeln!(
                    out,
                    "            let Some(pod_f_{p_idx}_{fi}) = pod_v_{p_idx}_{fi}.as_f64() else {{\n                return Ok(decline);\n            }};"
                );
            }
            _ => unreachable!("flat POD struct field checked by is_flat_pod_struct"),
        }
    }
    let _ = writeln!(out, "            let p_{p_idx} = {rname} {{");
    for (fi, fld) in s.fields.iter().enumerate() {
        let _ = writeln!(out, "                f_{}: pod_f_{p_idx}_{fi},", fld.name);
    }
    out.push_str("            };\n");
}

/// Emit GC-rooted plain object materialization for a flat POD `Value<T>` return struct (`LLP 0020.023 §1.2.1`).
pub(crate) fn emit_seam_return_pod_struct(sid: StructId, types: &TypeArena, out: &mut String) {
    let s = types.struct_def(sid);
    let cap = (s.fields.len().max(1) as u16).min(64);
    out.push_str("            let mut scope = vm.root_scope();\n");
    out.push_str("            let obj_proto = scope.vm().roots.intrinsics.object_proto;\n");
    let _ = writeln!(
        out,
        "            let Ok(obj_ptr) = alloc_object_with_proto(scope.vm(), obj_proto, {cap}) else {{\n                return Err(Value::UNDEFINED);\n            }};"
    );
    out.push_str("            let h_obj = scope.root(Value::from_object(obj_ptr));\n");
    for fld in &s.fields {
        match fld.ty {
            Ty::Bool => {
                let _ = writeln!(
                    out,
                    "            let fv = Value::from_bool(out_res.f_{} != 0);",
                    fld.name
                );
            }
            Ty::I32 | Ty::U32 | Ty::I53 | Ty::F64 => {
                let _ = writeln!(
                    out,
                    "            let fv = Value::from_f64(out_res.f_{} as f64);",
                    fld.name
                );
            }
            Ty::I64 => {
                let _ = writeln!(
                    out,
                    "            let Ok(fv) = alloc_bigint(scope.vm(), &BigIntVal::from_i64(out_res.f_{})) else {{\n                return Err(Value::UNDEFINED);\n            }};",
                    fld.name
                );
            }
            Ty::U64 => {
                let _ = writeln!(
                    out,
                    "            let Ok(fv) = alloc_bigint(scope.vm(), &BigIntVal::from_u64(out_res.f_{})) else {{\n                return Err(Value::UNDEFINED);\n            }};",
                    fld.name
                );
            }
            _ => unreachable!("flat POD struct field checked by is_flat_pod_struct"),
        }
        let _ = writeln!(
            out,
            "            let h_fv = scope.root(fv);\n            let Ok(atom) = scope.vm().try_intern_atom(\"{}\") else {{\n                return Err(Value::UNDEFINED);\n            }};",
            fld.name
        );
        out.push_str(
            "            let obj_live = scope.get_ptr(h_obj);\n            let fv_live = scope.get(h_fv);\n            if put_own_prop_unchecked(scope.vm(), obj_live, atom, fv_live).is_err() {\n                return Err(Value::UNDEFINED);\n            }\n",
        );
    }
    out.push_str("            Ok(scope.get(h_obj))\n");
}

/// Rust SEAM ABI v3 POD/BigInt extraction helpers & one-line `install_leaf(vm)` auto-wiring (`LLP 0020.023 §1.2.5`).
pub(crate) const SEAM_V3_HELPERS_RS: &str = r#"const POD_ALLOWED_FLAGS: u32 =
    FLAG_REMEMBERED | FLAG_FROZEN | FLAG_IMMUTABLE_PROTO | FLAG_NON_EXTENSIBLE | FLAG_OBJ_NON_CONFIG;

#[inline]
fn extract_exact_i64(vm: &Vm, val: Value) -> Option<i64> {
    if !val.is_bigint() {
        return None;
    }
    let ptr = val.as_ptr()?;
    if ptr.is_null() {
        return None;
    }
    read_bigint(vm, ptr).to_i64_exact()
}

#[inline]
fn extract_exact_u64(vm: &Vm, val: Value) -> Option<u64> {
    if !val.is_bigint() {
        return None;
    }
    let ptr = val.as_ptr()?;
    if ptr.is_null() {
        return None;
    }
    let bi = read_bigint(vm, ptr);
    if bi.neg || bi.limbs.len() > 2 {
        return None;
    }
    let lo = bi.limbs.first().copied().unwrap_or(0) as u64;
    let hi = bi.limbs.get(1).copied().unwrap_or(0) as u64;
    Some(lo | (hi << 32))
}

#[inline]
fn extract_plain_pod_obj(vm: &Vm, val: Value) -> Option<(HeapPtr32, u32)> {
    if !val.is_object() {
        return None;
    }
    let ptr = val.as_ptr()?;
    if ptr.is_null() {
        return None;
    }
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) || (hdr.flags() & !POD_ALLOWED_FLAGS) != 0 {
        return None;
    }
    let obj = unsafe { &*(raw as *const ObjectCell) };
    if obj.proto != vm.roots.intrinsics.object_proto {
        return None;
    }
    Some((ptr, hdr.extra))
}

#[inline]
fn read_own_data_prop(vm: &Vm, obj: HeapPtr32, shape: u32, atom: u32) -> Option<Value> {
    let desc = vm.shapes.lookup(shape, atom)?;
    if (desc.attrs & PROP_ACCESSOR) != 0 {
        return None;
    }
    Some(read_own_slot(vm, obj, desc.slot))
}

#[inline]
fn seal_leaf_cell(vm: &mut Vm, ptr: HeapPtr32) {
    freeze_object(vm, ptr);
    unsafe {
        (*(vm.heap.ptr_to_raw(ptr) as *mut CellHeader)).meta |= FLAG_IMMUTABLE_PROTO;
    }
}

/// One-line host installation for `ibex-vm` embedders (`LLP 0020.023 §1.2.5`):
/// registers this module's named external native dispatcher (`IBS0`-snapshot-safe) and installs
/// the frozen, immutable-prototype `globalThis["__ibx_leaf$<stem>"] = { hash, fns }` namespace.
pub fn install_leaf(vm: &mut Vm) -> Result<(), Value> {
    if vm.memory_exhausted() {
        vm.state.status = ibex_vm::abi::DISPATCH_OOM;
        return Err(Value::UNDEFINED);
    }
    let global_obj = vm.roots.intrinsics.global_obj;
    if global_obj.is_null() {
        return Err(vm.make_type_error("cannot install SEAM leaf: globalThis is null"));
    }
    let a_ns = vm.try_intern_atom(LEAF_DISPATCH_NAME).map_err(|_| Value::UNDEFINED)?;
    let g_hdr = unsafe { *(vm.heap.ptr_to_raw(global_obj) as *const CellHeader) };
    if g_hdr.kind() != Some(CellKind::Object) {
        return Err(vm.make_type_error("cannot install SEAM leaf: globalThis is not an object"));
    }
    let hash_hex = format!("{MODULE_CONTENT_HASH:016x}");
    if let Some(existing_desc) = vm.shapes.lookup(g_hdr.extra, a_ns) {
        // Idempotent if the exact same content hash is already installed; fail closed on collision!
        if (existing_desc.attrs & PROP_ACCESSOR) == 0 {
            let ex_v = read_own_slot(vm, global_obj, existing_desc.slot);
            if let Some(ex_ptr) = ex_v.as_ptr()
                && !ex_ptr.is_null()
                && let Ok(a_hash_chk) = vm.try_intern_atom("hash")
            {
                let ex_hdr = unsafe { *(vm.heap.ptr_to_raw(ex_ptr) as *const CellHeader) };
                if ex_hdr.kind() == Some(CellKind::Object)
                    && let Some(hv) = read_own_data_prop(vm, ex_ptr, ex_hdr.extra, a_hash_chk)
                    && as_ascii_str(vm, hv) == Some(hash_hex.as_str())
                {
                    return Ok(());
                }
            }
        }
        return Err(vm.make_type_error("SEAM leaf namespace already installed with different module hash"));
    }
    if g_hdr.is_frozen_cell() || (g_hdr.flags() & FLAG_NON_EXTENSIBLE) != 0 {
        return Err(vm.make_type_error("cannot install SEAM leaf on frozen/non-extensible globalThis"));
    }

    let mod_id = register_named_external_native(vm, LEAF_DISPATCH_NAME, dispatch);
    let mut scope = vm.root_scope();
    let fns_cap = (LEAF_EXPORTS.len().max(1) as u16).min(64);
    let fns_ptr = alloc_object_with_proto(scope.vm(), HeapPtr32::NULL, fns_cap)
        .map_err(|_| Value::UNDEFINED)?;
    let h_fns = scope.root(Value::from_object(fns_ptr));
    for (op_idx, &name) in LEAF_EXPORTS.iter().enumerate() {
        let fn_ptr = alloc_external_native_method(scope.vm(), name, mod_id, op_idx as u16)
            .map_err(|_| Value::UNDEFINED)?;
        let h_fn = scope.root(Value::from_object(fn_ptr));
        let fn_live = scope.get_ptr(h_fn);
        seal_leaf_cell(scope.vm(), fn_live);
        let atom = scope.vm().try_intern_atom(name).map_err(|_| Value::UNDEFINED)?;
        let fns_live = scope.get_ptr(h_fns);
        let fn_val = scope.get(h_fn);
        put_own_prop_unchecked(scope.vm(), fns_live, atom, fn_val)
            .map_err(|_| Value::UNDEFINED)?;
    }
    let fns_live = scope.get_ptr(h_fns);
    seal_leaf_cell(scope.vm(), fns_live);

    let ns_ptr = alloc_object_with_proto(scope.vm(), HeapPtr32::NULL, 2)
        .map_err(|_| Value::UNDEFINED)?;
    let h_ns = scope.root(Value::from_object(ns_ptr));
    let hash_ptr = scope.vm().alloc_str(&hash_hex).map_err(|_| Value::UNDEFINED)?;
    let h_hash = scope.root(Value::from_string(hash_ptr));
    let a_hash = scope.vm().try_intern_atom("hash").map_err(|_| Value::UNDEFINED)?;
    let a_fns = scope.vm().try_intern_atom("fns").map_err(|_| Value::UNDEFINED)?;
    let ns_live = scope.get_ptr(h_ns);
    let hash_val = scope.get(h_hash);
    put_own_prop_unchecked(scope.vm(), ns_live, a_hash, hash_val)
        .map_err(|_| Value::UNDEFINED)?;
    let ns_live = scope.get_ptr(h_ns);
    let fns_val = scope.get(h_fns);
    put_own_prop_unchecked(scope.vm(), ns_live, a_fns, fns_val)
        .map_err(|_| Value::UNDEFINED)?;
    let ns_live = scope.get_ptr(h_ns);
    seal_leaf_cell(scope.vm(), ns_live);

    let global_obj = scope.vm().roots.intrinsics.global_obj;
    let ns_val = scope.get(h_ns);
    put_own_prop_with_attrs(scope.vm(), global_obj, a_ns, ns_val, 0)
        .map_err(|_| Value::UNDEFINED)?;
    scope.vm().invalidate_all_pics();
    Ok(())
}

"#;

/// Emit `.seam.mjs` exports for a single exported function `f`, including:
/// - Single-snapshot `ViewBundle<T>` flattening (`LLP 0020.023 §1.2.3`, Fable #3),
/// - Re-exported `<fn>_max_out(...)` sizing helpers,
/// - Explicit `<fn>_utf8(...)` UTF-8 convenience wrapper when `f` has a single `maxOut(out, ...)`
///   targeting a top-level `Out<Uint8Array>` parameter and returns `i32` (`LLP 0020.023 §1.2.4`).
pub(crate) fn emit_seam_js_export_fn(
    f: &Function,
    exp: &str,
    needs_utf8_helper: &mut bool,
    out: &mut String,
) {
    let name = &f.name;
    let _ = writeln!(
        out,
        "const __ibx_raw_{name} = __ibxFns && typeof __ibxFns.{name} === \"function\" ? __ibxFns.{name} : undefined;"
    );
    let raw_arg_expr = |pid: crate::ir::LocalId, expr: &str| -> String {
        if matches!(f.locals[pid.0 as usize].ty, Ty::SlabView(_)) {
            format!("({expr} instanceof Uint8Array ? {expr} : ({expr} && {expr}._ibxRaw ? {expr}._ibxRaw : {expr}))")
        } else {
            expr.to_owned()
        }
    };
    if f.bundle_params.is_empty() {
        let params: Vec<String> = f
            .params
            .iter()
            .map(|&pid| f.locals[pid.0 as usize].name.clone())
            .collect();
        let raw_args: Vec<String> = f
            .params
            .iter()
            .zip(&params)
            .map(|(&pid, p)| raw_arg_expr(pid, p))
            .collect();
        let plist = params.join(", ");
        let rlist = raw_args.join(", ");
        let comma = if params.is_empty() { "" } else { ", " };
        let _ = writeln!(
            out,
            "{exp}const {name} = __ibx_raw_{name} ? function {name}({plist}) {{ const __r = __ibx_raw_{name}(__IBX_DECLINE{comma}{rlist}); return __r === __IBX_DECLINE ? __ibxImpl.{name}({plist}) : __r; }} : __ibxImpl.{name};"
        );
    } else {
        // Single-snapshot `ViewBundle` flattening: read every bundle field ONCE in declaration order,
        // dispatch flat views to native leaf, and fall back to flat `__ibxImpl.__ibx_core_<fn>` on decline!
        let mut unpack_body = String::new();
        let (logical_names, flat_vars) =
            emit_js_single_snapshot_unpack(f, false, "  ", &mut unpack_body);
        let raw_flat: Vec<String> = f
            .params
            .iter()
            .zip(&flat_vars)
            .map(|(&pid, v)| raw_arg_expr(pid, v))
            .collect();
        let lplist = logical_names.join(", ");
        let fplist = flat_vars.join(", ");
        let rfplist = raw_flat.join(", ");
        let fcomma = if flat_vars.is_empty() { "" } else { ", " };
        let _ = writeln!(out, "{exp}function {name}({lplist}) {{");
        out.push_str(&unpack_body);
        let _ = writeln!(out, "  if (__ibx_raw_{name}) {{");
        let _ = writeln!(
            out,
            "    const __r = __ibx_raw_{name}(__IBX_DECLINE{fcomma}{rfplist});"
        );
        let _ = writeln!(out, "    if (__r !== __IBX_DECLINE) return __r;");
        out.push_str("  }\n");
        let _ = writeln!(out, "  return __ibxImpl.__ibx_core_{name}({fplist});");
        out.push_str("}\n");
    }

    // Export `<fn>_max_out(...)` sizing helpers!
    for spec in &f.max_out_specs {
        let helper = if f.max_out_specs.len() == 1 {
            format!("{name}_max_out")
        } else {
            format!("{name}_{}_max_out", spec.out_param_name)
        };
        let _ = writeln!(out, "{exp}const {helper} = __ibxImpl.{helper};");
    }

    // Emit explicit `<fn>_utf8(...)` convenience wrapper when `f` has a single `maxOut(out, ...)`
    // on a top-level `Out<Uint8Array>` param and returns `i32` written byte length!
    if f.max_out_specs.len() == 1 && f.ret_ty == Ty::I32 {
        let spec = &f.max_out_specs[0];
        let slots = logical_param_slots(f);
        let out_slot_pos = slots.iter().position(|s| {
            matches!(s, LogicalParamSlot::Single(idx)
                if *idx == spec.out_param_idx
                    && f.locals[f.params[*idx].0 as usize].ty == Ty::TypedArray(crate::types::TaKind::U8)
                    && matches!(f.locals[f.params[*idx].0 as usize].param_mode, ParamMode::Out | ParamMode::InOut))
        });
        if let Some(out_pos) = out_slot_pos {
            // Ensure every term in `spec.terms` references a top-level non-bundle, non-SlabView parameter
            // and collect exact `instanceof` guards so non-TypedArray args fail closed instead of coercing!
            let mut max_out_call_args = Vec::with_capacity(spec.terms.len());
            let mut param_guards: Vec<String> = Vec::new();
            let mut all_terms_ok = true;
            for term in &spec.terms {
                match term {
                    MaxOutTerm::ParamLen { param_idx, param_name, .. } => {
                        let is_top = slots.iter().any(|s| {
                            matches!(s, LogicalParamSlot::Single(i) if *i == *param_idx && *param_idx != spec.out_param_idx)
                        });
                        if !is_top {
                            all_terms_ok = false;
                            break;
                        }
                        let pty = f.locals[f.params[*param_idx].0 as usize].ty;
                        let ctor = match pty {
                            Ty::TypedArray(k) => k.js_name(),
                            Ty::BytesView | Ty::StrSlice => "Uint8Array",
                            _ => {
                                all_terms_ok = false;
                                break;
                            }
                        };
                        param_guards.push(format!(
                            "  if (!({param_name} instanceof {ctor})) throw new TypeError(\"expected {ctor} for {param_name}\");"
                        ));
                        max_out_call_args.push(format!("{param_name}.length"));
                    }
                    MaxOutTerm::ParamScalar { param_idx, param_name, .. } => {
                        let is_top = slots.iter().any(|s| {
                            matches!(s, LogicalParamSlot::Single(i) if *i == *param_idx && *param_idx != spec.out_param_idx)
                        });
                        if !is_top {
                            all_terms_ok = false;
                            break;
                        }
                        param_guards.push(format!(
                            "  if (typeof {param_name} !== \"number\" || !Number.isFinite({param_name})) throw new TypeError(\"expected finite number for {param_name}\");"
                        ));
                        max_out_call_args.push(param_name.clone());
                    }
                }
            }
            if all_terms_ok {
                *needs_utf8_helper = true;
                let mut wrapper_params = Vec::new();
                let mut call_args = Vec::new();
                for (si, slot) in slots.iter().enumerate() {
                    if si == out_pos {
                        call_args.push("__ibxOut".to_owned());
                    } else {
                        let pname = match slot {
                            LogicalParamSlot::Single(idx) => {
                                f.locals[f.params[*idx].0 as usize].name.clone()
                            }
                            LogicalParamSlot::Bundle(bp) => bp.name.clone(),
                        };
                        wrapper_params.push(pname.clone());
                        call_args.push(pname);
                    }
                }
                let _ = writeln!(
                    out,
                    "{exp}function {name}_utf8({}) {{",
                    wrapper_params.join(", ")
                );
                for g in &param_guards {
                    let _ = writeln!(out, "{g}");
                }
                let _ = writeln!(
                    out,
                    "  const __ibxCap = {name}_max_out({});",
                    max_out_call_args.join(", ")
                );
                out.push_str(
                    "  if (!(Number.isInteger(__ibxCap) && __ibxCap >= 0 && __ibxCap <= 0x7fffffff)) throw new RangeError(\"invalid maxOut capacity\");\n",
                );
                out.push_str("  const __ibxOut = new Uint8Array(__ibxCap);\n");
                let _ = writeln!(out, "  const __ibxN = {name}({});", call_args.join(", "));
                out.push_str("  if (__ibxN < 0) return null;\n");
                out.push_str("  return __ibxDecodeUtf8(__ibxOut, __ibxN);\n");
                out.push_str("}\n");
            }
        }
    }
}

/// Strict WHATWG UTF-8 decoder (with optional native `TextDecoder` fast path) used by `<fn>_utf8(...)`
/// in `.seam.mjs`. Rejects overlong sequences, UTF-16 surrogates, out-of-range code points (> U+10FFFF),
/// and invalid continuation bytes with WHATWG maximal-subpart U+FFFD replacement (`LLP 0020.023 §1.2.4`).
pub(crate) const SEAM_UTF8_HELPER_JS: &str = r#"const __ibxTd = typeof TextDecoder === "function" ? new TextDecoder() : null;
function __ibxDecodeUtf8(buf, n) {
  const len = n > buf.length ? buf.length : n;
  if (__ibxTd) return __ibxTd.decode(buf.subarray(0, len));
  let s = "";
  let i = 0;
  while (i < len) {
    const b0 = buf[i];
    if (b0 < 0x80) {
      s += String.fromCharCode(b0);
      i += 1;
    } else if (b0 >= 0xc2 && b0 <= 0xdf) {
      if (i + 1 < len && (buf[i + 1] & 0xc0) === 0x80) {
        s += String.fromCharCode(((b0 & 0x1f) << 6) | (buf[i + 1] & 0x3f));
        i += 2;
      } else {
        s += "\ufffd";
        i += 1;
      }
    } else if (b0 >= 0xe0 && b0 <= 0xef) {
      const lo = b0 === 0xe0 ? 0xa0 : 0x80;
      const hi = b0 === 0xed ? 0x9f : 0xbf;
      if (i + 1 < len && buf[i + 1] >= lo && buf[i + 1] <= hi) {
        if (i + 2 < len && (buf[i + 2] & 0xc0) === 0x80) {
          const cp = ((b0 & 0x0f) << 12) | ((buf[i + 1] & 0x3f) << 6) | (buf[i + 2] & 0x3f);
          s += String.fromCharCode(cp);
          i += 3;
        } else {
          s += "\ufffd";
          i += 2;
        }
      } else {
        s += "\ufffd";
        i += 1;
      }
    } else if (b0 >= 0xf0 && b0 <= 0xf4) {
      const lo = b0 === 0xf0 ? 0x90 : 0x80;
      const hi = b0 === 0xf4 ? 0x8f : 0xbf;
      if (i + 1 < len && buf[i + 1] >= lo && buf[i + 1] <= hi) {
        if (i + 2 < len && (buf[i + 2] & 0xc0) === 0x80) {
          if (i + 3 < len && (buf[i + 3] & 0xc0) === 0x80) {
            const cp = (((b0 & 0x07) << 18) | ((buf[i + 1] & 0x3f) << 12) | ((buf[i + 2] & 0x3f) << 6) | (buf[i + 3] & 0x3f)) - 0x10000;
            s += String.fromCharCode(0xd800 + (cp >> 10), 0xdc00 + (cp & 0x3ff));
            i += 4;
          } else {
            s += "\ufffd";
            i += 3;
          }
        } else {
          s += "\ufffd";
          i += 2;
        }
      } else {
        s += "\ufffd";
        i += 1;
      }
    } else {
      s += "\ufffd";
      i += 1;
    }
  }
  return s;
}
"#;

/// Collect all exported symbols that `__ibxImpl` in `.seam.mjs` must return (including
/// `__ibx_core_<fn>` for bundled exports and `<fn>_max_out` sizing helpers).
pub(crate) fn collect_seam_impl_exports(module: &Module) -> Vec<String> {
    let mut names = Vec::new();
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        names.push(f.name.clone());
        if !f.bundle_params.is_empty() {
            names.push(format!("__ibx_core_{}", f.name));
        }
        for spec in &f.max_out_specs {
            let helper = if f.max_out_specs.len() == 1 {
                format!("{}_max_out", f.name)
            } else {
                format!("{}_{}_max_out", f.name, spec.out_param_name)
            };
            names.push(helper);
        }
    }
    names
}
