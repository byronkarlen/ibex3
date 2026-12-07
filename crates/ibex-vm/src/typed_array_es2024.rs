//! ES2024 `TypedArray` species creation, integer-indexed exotic object semantics
//! (`CanonicalNumericIndexString`, `[[GetOwnProperty]]`, `[[DefineOwnProperty]]`, `[[HasProperty]]`,
//! `[[Delete]]`), `TypedArray.from` / `TypedArray.of` with custom `this` constructors and BigInt
//! support, and `TypedArray.prototype.toLocaleString`.

use crate::coerce::{to_number, to_string_val};
use crate::collections::SYM_ITERATOR;
use crate::object::{get_prop_result, to_int32};
use crate::string::js_f64_to_string;
use crate::typed_array::{
    alloc_typed_array, is_typed_array_detached, require_typed_array, ta_resolve_bytes,
    typed_array_effective_len, typed_array_elem_size, typed_array_get_val,
    typed_array_kind_from_u16, typed_array_set_val,
};
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, DoubleArrayCell, ElementsKind, TypedArrayCell, TypedArrayKind,
};
use ibex_value::{HeapPtr32, Value};

#[inline]
pub fn is_bigint_ta_kind(kind: TypedArrayKind) -> bool {
    matches!(kind, TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64)
}

/// ES2024 §7.1.21 `CanonicalNumericIndexString(argument)`.
#[inline]
pub fn canonical_numeric_index_string(s: &str) -> Option<f64> {
    if s == "-0" {
        return Some(-0.0);
    }
    if s.is_empty() {
        return None;
    }
    let first = s.as_bytes()[0];
    if !first.is_ascii_digit() && first != b'-' && first != b'N' && first != b'I' {
        return None;
    }
    let n = crate::string::js_str_to_f64(s);
    if js_f64_to_string(n) == s {
        Some(n)
    } else {
        None
    }
}

/// ES2024 §10.4.5.9 `IsValidIntegerIndex(O, index)` returning valid `usize` index if in bounds.
#[inline]
pub fn valid_ta_index(vm: &Vm, ta_ptr: HeapPtr32, n: f64) -> Option<usize> {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        return None;
    }
    if !n.is_finite() || n.fract() != 0.0 || n < 0.0 || (n == 0.0 && n.is_sign_negative()) {
        return None;
    }
    let len = crate::typed_array::typed_array_effective_len(vm, ta);
    let idx = n as usize;
    if idx < len { Some(idx) } else { None }
}

/// Look up the intrinsic TypedArray constructor function for `kind` (never touches `globalThis`).
pub fn default_ta_ctor(vm: &mut Vm, kind: TypedArrayKind) -> Value {
    let intr = &vm.roots.intrinsics;
    let ptr = match kind {
        TypedArrayKind::Uint8 => intr.uint8_array_ctor,
        TypedArrayKind::Int8 => intr.extra_ta_ctors[0],
        TypedArrayKind::Uint8Clamped => intr.extra_ta_ctors[1],
        TypedArrayKind::Int16 => intr.extra_ta_ctors[2],
        TypedArrayKind::Uint16 => intr.extra_ta_ctors[3],
        TypedArrayKind::Int32 => intr.int32_array_ctor,
        TypedArrayKind::Uint32 => intr.extra_ta_ctors[4],
        TypedArrayKind::Float32 => intr.extra_ta_ctors[5],
        TypedArrayKind::Float64 => intr.float64_array_ctor,
        TypedArrayKind::BigInt64 => intr.extra_ta_ctors[6],
        TypedArrayKind::BigUint64 => intr.extra_ta_ctors[7],
    };
    Value::from_object(ptr)
}

/// ES2024 §23.2.4.1 `TypedArrayCreate(constructor, argumentList)`:
/// constructs via `constructor`, validates the result is a non-detached TypedArray, and checks
/// `len >= required_len` when `argumentList` is `[length]`.
pub fn typed_array_create(
    vm: &mut Vm,
    ctor: Value,
    args: &[Value],
    required_len: Option<usize>,
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_ctor = scope.root(ctor);
    let h_args = scope.root_slice(args);
    let c = scope.get(h_ctor);
    let live_args = scope.slice_to_vec(h_args);
    let obj = crate::es2024_wave2::construct_value(scope.vm(), c, &live_args)?;
    let (_, _, len) = require_typed_array(scope.vm(), obj, "TypedArrayCreate")?;
    if let Some(req) = required_len
        && len < req
    {
        return Err(scope
            .vm()
            .make_type_error("Derived TypedArray constructor created an array that is too small"));
    }
    Ok(obj)
}

/// ES2024 §23.2.4.2 `TypedArraySpeciesCreate(exemplar, argumentList)`.
pub fn typed_array_species_create(
    vm: &mut Vm,
    exemplar: Value,
    kind: TypedArrayKind,
    args: &[Value],
    required_len: Option<usize>,
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_ex = scope.root(exemplar);
    let h_args = scope.root_slice(args);
    let def_ctor = default_ta_ctor(scope.vm(), kind);
    let h_def = scope.root(def_ctor);
    let ex = scope.get(h_ex);
    let c = crate::regexp_es2024::species_constructor(scope.vm(), ex, def_ctor)?;
    let live_args = scope.slice_to_vec(h_args);
    let result = if c == scope.get(h_def)
        && live_args.len() == 1
        && let Some(len) = required_len
    {
        let ta = alloc_typed_array(scope.vm(), kind, len)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        Value::from_object(ta)
    } else {
        typed_array_create(scope.vm(), c, &live_args, required_len)?
    };
    let (_, res_kind, _) = require_typed_array(scope.vm(), result, "TypedArraySpeciesCreate")?;
    if is_bigint_ta_kind(kind) != is_bigint_ta_kind(res_kind) {
        return Err(scope
            .vm()
            .make_type_error("Cannot mix BigInt and other types, use explicit conversions"));
    }
    Ok(result)
}

/// ES2024 §10.4.5.1 `[[GetOwnProperty]]` for `TypedArray`.
pub fn ta_get_own_prop_desc(vm: &mut Vm, ta_ptr: HeapPtr32, key: Value) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_ta = scope.root(Value::from_object(ta_ptr));
    let h_key = scope.root(key);
    let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key)?;
    let name = scope.vm_ref().roots.atoms.get_str(atom).to_owned();
    if let Some(n) = canonical_numeric_index_string(&name) {
        let ptr = scope.get_ptr(h_ta);
        let Some(idx) = valid_ta_index(scope.vm_ref(), ptr, n) else {
            return Ok(Value::UNDEFINED);
        };
        let val = typed_array_get_val(scope.vm(), ptr, idx)?;
        return make_ta_desc(scope.vm(), val);
    }
    let ptr = scope.get_ptr(h_ta);
    let props = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const TypedArrayCell)).props };
    if props.is_null() {
        return Ok(Value::UNDEFINED);
    }
    let kv = scope.get(h_key);
    crate::descriptor::builtin_get_own_property_descriptor(
        scope.vm(),
        Value::from_object(props),
        kv,
    )
}

fn make_ta_desc(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_v = scope.root(val);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let obj = crate::object::alloc_object_with_proto(scope.vm(), op, 4)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_o = scope.root(Value::from_object(obj));
    let a_val = scope.vm().roots.atoms.intern("value");
    let a_w = scope.vm().roots.atoms.intern("writable");
    let a_e = scope.vm().roots.atoms.intern("enumerable");
    let a_c = scope.vm().roots.atoms.intern("configurable");
    let op_ptr = scope.get_ptr(h_o);
    let vv = scope.get(h_v);
    let _ = crate::object::put_own_prop_unchecked(scope.vm(), op_ptr, a_val, vv);
    let op_ptr = scope.get_ptr(h_o);
    let _ = crate::object::put_own_prop_unchecked(scope.vm(), op_ptr, a_w, Value::TRUE);
    let op_ptr = scope.get_ptr(h_o);
    let _ = crate::object::put_own_prop_unchecked(scope.vm(), op_ptr, a_e, Value::TRUE);
    let op_ptr = scope.get_ptr(h_o);
    let _ = crate::object::put_own_prop_unchecked(scope.vm(), op_ptr, a_c, Value::TRUE);
    Ok(scope.get(h_o))
}

/// ES2024 §10.4.5.3 `[[DefineOwnProperty]]` for `TypedArray`.
/// Returns `Ok(true)` if defined, `Ok(false)` if rejected per exotic rules, `Err(e)` on abrupt coercion.
pub fn ta_define_own_prop(
    vm: &mut Vm,
    ta_ptr: HeapPtr32,
    key: Value,
    desc: Value,
) -> Result<bool, Value> {
    let mut scope = vm.root_scope();
    let h_ta = scope.root(Value::from_object(ta_ptr));
    let h_key = scope.root(key);
    let h_desc = scope.root(desc);
    let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key)?;
    let name = scope.vm_ref().roots.atoms.get_str(atom).to_owned();
    let Some(n) = canonical_numeric_index_string(&name) else {
        let ptr = scope.get_ptr(h_ta);
        let props = crate::object::ensure_aux_props(scope.vm(), ptr)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        if props.is_null() {
            return Ok(false);
        }
        let kv = scope.get(h_key);
        let dv = scope.get(h_desc);
        crate::descriptor::builtin_define_property(scope.vm(), Value::from_object(props), kv, dv)?;
        return Ok(true);
    };
    let ptr = scope.get_ptr(h_ta);
    let Some(idx) = valid_ta_index(scope.vm_ref(), ptr, n) else {
        return Ok(false);
    };
    // Parse descriptor fields (propagating getter errors)
    let dv = scope.get(h_desc);
    let a_get = scope.vm().roots.atoms.intern("get");
    let a_set = scope.vm().roots.atoms.intern("set");
    let a_val = scope.vm().roots.atoms.intern("value");
    let a_w = scope.vm().roots.atoms.intern("writable");
    let a_e = scope.vm().roots.atoms.intern("enumerable");
    let a_c = scope.vm().roots.atoms.intern("configurable");
    let has_get = crate::object::has_prop_by_atom(scope.vm(), dv, a_get);
    let has_set = crate::object::has_prop_by_atom(scope.vm(), dv, a_set);
    if has_get || has_set {
        let g = if has_get {
            get_prop_result(scope.vm(), dv, a_get, None)?
        } else {
            Value::UNDEFINED
        };
        let s = if has_set {
            get_prop_result(scope.vm(), dv, a_set, None)?
        } else {
            Value::UNDEFINED
        };
        if (!g.is_undefined() && !crate::proxy::is_callable(scope.vm_ref(), g))
            || (!s.is_undefined() && !crate::proxy::is_callable(scope.vm_ref(), s))
        {
            return Err(scope.vm().make_type_error("Getter/setter must be callable"));
        }
        return Ok(false);
    }
    let has_c = crate::object::has_prop_by_atom(scope.vm(), dv, a_c);
    let c_val = if has_c {
        let v = get_prop_result(scope.vm(), dv, a_c, None)?;
        unsafe { crate::string::value_to_bool(scope.vm_ref().heap.cage_base(), v) }
    } else {
        true
    };
    let has_e = crate::object::has_prop_by_atom(scope.vm(), dv, a_e);
    let e_val = if has_e {
        let v = get_prop_result(scope.vm(), dv, a_e, None)?;
        unsafe { crate::string::value_to_bool(scope.vm_ref().heap.cage_base(), v) }
    } else {
        true
    };
    let has_w = crate::object::has_prop_by_atom(scope.vm(), dv, a_w);
    let w_val = if has_w {
        let v = get_prop_result(scope.vm(), dv, a_w, None)?;
        unsafe { crate::string::value_to_bool(scope.vm_ref().heap.cage_base(), v) }
    } else {
        true
    };
    let has_v = crate::object::has_prop_by_atom(scope.vm(), dv, a_val);
    let val = if has_v {
        get_prop_result(scope.vm(), dv, a_val, None)?
    } else {
        Value::UNDEFINED
    };
    if !c_val || !e_val || !w_val {
        return Ok(false);
    }
    if has_v {
        let ptr = scope.get_ptr(h_ta);
        typed_array_set_val(scope.vm(), ptr, idx, val)?;
    }
    Ok(true)
}

/// Match `this_val` against the 11 intrinsic TypedArray constructors.
#[inline]
fn intrinsic_ta_ctor_kind(vm: &Vm, ctor: Value) -> Option<TypedArrayKind> {
    let ptr = ctor.as_ptr().filter(|_| ctor.is_object())?;
    let intr = &vm.roots.intrinsics;
    if ptr == intr.uint8_array_ctor {
        return Some(TypedArrayKind::Uint8);
    }
    if ptr == intr.int32_array_ctor {
        return Some(TypedArrayKind::Int32);
    }
    if ptr == intr.float64_array_ctor {
        return Some(TypedArrayKind::Float64);
    }
    let extra = &intr.extra_ta_ctors;
    if ptr == extra[0] {
        Some(TypedArrayKind::Int8)
    } else if ptr == extra[1] {
        Some(TypedArrayKind::Uint8Clamped)
    } else if ptr == extra[2] {
        Some(TypedArrayKind::Int16)
    } else if ptr == extra[3] {
        Some(TypedArrayKind::Uint16)
    } else if ptr == extra[4] {
        Some(TypedArrayKind::Uint32)
    } else if ptr == extra[5] {
        Some(TypedArrayKind::Float32)
    } else if ptr == extra[6] {
        Some(TypedArrayKind::BigInt64)
    } else if ptr == extra[7] {
        Some(TypedArrayKind::BigUint64)
    } else {
        None
    }
}

/// ES2024 `ToUint8Clamp(argument)` (round half to even).
#[inline]
fn to_uint8_clamp_f64(n: f64) -> u8 {
    if n.is_nan() || n <= 0.0 {
        return 0;
    }
    if n >= 255.0 {
        return 255;
    }
    let f = n.floor();
    let d = n - f;
    if d < 0.5 || (d == 0.5 && (f as u32) & 1 == 0) {
        f as u8
    } else {
        (f + 1.0) as u8
    }
}

/// Bulk-write a slice of `f64` values into a resolved non-BigInt TypedArray byte buffer.
///
/// # Safety
/// `dst_ptr` must be valid for `src.len() * typed_array_elem_size(dst_kind)` writable bytes.
unsafe fn write_f64_slice_to_ta_bytes(dst_kind: TypedArrayKind, src: &[f64], dst_ptr: *mut u8) {
    let n = src.len();
    if n == 0 {
        return;
    }
    match dst_kind {
        TypedArrayKind::Float64 => unsafe {
            core::ptr::copy_nonoverlapping(src.as_ptr() as *const u8, dst_ptr, n * 8);
        },
        TypedArrayKind::Float32 => {
            let dst = unsafe { core::slice::from_raw_parts_mut(dst_ptr, n * 4) };
            for (c, &x) in dst.as_chunks_mut::<4>().0.iter_mut().zip(src.iter()) {
                *c = (x as f32).to_le_bytes();
            }
        }
        TypedArrayKind::Uint8 => {
            let dst = unsafe { core::slice::from_raw_parts_mut(dst_ptr, n) };
            for (d, &x) in dst.iter_mut().zip(src.iter()) {
                *d = to_int32(x) as u8;
            }
        }
        TypedArrayKind::Int8 => {
            let dst = unsafe { core::slice::from_raw_parts_mut(dst_ptr, n) };
            for (d, &x) in dst.iter_mut().zip(src.iter()) {
                *d = to_int32(x) as i8 as u8;
            }
        }
        TypedArrayKind::Uint8Clamped => {
            let dst = unsafe { core::slice::from_raw_parts_mut(dst_ptr, n) };
            for (d, &x) in dst.iter_mut().zip(src.iter()) {
                *d = to_uint8_clamp_f64(x);
            }
        }
        TypedArrayKind::Int16 => {
            let dst = unsafe { core::slice::from_raw_parts_mut(dst_ptr, n * 2) };
            for (c, &x) in dst.as_chunks_mut::<2>().0.iter_mut().zip(src.iter()) {
                *c = (to_int32(x) as i16).to_le_bytes();
            }
        }
        TypedArrayKind::Uint16 => {
            let dst = unsafe { core::slice::from_raw_parts_mut(dst_ptr, n * 2) };
            for (c, &x) in dst.as_chunks_mut::<2>().0.iter_mut().zip(src.iter()) {
                *c = (to_int32(x) as u16).to_le_bytes();
            }
        }
        TypedArrayKind::Int32 => {
            let dst = unsafe { core::slice::from_raw_parts_mut(dst_ptr, n * 4) };
            for (c, &x) in dst.as_chunks_mut::<4>().0.iter_mut().zip(src.iter()) {
                *c = to_int32(x).to_le_bytes();
            }
        }
        TypedArrayKind::Uint32 => {
            let dst = unsafe { core::slice::from_raw_parts_mut(dst_ptr, n * 4) };
            for (c, &x) in dst.as_chunks_mut::<4>().0.iter_mut().zip(src.iter()) {
                *c = (to_int32(x) as u32).to_le_bytes();
            }
        }
        TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64 => {}
    }
}

/// Fast path for `TypedArray.prototype.set(jsArray, offset)` when `src` is a dense `PackedDouble`
/// JS array (returns `true` if handled, `false` to fall back to generic element iteration).
pub(crate) fn try_ta_set_from_packed_array(
    vm: &Vm,
    dst_ptr: HeapPtr32,
    dst_kind: TypedArrayKind,
    offset: usize,
    src_ptr: HeapPtr32,
    src_len: usize,
) -> bool {
    if is_bigint_ta_kind(dst_kind) {
        return false;
    }
    if src_len == 0 {
        return true;
    }
    unsafe {
        let ac = &*(vm.heap.ptr_to_raw(src_ptr) as *const ArrayCell);
        if ac.header.aux() != (ElementsKind::PackedDouble as u16)
            || !ac.props.is_null()
            || ac.storage.is_null()
        {
            return false;
        }
        let st_raw = vm.heap.ptr_to_raw(ac.storage);
        let da = &*(st_raw as *const DoubleArrayCell);
        if (da.len as usize) < src_len {
            return false;
        }
        let es = typed_array_elem_size(dst_kind);
        let d_cell = &*(vm.heap.ptr_to_raw(dst_ptr) as *const TypedArrayCell);
        let Some(dp) = ta_resolve_bytes(vm, d_cell, offset * es, src_len * es) else {
            return false;
        };
        let src_f64s = core::slice::from_raw_parts(
            st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64,
            src_len,
        );
        write_f64_slice_to_ta_bytes(dst_kind, src_f64s, dp);
        true
    }
}

/// Bulk fill `[start..end)` of any numeric or BigInt TypedArray in one EPT resolution.
pub(crate) fn ta_fill_range_fast(
    vm: &Vm,
    ta_ptr: HeapPtr32,
    kind: TypedArrayKind,
    start: usize,
    end: usize,
    num_val: f64,
    big_bits: u64,
) {
    let es = typed_array_elem_size(kind);
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    let eff_len = typed_array_effective_len(vm, ta);
    let clamped_end = end.min(eff_len);
    let count = clamped_end.saturating_sub(start);
    if count == 0 {
        return;
    }
    let Some(dp) = ta_resolve_bytes(vm, ta, start * es, count * es) else {
        return;
    };
    unsafe {
        match kind {
            TypedArrayKind::Uint8 => core::ptr::write_bytes(dp, to_int32(num_val) as u8, count),
            TypedArrayKind::Int8 => core::ptr::write_bytes(dp, to_int32(num_val) as i8 as u8, count),
            TypedArrayKind::Uint8Clamped => {
                core::ptr::write_bytes(dp, to_uint8_clamp_f64(num_val), count);
            }
            TypedArrayKind::Int16 => {
                let b = (to_int32(num_val) as i16).to_le_bytes();
                core::slice::from_raw_parts_mut(dp, count * 2).as_chunks_mut::<2>().0.fill(b);
            }
            TypedArrayKind::Uint16 => {
                let b = (to_int32(num_val) as u16).to_le_bytes();
                core::slice::from_raw_parts_mut(dp, count * 2).as_chunks_mut::<2>().0.fill(b);
            }
            TypedArrayKind::Int32 => {
                let b = to_int32(num_val).to_le_bytes();
                core::slice::from_raw_parts_mut(dp, count * 4).as_chunks_mut::<4>().0.fill(b);
            }
            TypedArrayKind::Uint32 => {
                let b = (to_int32(num_val) as u32).to_le_bytes();
                core::slice::from_raw_parts_mut(dp, count * 4).as_chunks_mut::<4>().0.fill(b);
            }
            TypedArrayKind::Float32 => {
                let b = (num_val as f32).to_le_bytes();
                core::slice::from_raw_parts_mut(dp, count * 4).as_chunks_mut::<4>().0.fill(b);
            }
            TypedArrayKind::Float64 => {
                let b = num_val.to_le_bytes();
                core::slice::from_raw_parts_mut(dp, count * 8).as_chunks_mut::<8>().0.fill(b);
            }
            TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64 => {
                let b = big_bits.to_le_bytes();
                core::slice::from_raw_parts_mut(dp, count * 8).as_chunks_mut::<8>().0.fill(b);
            }
        }
    }
}

/// ES2024 §23.2.2.1 `%TypedArray%.from(source [, mapfn [, thisArg]])` honoring `this` constructor,
/// `[Symbol.iterator]`, and BigInt TypedArrays.
pub fn builtin_typed_array_from_es2024(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    if !crate::es2024_ops::is_constructor(vm, this_val) {
        return Err(vm.make_type_error("TypedArray.from requires a constructor"));
    }
    let src = args.first().copied().unwrap_or(Value::UNDEFINED);
    let map_fn = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let this_arg = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let has_map = !map_fn.is_undefined();
    if has_map && !crate::proxy::is_callable(vm, map_fn) {
        return Err(vm.make_type_error("TypedArray.from mapFn is not a function"));
    }
    let mut scope = vm.root_scope();
    let h_ctor = scope.root(this_val);
    let h_src = scope.root(src);
    let h_map = scope.root(map_fn);
    let h_ta = scope.root(this_arg);

    if src.is_null() || src.is_undefined() {
        return Err(scope
            .vm()
            .make_type_error("Cannot convert undefined or null to object"));
    }
    let a_iter = scope
        .vm()
        .roots
        .atoms
        .intern_symbol(SYM_ITERATOR);
    let iter_fn = get_prop_result(scope.vm(), src, a_iter, None)?;

    // Fast path: intrinsic TypedArray constructor, no `mapFn`, unmodified built-in iterator on a
    // `TypedArray` or dense `PackedDouble` JS `Array`.
    if !has_map
        && let Some(dst_kind) = intrinsic_ta_ctor_kind(scope.vm_ref(), scope.get(h_ctor))
        && let Some(src_ptr) = scope.get(h_src).as_ptr().filter(|_| scope.get(h_src).is_object())
    {
        let src_hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(src_ptr) as *const CellHeader) };
        if src_hdr.kind() == Some(CellKind::TypedArray)
            && (crate::collections::is_intrinsic_native(
                scope.vm_ref(),
                iter_fn,
                crate::builtin_ids::BuiltinId::TypedArrayValues,
            ) || crate::collections::is_intrinsic_native(
                scope.vm_ref(),
                iter_fn,
                crate::builtin_ids::BuiltinId::ArrayValues,
            ))
            && let Some(src_kind) = typed_array_kind_from_u16(src_hdr.aux())
        {
            let (detached, src_len) = unsafe {
                let ta = &*(scope.vm_ref().heap.ptr_to_raw(src_ptr) as *const TypedArrayCell);
                (
                    is_typed_array_detached(scope.vm_ref(), ta),
                    typed_array_effective_len(scope.vm_ref(), ta),
                )
            };
            if !detached {
                if is_bigint_ta_kind(dst_kind) != is_bigint_ta_kind(src_kind) {
                    return Err(scope.vm().make_type_error(
                        "Cannot mix BigInt and other types, use explicit conversions",
                    ));
                }
                let out_ptr = alloc_typed_array(scope.vm(), dst_kind, src_len)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                let h_out = scope.root(Value::from_object(out_ptr));
                if src_len > 0 {
                    let sp = scope.get_ptr(h_src);
                    let dp = scope.get_ptr(h_out);
                    if src_kind == dst_kind {
                        let es = typed_array_elem_size(dst_kind);
                        let nbytes = src_len * es;
                        let vm_ref = scope.vm_ref();
                        let s_cell = unsafe { &*(vm_ref.heap.ptr_to_raw(sp) as *const TypedArrayCell) };
                        let d_cell = unsafe { &*(vm_ref.heap.ptr_to_raw(dp) as *const TypedArrayCell) };
                        if let (Some(sb), Some(db)) = (
                            ta_resolve_bytes(vm_ref, s_cell, 0, nbytes),
                            ta_resolve_bytes(vm_ref, d_cell, 0, nbytes),
                        ) {
                            unsafe { core::ptr::copy_nonoverlapping(sb, db, nbytes) };
                        }
                    } else if is_bigint_ta_kind(dst_kind) {
                        for k in 0..src_len {
                            let sp_live = scope.get_ptr(h_src);
                            let v = typed_array_get_val(scope.vm(), sp_live, k)?;
                            let dp_live = scope.get_ptr(h_out);
                            typed_array_set_val(scope.vm(), dp_live, k, v)?;
                        }
                    } else {
                        for k in 0..src_len {
                            let n = crate::typed_array::typed_array_get_f64(scope.vm_ref(), sp, k);
                            crate::typed_array::typed_array_set_f64(scope.vm_ref(), dp, k, n);
                        }
                    }
                }
                return Ok(scope.get(h_out));
            }
        } else if src_hdr.kind() == Some(CellKind::Array)
            && !is_bigint_ta_kind(dst_kind)
            && crate::collections::is_intrinsic_native(
                scope.vm_ref(),
                iter_fn,
                crate::builtin_ids::BuiltinId::ArrayValues,
            )
            && {
                let sv = scope.get(h_src);
                crate::iter_ops::builtin_is_fast_array(scope.vm(), &[sv]) == Value::TRUE
            }
        {
            let sp = scope.get_ptr(h_src);
            let is_packed_double = unsafe {
                let ac = &*(scope.vm_ref().heap.ptr_to_raw(sp) as *const ArrayCell);
                let l = ac.header.extra as usize;
                ac.header.aux() == (ElementsKind::PackedDouble as u16)
                    && ac.props.is_null()
                    && (l == 0
                        || (!ac.storage.is_null()
                            && (*(scope.vm_ref().heap.ptr_to_raw(ac.storage)
                                as *const DoubleArrayCell))
                                .len as usize
                                >= l))
            };
            if is_packed_double {
                let src_len = crate::array::array_len(scope.vm_ref(), sp);
                let out_ptr = alloc_typed_array(scope.vm(), dst_kind, src_len)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                let h_out = scope.root(Value::from_object(out_ptr));
                let sp_live = scope.get_ptr(h_src);
                let dp_live = scope.get_ptr(h_out);
                let _ = try_ta_set_from_packed_array(
                    scope.vm_ref(),
                    dp_live,
                    dst_kind,
                    0,
                    sp_live,
                    src_len,
                );
                return Ok(scope.get(h_out));
            }
        }
    }
    let items = if !iter_fn.is_undefined() && !iter_fn.is_null() {
        if !crate::proxy::is_callable(scope.vm_ref(), iter_fn) {
            return Err(scope
                .vm()
                .make_type_error("Symbol.iterator is not callable"));
        }
        let sv = scope.get(h_src);
        crate::collections::collect_iterable_with_method(scope.vm(), sv, iter_fn)?
    } else {
        let sv = scope.get(h_src);
        let obj = crate::es2024_ops::to_object(scope.vm(), sv)?;
        let h_obj = scope.root(obj);
        let len = crate::array_generic::to_length(scope.vm(), obj)?;
        let n = len.min(10_000_000) as usize;
        let mut out = Vec::with_capacity(n.min(256));
        for i in 0..n {
            let ov = scope.get(h_obj);
            let elem = crate::array_generic::elem_get(scope.vm(), ov, i as u64)?;
            out.push(elem);
        }
        out
    };
    let h_items = scope.root_slice(&items);
    let len = scope.slice_len(h_items);
    let c = scope.get(h_ctor);
    let target = typed_array_create(scope.vm(), c, &[Value::from_f64(len as f64)], Some(len))?;
    let h_tgt = scope.root(target);
    for k in 0..len {
        let mut v = scope.slice_get(h_items, k);
        if has_map {
            let mf = scope.get(h_map);
            let ta = scope.get(h_ta);
            v = scope
                .vm()
                .call_value(mf, ta, &[v, Value::from_f64(k as f64)])?;
        }
        let tp = scope.get_ptr(h_tgt);
        typed_array_set_val(scope.vm(), tp, k, v)?;
    }
    Ok(scope.get(h_tgt))
}

/// ES2024 §23.2.2.2 `%TypedArray%.of(...items)` honoring `this` constructor and BigInt TypedArrays.
pub fn builtin_typed_array_of_es2024(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    if !crate::es2024_ops::is_constructor(vm, this_val) {
        return Err(vm.make_type_error("TypedArray.of requires a constructor"));
    }
    let mut scope = vm.root_scope();
    let h_ctor = scope.root(this_val);
    let h_args = scope.root_slice(args);
    let len = args.len();
    let c = scope.get(h_ctor);
    let target = typed_array_create(scope.vm(), c, &[Value::from_f64(len as f64)], Some(len))?;
    let h_tgt = scope.root(target);
    for k in 0..len {
        let v = scope.slice_get(h_args, k);
        let tp = scope.get_ptr(h_tgt);
        typed_array_set_val(scope.vm(), tp, k, v)?;
    }
    Ok(scope.get(h_tgt))
}

/// ES2024 §23.2.3.29 `%TypedArray%.prototype.toLocaleString([locales [, options]])`.
pub fn builtin_typed_array_to_locale_string(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "toLocaleString")?;
    if len == 0 {
        let p = vm.get_empty_str().map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_args = scope.root_slice(args);
    let a_tls = scope.vm().roots.atoms.intern("toLocaleString");
    let mut parts = Vec::with_capacity(len.min(64));
    for i in 0..len {
        let ptr = scope.get_ptr(h_this);
        let elem = typed_array_get_val(scope.vm(), ptr, i)?;
        let h_el = scope.root(elem);
        let method = get_prop_result(scope.vm(), elem, a_tls, None)?;
        let el = scope.get(h_el);
        let live_args = scope.slice_to_vec(h_args);
        let res = scope.vm().call_value(method, el, &live_args)?;
        parts.push(to_string_val(scope.vm(), res)?);
    }
    let joined = parts.join(",");
    let sp = scope
        .vm()
        .alloc_str(&joined)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(Value::from_string(sp))
}

/// Fallible ES2024 relative index helper for TypedArray methods.
pub fn ta_relative_index(vm: &mut Vm, arg: Value, default: i64, len: i64) -> Result<i64, Value> {
    if arg.is_undefined() {
        return Ok(default);
    }
    let n = crate::string_es2024::to_integer_or_inf(vm, arg)?;
    if n.is_infinite() {
        return Ok(if n.is_sign_negative() { 0 } else { len });
    }
    let k = n as i64;
    if k < 0 {
        Ok((len + k).max(0))
    } else {
        Ok(k.min(len))
    }
}

/// ES2024 §10.4.5.4 `[[Get]]` for `TypedArray` (handles `CanonicalNumericIndexString`, own `props`, & BigInt).
pub fn ta_get_prop(
    vm: &mut Vm,
    receiver: Value,
    ptr: HeapPtr32,
    atom: u32,
    pic: Option<&mut crate::abi::Pic4>,
) -> Result<Value, Value> {
    if let Some(n) = canonical_numeric_index_string(vm.roots.atoms.get_str(atom)) {
        return match valid_ta_index(vm, ptr, n) {
            Some(idx) => typed_array_get_val(vm, ptr, idx),
            None => Ok(Value::UNDEFINED),
        };
    }
    let (props, proto) = unsafe {
        let ta = &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell);
        (ta.props, ta.proto)
    };
    if !props.is_null() {
        let ps = unsafe {
            (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell))
                .header
                .extra
        };
        if let Some(desc) = vm.shapes.lookup(ps, atom) {
            return crate::descriptor::read_own_prop_value(vm, receiver, props, desc);
        }
    }
    if atom == vm.wk.length
        || atom == vm.wk.byte_length
        || atom == vm.wk.byte_offset
        || atom == vm.wk.buffer
    {
        let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
        let detached = is_typed_array_detached(vm, ta);
        if props.is_null() && !detached && let Some(p) = pic {
            let pk = if atom == vm.wk.byte_length {
                crate::abi::PIC_TA_BYTE_LEN
            } else if atom == vm.wk.byte_offset {
                crate::abi::PIC_TA_BYTE_OFFSET
            } else if atom == vm.wk.buffer {
                crate::abi::PIC_TA_BUFFER
            } else {
                0
            };
            if pk != 0 {
                crate::object::insert_pic(
                    p,
                    crate::abi::PicEntry {
                        shape_id: crate::abi::SYNTH_SHAPE_TYPED_ARRAY,
                        aux_u32: 0,
                        slot: 0,
                        kind_epoch: crate::abi::PicEntry::pack_kind_epoch(pk, 0),
                    },
                );
            }
        }
        if atom == vm.wk.length {
            return Ok(Value::from_f64(
                crate::typed_array::typed_array_effective_len(vm, ta) as f64,
            ));
        }
        if atom == vm.wk.byte_length {
            return Ok(Value::from_f64(
                crate::typed_array::typed_array_effective_byte_len(vm, ta) as f64,
            ));
        }
        if atom == vm.wk.byte_offset {
            return Ok(Value::from_f64(if detached {
                0.0
            } else {
                ta.byte_offset as f64
            }));
        }
        return Ok(Value::from_object(ta.buffer));
    }
    crate::object::get_prop_result(vm, Value::from_object(proto), atom, None)
}

/// ES2024 §10.4.5.5 `[[Set]]` for `TypedArray`.
pub fn ta_put_prop(vm: &mut Vm, ptr: HeapPtr32, atom: u32, val: Value) -> Result<(), Value> {
    if let Some(n) = canonical_numeric_index_string(vm.roots.atoms.get_str(atom)) {
        let Some(idx) = valid_ta_index(vm, ptr, n) else {
            return Ok(());
        };
        return typed_array_set_val(vm, ptr, idx, val);
    }
    let mut scope = vm.root_scope();
    let h_ta = scope.root(Value::from_object(ptr));
    let h_val = scope.root(val);
    let props = crate::object::ensure_aux_props(scope.vm(), ptr)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    if props.is_null() {
        return Err(scope
            .vm()
            .make_type_error("Cannot mutate frozen TypedArray"));
    }
    let _ = scope.get(h_ta);
    let vv = scope.get(h_val);
    crate::object::put_prop_with_ic(scope.vm(), Value::from_object(props), atom, vv, None)
}

/// ES2024 §10.4.5.2 `[[HasProperty]]` for `TypedArray` (returns `Some(bool)` for canonical numeric index
/// or own property, `None` to continue prototype chain).
#[inline]
pub fn ta_has_prop_numeric(vm: &Vm, ptr: HeapPtr32, atom: u32) -> Option<bool> {
    if let Some(n) = canonical_numeric_index_string(vm.roots.atoms.get_str(atom)) {
        return Some(valid_ta_index(vm, ptr, n).is_some());
    }
    let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell)).props };
    if !props.is_null() {
        let ps = unsafe {
            (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell))
                .header
                .extra
        };
        if vm.shapes.lookup(ps, atom).is_some() {
            return Some(true);
        }
    }
    None
}

/// ES2024 §10.4.5.6 `[[Delete]]` for `TypedArray`.
pub fn ta_delete_prop(vm: &mut Vm, ptr: HeapPtr32, atom: u32) -> bool {
    if let Some(n) = canonical_numeric_index_string(vm.roots.atoms.get_str(atom)) {
        return valid_ta_index(vm, ptr, n).is_none();
    }
    let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell)).props };
    if !props.is_null() {
        return crate::object::delete_prop_by_atom(vm, Value::from_object(props), atom);
    }
    true
}

/// `[[Get]]` on `PromiseCell`: checks own `props` before walking `proto`.
pub fn promise_get_prop(
    vm: &mut Vm,
    receiver: Value,
    ptr: HeapPtr32,
    atom: u32,
    pic: Option<&mut crate::abi::Pic4>,
) -> Result<Value, Value> {
    let (props, proto) = unsafe {
        let p = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::PromiseCell);
        (p.props, p.proto)
    };
    if !props.is_null() {
        let ps = unsafe {
            (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell))
                .header
                .extra
        };
        if let Some(desc) = vm.shapes.lookup(ps, atom) {
            return crate::descriptor::read_own_prop_value(vm, receiver, props, desc);
        }
    }
    let synth = if props.is_null() && proto == vm.roots.intrinsics.promise_proto {
        crate::abi::SYNTH_SHAPE_PROMISE
    } else {
        0
    };
    crate::object::lookup_proto_chain(
        vm,
        receiver,
        proto,
        atom,
        if synth != 0 { pic } else { None },
        synth,
    )
}

/// Record `PIC_DATAVIEW_BYTE_LEN` when `slot_val` is `DataView.prototype.byteLength` getter.
#[inline]
pub fn try_record_dataview_byte_len_pic(
    vm: &Vm,
    receiver_shape: u32,
    slot_val: Value,
    pic: Option<&mut crate::abi::Pic4>,
) {
    if receiver_shape == 0 || receiver_shape != vm.state.dataview_shape_id {
        return;
    }
    let Some(p) = pic else { return };
    let (getter, _) = crate::descriptor::read_accessor_pair(vm, slot_val);
    let Some(gp) = getter.as_ptr().filter(|_| getter.is_object()) else {
        return;
    };
    let ghdr = unsafe { *(vm.heap.ptr_to_raw(gp) as *const ibex_heap::CellHeader) };
    if ghdr.kind() == Some(ibex_heap::CellKind::NativeFn)
        && ghdr.extra == crate::builtins::BuiltinId::DataViewGetByteLength as u32
    {
        let entry = crate::abi::PicEntry {
            shape_id: receiver_shape,
            aux_u32: 0,
            slot: 0,
            kind_epoch: crate::abi::PicEntry::pack_kind_epoch(
                crate::abi::PIC_DATAVIEW_BYTE_LEN,
                vm.shapes.proto_epoch,
            ),
        };
        for e in &mut p.entries {
            if e.shape_id == entry.shape_id || e.shape_id == 0 {
                *e = entry;
                return;
            }
        }
    }
}

/// `[[Set]]` on `PromiseCell`: stores own properties in `PromiseCell.props`.
pub fn promise_put_prop(vm: &mut Vm, ptr: HeapPtr32, atom: u32, val: Value) -> Result<(), Value> {
    let mut scope = vm.root_scope();
    let h_p = scope.root(Value::from_object(ptr));
    let h_val = scope.root(val);
    let props = crate::object::ensure_aux_props(scope.vm(), ptr)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    if props.is_null() {
        return Err(scope.vm().make_type_error("Cannot mutate frozen Promise"));
    }
    let _ = scope.get(h_p);
    let vv = scope.get(h_val);
    crate::object::put_prop_with_ic(scope.vm(), Value::from_object(props), atom, vv, None)
}

/// `[[Set]]` on `RegExpCell`: updates `lastIndex` (unless overridden/non-writable in `props`) or stores in `props`.
pub fn regexp_put_prop(vm: &mut Vm, ptr: HeapPtr32, atom: u32, val: Value) -> Result<(), Value> {
    let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell)).props };
    if vm.roots.atoms.get_str(atom) == "lastIndex" {
        if !props.is_null() {
            let ps = unsafe {
                (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell))
                    .header
                    .extra
            };
            if vm.shapes.lookup(ps, atom).is_some() {
                return crate::object::put_prop_with_ic(
                    vm,
                    Value::from_object(props),
                    atom,
                    val,
                    None,
                );
            }
        }
        return crate::regexp_js::set_regexp_last_index(vm, ptr, val)
            .map_err(|_| vm.make_range_error("out of memory"));
    }
    let mut scope = vm.root_scope();
    let h_re = scope.root(Value::from_object(ptr));
    let h_val = scope.root(val);
    let own_has = !props.is_null() && {
        let ps = unsafe {
            (*(scope.vm_ref().heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell))
                .header
                .extra
        };
        scope.vm_ref().shapes.lookup(ps, atom).is_some()
    };
    if !own_has {
        // Walk RegExp prototype chain for inherited accessors or non-writable data properties.
        let mut cur = unsafe {
            (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell)).proto
        };
        while !cur.is_null() {
            let raw = scope.vm_ref().heap.ptr_to_raw(cur);
            let hdr = unsafe { *(raw as *const CellHeader) };
            if hdr.kind() == Some(CellKind::Object) {
                if let Some(d) = scope.vm_ref().shapes.lookup(hdr.extra, atom) {
                    if (d.attrs & crate::shape::PROP_ACCESSOR) != 0 {
                        let slot_val = crate::object::read_own_slot(scope.vm_ref(), cur, d.slot);
                        let re_v = scope.get(h_re);
                        let vv = scope.get(h_val);
                        return crate::descriptor::invoke_setter(scope.vm(), re_v, slot_val, vv);
                    }
                    if (d.attrs & crate::shape::PROP_WRITABLE) == 0 {
                        return Err(scope
                            .vm()
                            .make_type_error("Cannot assign to read only property"));
                    }
                    break;
                }
                cur = unsafe { (*(raw as *const ibex_heap::ObjectCell)).proto };
            } else {
                break;
            }
        }
    }
    let re_p = scope.get_ptr(h_re);
    let props = crate::object::ensure_aux_props(scope.vm(), re_p)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    if props.is_null() {
        return Err(scope.vm().make_type_error("Cannot mutate frozen RegExp"));
    }
    let _ = scope.get(h_re);
    let vv = scope.get(h_val);
    crate::object::put_prop_with_ic(scope.vm(), Value::from_object(props), atom, vv, None)
}

#[allow(dead_code)]
fn _keep(
    _: fn(&mut Vm, Value) -> Result<f64, Value>,
    _: fn(&Vm, &TypedArrayCell) -> usize,
    _: fn(u16) -> Option<TypedArrayKind>,
    _: CellHeader,
    _: CellKind,
) {
    let _ = (
        to_number,
        to_int32,
        typed_array_effective_len,
        typed_array_kind_from_u16,
    );
}
