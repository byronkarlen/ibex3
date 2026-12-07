//! ES2024 `Atomics` namespace object (`load`, `store`, `add`, `sub`, `and`, `or`, `xor`,
//! `exchange`, `compareExchange`, `isLockFree`, `wait`, `waitAsync`, `notify`).
//!
//! @ref LLP 0012#5-atomicswait-atomicswaitasync-and-atomicsnotify — Atomics builtins

use crate::sab::to_index_u64;
use crate::waiter::{
    self, AsyncWaitOutcome, SyncWaitOutcome, WaitWidth,
};
use crate::{
    OP_ATOMICS_ADD, OP_ATOMICS_AND, OP_ATOMICS_CMPXCHG, OP_ATOMICS_EXCHANGE, OP_ATOMICS_IS_LOCK_FREE,
    OP_ATOMICS_LOAD, OP_ATOMICS_NOTIFY, OP_ATOMICS_OR, OP_ATOMICS_STORE, OP_ATOMICS_SUB,
    OP_ATOMICS_WAIT, OP_ATOMICS_WAIT_ASYNC, OP_ATOMICS_XOR, SharedMemHostState,
    drain_same_turn_ready,
};
use ibex_heap::{
    ArrayBufferCell, AtomicRmwOp, CellHeader, CellKind, FLAG_AB_SHARED, TypedArrayCell,
    TypedArrayKind,
};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::bigint::{BigIntVal, alloc_bigint, read_bigint};
use ibex_vm::collections::SYM_TO_STRING_TAG;
use ibex_vm::object::{
    alloc_object_with_proto, put_own_prop_unchecked, put_own_prop_with_attrs, to_int32,
};
use ibex_vm::shape::{PROP_CONFIGURABLE, PROP_WRITABLE};
use ibex_vm::typed_array::{
    is_bigint_typed_array, is_typed_array_detached, typed_array_effective_len,
    typed_array_elem_size, typed_array_kind_from_u16,
};
use ibex_vm::typed_array_shared::ta_shared_backing_and_range;
use ibex_vm::{Vm, VmError, alloc_external_native_method};
use std::sync::Arc;
use std::time::Duration;

const ATOMICS_METHODS: &[(&str, u16, u32)] = &[
    ("load", OP_ATOMICS_LOAD, 2),
    ("store", OP_ATOMICS_STORE, 3),
    ("add", OP_ATOMICS_ADD, 3),
    ("sub", OP_ATOMICS_SUB, 3),
    ("and", OP_ATOMICS_AND, 3),
    ("or", OP_ATOMICS_OR, 3),
    ("xor", OP_ATOMICS_XOR, 3),
    ("exchange", OP_ATOMICS_EXCHANGE, 3),
    ("compareExchange", OP_ATOMICS_CMPXCHG, 4),
    ("isLockFree", OP_ATOMICS_IS_LOCK_FREE, 1),
    ("wait", OP_ATOMICS_WAIT, 4),
    ("waitAsync", OP_ATOMICS_WAIT_ASYNC, 4),
    ("notify", OP_ATOMICS_NOTIFY, 3),
];

/// Install `globalThis.Atomics` with ES2024 descriptors and non-constructor methods.
pub(crate) fn install_atomics(vm: &mut Vm, mod_id: u16) -> Result<(), VmError> {
    let mut scope = vm.root_scope();
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let atomics_obj = alloc_object_with_proto(scope.vm(), op, 16).map_err(|_| VmError::OutOfMemory)?;
    let h_atomics = scope.root(Value::from_object(atomics_obj));
    let a_len = scope.vm().roots.atoms.intern("length");

    for &(name, op_id, arity) in ATOMICS_METHODS {
        let fn_ptr = alloc_external_native_method(scope.vm(), name, mod_id, op_id)
            .map_err(|_| VmError::OutOfMemory)?;
        let h_fn = scope.root(Value::from_object(fn_ptr));
        let fn_live = scope.get_ptr(h_fn);
        put_own_prop_with_attrs(
            scope.vm(),
            fn_live,
            a_len,
            Value::from_f64(arity as f64),
            PROP_CONFIGURABLE,
        )
        .map_err(|_| VmError::OutOfMemory)?;
        let atom = scope.vm().roots.atoms.intern(name);
        let obj_live = scope.get_ptr(h_atomics);
        let fn_v = scope.get(h_fn);
        put_own_prop_with_attrs(
            scope.vm(),
            obj_live,
            atom,
            fn_v,
            PROP_WRITABLE | PROP_CONFIGURABLE,
        )
        .map_err(|_| VmError::OutOfMemory)?;
    }

    // Atomics[Symbol.toStringTag] = "Atomics" (configurable only)
    let tag_s = scope.vm().alloc_str("Atomics").map_err(|_| VmError::OutOfMemory)?;
    let h_tag = scope.root(Value::from_string(tag_s));
    let a_tag = scope.vm().roots.atoms.intern_symbol(SYM_TO_STRING_TAG);
    let obj_live = scope.get_ptr(h_atomics);
    let tag_v = scope.get(h_tag);
    put_own_prop_with_attrs(scope.vm(), obj_live, a_tag, tag_v, PROP_CONFIGURABLE)
        .map_err(|_| VmError::OutOfMemory)?;

    // Install on globalThis (writable, configurable, non-enumerable)
    let g = scope.vm_ref().roots.intrinsics.global_obj;
    let a_atomics = scope.vm().roots.atoms.intern("Atomics");
    let atomics_v = scope.get(h_atomics);
    put_own_prop_with_attrs(
        scope.vm(),
        g,
        a_atomics,
        atomics_v,
        PROP_WRITABLE | PROP_CONFIGURABLE,
    )
    .map_err(|_| VmError::OutOfMemory)?;

    Ok(())
}

/// Validate `typedArray` per ES2024 `ValidateIntegerTypedArray(typedArray, waitable)`.
fn validate_integer_typed_array(
    vm: &mut Vm,
    ta_val: Value,
    waitable: bool,
) -> Result<(HeapPtr32, TypedArrayKind, usize, bool), Value> {
    let Some(ptr) = ta_val.as_ptr().filter(|_| ta_val.is_object()) else {
        return Err(vm.make_type_error("Atomics target must be an integer TypedArray"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::TypedArray) {
        return Err(vm.make_type_error("Atomics target must be an integer TypedArray"));
    }
    let Some(kind) = typed_array_kind_from_u16(hdr.aux()) else {
        return Err(vm.make_type_error("Invalid TypedArray kind"));
    };
    let allowed = if waitable {
        matches!(kind, TypedArrayKind::Int32 | TypedArrayKind::BigInt64)
    } else {
        matches!(
            kind,
            TypedArrayKind::Int8
                | TypedArrayKind::Uint8
                | TypedArrayKind::Int16
                | TypedArrayKind::Uint16
                | TypedArrayKind::Int32
                | TypedArrayKind::Uint32
                | TypedArrayKind::BigInt64
                | TypedArrayKind::BigUint64
        )
    };
    if !allowed {
        return Err(vm.make_type_error(if waitable {
            "Atomics wait/notify requires an Int32Array or BigInt64Array"
        } else {
            "Atomics requires an integer TypedArray"
        }));
    }
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        return Err(vm.make_type_error("Cannot perform Atomics operation on a detached buffer"));
    }
    let is_shared = !ta.buffer.is_null() && unsafe {
        let ab = &*(vm.heap.ptr_to_raw(ta.buffer) as *const ArrayBufferCell);
        (ab.header.flags() & FLAG_AB_SHARED) != 0
    };
    let len = typed_array_effective_len(vm, ta);
    Ok((ptr, kind, len, is_shared))
}

fn validate_atomic_access(vm: &mut Vm, index_val: Value, len: usize) -> Result<usize, Value> {
    let idx = to_index_u64(vm, index_val)?;
    if idx >= len as u64 {
        return Err(vm.make_range_error("Atomics index out of range"));
    }
    Ok(idx as usize)
}

fn to_integer_or_infinity(vm: &mut Vm, val: Value) -> Result<f64, Value> {
    let n = ibex_vm::coerce::to_number(vm, val)?;
    if n.is_nan() || n == 0.0 {
        Ok(0.0)
    } else if !n.is_finite() {
        Ok(n)
    } else {
        let t = n.trunc();
        Ok(if t == 0.0 { 0.0 } else { t })
    }
}

/// ES2024 `ToBigInt(value)` returning `(Value_as_BigInt, low_u64_twos_complement)`.
fn to_bigint_val_and_u64(vm: &mut Vm, val: Value) -> Result<(Value, u64), Value> {
    let prim = ibex_vm::coerce::to_primitive(vm, val, ibex_vm::coerce::PrimHint::Number)?;
    if prim.is_bigint() {
        let bi = read_bigint(vm, prim.as_ptr().unwrap());
        let lo = bi.limbs.first().copied().unwrap_or(0) as u64;
        let hi = bi.limbs.get(1).copied().unwrap_or(0) as u64;
        let mag = lo | (hi << 32);
        let u = if bi.neg { mag.wrapping_neg() } else { mag };
        return Ok((prim, u));
    }
    if prim.is_bool() {
        let u = if prim.as_bool() == Some(true) { 1u64 } else { 0u64 };
        let bi = alloc_bigint(vm, &BigIntVal::from_u64(u))
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok((bi, u));
    }
    if prim.is_string() {
        let s = unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, prim.as_ptr().unwrap()) };
        if let Some(bi_val) = ibex_vm::coerce::parse_js_string_to_bigint(&s) {
            let lo = bi_val.limbs.first().copied().unwrap_or(0) as u64;
            let hi = bi_val.limbs.get(1).copied().unwrap_or(0) as u64;
            let mag = lo | (hi << 32);
            let u = if bi_val.neg { mag.wrapping_neg() } else { mag };
            let bi = alloc_bigint(vm, &bi_val)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            return Ok((bi, u));
        }
        return Err(vm.make_syntax_error("Cannot convert string to a BigInt"));
    }
    Err(vm.make_type_error("Cannot convert value to a BigInt"))
}

fn bits_to_js_value(vm: &mut Vm, kind: TypedArrayKind, raw: u64) -> Result<Value, Value> {
    match kind {
        TypedArrayKind::Int8 => Ok(Value::from_f64((raw as u8 as i8) as f64)),
        TypedArrayKind::Uint8 => Ok(Value::from_f64((raw as u8) as f64)),
        TypedArrayKind::Int16 => Ok(Value::from_f64((raw as u16 as i16) as f64)),
        TypedArrayKind::Uint16 => Ok(Value::from_f64((raw as u16) as f64)),
        TypedArrayKind::Int32 => Ok(Value::from_f64((raw as u32 as i32) as f64)),
        TypedArrayKind::Uint32 => Ok(Value::from_f64((raw as u32) as f64)),
        TypedArrayKind::BigInt64 => alloc_bigint(vm, &BigIntVal::from_i64(raw as i64))
            .map_err(|_| vm.make_range_error("Out of memory")),
        TypedArrayKind::BigUint64 => alloc_bigint(vm, &BigIntVal::from_u64(raw))
            .map_err(|_| vm.make_range_error("Out of memory")),
        _ => Err(vm.make_type_error("Atomics requires an integer TypedArray")),
    }
}

/// Resolve an element pointer on a non-shared `ArrayBuffer` `TypedArray`, checking detachment
/// and bounds AFTER argument coercions (which could have detached or resized a non-shared AB!).
fn resolve_non_shared_elem_ro(
    vm: &mut Vm,
    ta_ptr: HeapPtr32,
    kind: TypedArrayKind,
    idx: usize,
) -> Result<*const u8, Value> {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        return Err(vm.make_type_error("Cannot perform Atomics operation on a detached buffer"));
    }
    if idx >= typed_array_effective_len(vm, ta) {
        return Err(vm.make_range_error("Atomics index out of range"));
    }
    let es = typed_array_elem_size(kind);
    let Some((buf_ptr, buf_len)) = vm.heap.ept.resolve_buffer_ro(ta.ept_handle) else {
        return Err(vm.make_type_error("Cannot perform Atomics operation on a detached buffer"));
    };
    let start = (ta.byte_offset as usize)
        .checked_add(idx * es)
        .ok_or_else(|| vm.make_range_error("Atomics index out of range"))?;
    let end = start
        .checked_add(es)
        .ok_or_else(|| vm.make_range_error("Atomics index out of range"))?;
    if end > buf_len {
        return Err(vm.make_range_error("Atomics index out of range"));
    }
    Ok(unsafe { buf_ptr.add(start) })
}

fn resolve_non_shared_elem_rw(
    vm: &mut Vm,
    ta_ptr: HeapPtr32,
    kind: TypedArrayKind,
    idx: usize,
) -> Result<*mut u8, Value> {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        return Err(vm.make_type_error("Cannot perform Atomics operation on a detached buffer"));
    }
    if vm.heap.ept.is_readonly_buffer(ta.ept_handle) {
        return Err(vm.make_type_error("Cannot modify read-only shared ArrayBuffer"));
    }
    if idx >= typed_array_effective_len(vm, ta) {
        return Err(vm.make_range_error("Atomics index out of range"));
    }
    let es = typed_array_elem_size(kind);
    let Some((buf_ptr, buf_len)) = vm.heap.ept.resolve_buffer_rw(ta.ept_handle) else {
        return Err(vm.make_type_error("Cannot perform Atomics operation on a detached buffer"));
    };
    let start = (ta.byte_offset as usize)
        .checked_add(idx * es)
        .ok_or_else(|| vm.make_range_error("Atomics index out of range"))?;
    let end = start
        .checked_add(es)
        .ok_or_else(|| vm.make_range_error("Atomics index out of range"))?;
    if end > buf_len {
        return Err(vm.make_range_error("Atomics index out of range"));
    }
    Ok(unsafe { buf_ptr.add(start) })
}

/// `Atomics.load(typedArray, index)`
pub(crate) fn builtin_atomics_load(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let ta_v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let idx_v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_ta = scope.root(ta_v);
    let h_idx = scope.root(idx_v);
    let ta_live = scope.get(h_ta);
    let (_, kind, len, _) = validate_integer_typed_array(scope.vm(), ta_live, false)?;
    let idx_live = scope.get(h_idx);
    let idx = validate_atomic_access(scope.vm(), idx_live, len)?;
    let ta_ptr = scope.get_ptr(h_ta);
    let es = typed_array_elem_size(kind);
    let raw: u64 = if let Some((backing, base_off, _)) =
        ta_shared_backing_and_range(scope.vm_ref(), ta_ptr)
    {
        let off = base_off + idx * es;
        match es {
            1 => backing.load_seqcst_u8(off).unwrap_or(0) as u64,
            2 => backing.load_seqcst_u16(off).unwrap_or(0) as u64,
            4 => backing.load_seqcst_u32(off).unwrap_or(0) as u64,
            8 => backing.load_seqcst_u64(off).unwrap_or(0),
            _ => 0,
        }
    } else {
        let p = resolve_non_shared_elem_ro(scope.vm(), ta_ptr, kind, idx)?;
        unsafe {
            match es {
                1 => *p as u64,
                2 => core::ptr::read_unaligned(p as *const u16) as u64,
                4 => core::ptr::read_unaligned(p as *const u32) as u64,
                8 => core::ptr::read_unaligned(p as *const u64),
                _ => 0,
            }
        }
    };
    bits_to_js_value(scope.vm(), kind, raw)
}

/// `Atomics.store(typedArray, index, value)`
pub(crate) fn builtin_atomics_store(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let ta_v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let idx_v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let val_v = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_ta = scope.root(ta_v);
    let h_idx = scope.root(idx_v);
    let h_val = scope.root(val_v);
    let ta_live = scope.get(h_ta);
    let (_, kind, len, _) = validate_integer_typed_array(scope.vm(), ta_live, false)?;
    let idx_live = scope.get(h_idx);
    let idx = validate_atomic_access(scope.vm(), idx_live, len)?;

    let (ret_val, bits_u64) = if is_bigint_typed_array(kind) {
        let v = scope.get(h_val);
        to_bigint_val_and_u64(scope.vm(), v)?
    } else {
        let v = scope.get(h_val);
        let num = to_integer_or_infinity(scope.vm(), v)?;
        (Value::from_f64(num), to_int32(num) as u32 as u64)
    };
    let h_ret = scope.root(ret_val);
    let ta_ptr = scope.get_ptr(h_ta);
    let es = typed_array_elem_size(kind);

    if let Some((backing, base_off, _)) = ta_shared_backing_and_range(scope.vm_ref(), ta_ptr) {
        let off = base_off + idx * es;
        match es {
            1 => { backing.store_seqcst_u8(off, bits_u64 as u8); }
            2 => { backing.store_seqcst_u16(off, bits_u64 as u16); }
            4 => { backing.store_seqcst_u32(off, bits_u64 as u32); }
            8 => { backing.store_seqcst_u64(off, bits_u64); }
            _ => {}
        }
    } else {
        let p = resolve_non_shared_elem_rw(scope.vm(), ta_ptr, kind, idx)?;
        unsafe {
            match es {
                1 => *p = bits_u64 as u8,
                2 => core::ptr::write_unaligned(p as *mut u16, bits_u64 as u16),
                4 => core::ptr::write_unaligned(p as *mut u32, bits_u64 as u32),
                8 => core::ptr::write_unaligned(p as *mut u64, bits_u64),
                _ => {}
            }
        }
    }
    Ok(scope.get(h_ret))
}

#[inline]
fn apply_plain_rmw(old: u64, op: AtomicRmwOp, val: u64) -> u64 {
    match op {
        AtomicRmwOp::Add => old.wrapping_add(val),
        AtomicRmwOp::Sub => old.wrapping_sub(val),
        AtomicRmwOp::And => old & val,
        AtomicRmwOp::Or => old | val,
        AtomicRmwOp::Xor => old ^ val,
        AtomicRmwOp::Exchange => val,
    }
}

/// `Atomics.{add, sub, and, or, xor, exchange}(typedArray, index, value)`
pub(crate) fn builtin_atomics_rmw(
    vm: &mut Vm,
    op: AtomicRmwOp,
    args: &[Value],
) -> Result<Value, Value> {
    let ta_v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let idx_v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let val_v = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_ta = scope.root(ta_v);
    let h_idx = scope.root(idx_v);
    let h_val = scope.root(val_v);
    let ta_live = scope.get(h_ta);
    let (_, kind, len, _) = validate_integer_typed_array(scope.vm(), ta_live, false)?;
    let idx_live = scope.get(h_idx);
    let idx = validate_atomic_access(scope.vm(), idx_live, len)?;

    let bits_u64 = if is_bigint_typed_array(kind) {
        let v = scope.get(h_val);
        to_bigint_val_and_u64(scope.vm(), v)?.1
    } else {
        let v = scope.get(h_val);
        let num = to_integer_or_infinity(scope.vm(), v)?;
        to_int32(num) as u32 as u64
    };
    let ta_ptr = scope.get_ptr(h_ta);
    let es = typed_array_elem_size(kind);

    let old: u64 = if let Some((backing, base_off, _)) =
        ta_shared_backing_and_range(scope.vm_ref(), ta_ptr)
    {
        let off = base_off + idx * es;
        match es {
            1 => backing.rmw_seqcst_u8(off, op, bits_u64 as u8).unwrap_or(0) as u64,
            2 => backing.rmw_seqcst_u16(off, op, bits_u64 as u16).unwrap_or(0) as u64,
            4 => backing.rmw_seqcst_u32(off, op, bits_u64 as u32).unwrap_or(0) as u64,
            8 => backing.rmw_seqcst_u64(off, op, bits_u64).unwrap_or(0),
            _ => 0,
        }
    } else {
        let p = resolve_non_shared_elem_rw(scope.vm(), ta_ptr, kind, idx)?;
        unsafe {
            match es {
                1 => {
                    let o = *p as u64;
                    *p = apply_plain_rmw(o, op, bits_u64) as u8;
                    o
                }
                2 => {
                    let o = core::ptr::read_unaligned(p as *const u16) as u64;
                    core::ptr::write_unaligned(p as *mut u16, apply_plain_rmw(o, op, bits_u64) as u16);
                    o
                }
                4 => {
                    let o = core::ptr::read_unaligned(p as *const u32) as u64;
                    core::ptr::write_unaligned(p as *mut u32, apply_plain_rmw(o, op, bits_u64) as u32);
                    o
                }
                8 => {
                    let o = core::ptr::read_unaligned(p as *const u64);
                    core::ptr::write_unaligned(p as *mut u64, apply_plain_rmw(o, op, bits_u64));
                    o
                }
                _ => 0,
            }
        }
    };
    bits_to_js_value(scope.vm(), kind, old)
}

/// `Atomics.compareExchange(typedArray, index, expectedValue, replacementValue)`
pub(crate) fn builtin_atomics_cmpxchg(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let ta_v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let idx_v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let exp_v = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let rep_v = args.get(3).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_ta = scope.root(ta_v);
    let h_idx = scope.root(idx_v);
    let h_exp = scope.root(exp_v);
    let h_rep = scope.root(rep_v);
    let ta_live = scope.get(h_ta);
    let (_, kind, len, _) = validate_integer_typed_array(scope.vm(), ta_live, false)?;
    let idx_live = scope.get(h_idx);
    let idx = validate_atomic_access(scope.vm(), idx_live, len)?;

    let (exp_u64, rep_u64) = if is_bigint_typed_array(kind) {
        let ev = scope.get(h_exp);
        let e = to_bigint_val_and_u64(scope.vm(), ev)?.1;
        let rv = scope.get(h_rep);
        let r = to_bigint_val_and_u64(scope.vm(), rv)?.1;
        (e, r)
    } else {
        let ev = scope.get(h_exp);
        let e = to_int32(to_integer_or_infinity(scope.vm(), ev)?) as u32 as u64;
        let rv = scope.get(h_rep);
        let r = to_int32(to_integer_or_infinity(scope.vm(), rv)?) as u32 as u64;
        (e, r)
    };
    let ta_ptr = scope.get_ptr(h_ta);
    let es = typed_array_elem_size(kind);

    let old: u64 = if let Some((backing, base_off, _)) =
        ta_shared_backing_and_range(scope.vm_ref(), ta_ptr)
    {
        let off = base_off + idx * es;
        match es {
            1 => backing.cmpxchg_seqcst_u8(off, exp_u64 as u8, rep_u64 as u8).unwrap_or(0) as u64,
            2 => backing.cmpxchg_seqcst_u16(off, exp_u64 as u16, rep_u64 as u16).unwrap_or(0) as u64,
            4 => backing.cmpxchg_seqcst_u32(off, exp_u64 as u32, rep_u64 as u32).unwrap_or(0) as u64,
            8 => backing.cmpxchg_seqcst_u64(off, exp_u64, rep_u64).unwrap_or(0),
            _ => 0,
        }
    } else {
        let p = resolve_non_shared_elem_rw(scope.vm(), ta_ptr, kind, idx)?;
        unsafe {
            match es {
                1 => {
                    let o = *p;
                    if o == exp_u64 as u8 { *p = rep_u64 as u8; }
                    o as u64
                }
                2 => {
                    let o = core::ptr::read_unaligned(p as *const u16);
                    if o == exp_u64 as u16 { core::ptr::write_unaligned(p as *mut u16, rep_u64 as u16); }
                    o as u64
                }
                4 => {
                    let o = core::ptr::read_unaligned(p as *const u32);
                    if o == exp_u64 as u32 { core::ptr::write_unaligned(p as *mut u32, rep_u64 as u32); }
                    o as u64
                }
                8 => {
                    let o = core::ptr::read_unaligned(p as *const u64);
                    if o == exp_u64 { core::ptr::write_unaligned(p as *mut u64, rep_u64); }
                    o
                }
                _ => 0,
            }
        }
    };
    bits_to_js_value(scope.vm(), kind, old)
}

/// `Atomics.isLockFree(size)` per ES2024 §25.4.9.
pub(crate) fn builtin_atomics_is_lock_free(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let n = to_integer_or_infinity(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
    let lock_free = n == 1.0
        || n == 2.0
        || n == 4.0
        || (cfg!(target_pointer_width = "64") && n == 8.0);
    Ok(Value::from_bool(lock_free))
}

fn parse_wait_timeout(vm: &mut Vm, timeout_v: Value) -> Result<Option<Duration>, Value> {
    let q = ibex_vm::coerce::to_number(vm, timeout_v)?;
    if q.is_nan() || q == f64::INFINITY {
        Ok(None)
    } else if q <= 0.0 {
        Ok(Some(Duration::ZERO))
    } else {
        // Clamp huge finite timeouts to ~10 years to avoid Instant::checked_add overflow.
        let secs = (q / 1000.0).min(315_360_000.0);
        Ok(Some(Duration::from_secs_f64(secs)))
    }
}

fn make_wait_async_result_obj(
    vm: &mut Vm,
    is_async: bool,
    value: Value,
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_val = scope.root(value);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let obj = alloc_object_with_proto(scope.vm(), op, 2)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_obj = scope.root(Value::from_object(obj));
    let a_async = scope.vm().roots.atoms.intern("async");
    let a_value = scope.vm().roots.atoms.intern("value");
    let obj_ptr = scope.get_ptr(h_obj);
    put_own_prop_unchecked(scope.vm(), obj_ptr, a_async, Value::from_bool(is_async))
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let obj_ptr = scope.get_ptr(h_obj);
    let v_live = scope.get(h_val);
    put_own_prop_unchecked(scope.vm(), obj_ptr, a_value, v_live)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get(h_obj))
}

/// `Atomics.wait(typedArray, index, value, timeout)` per ES2024 §25.4.12.
pub(crate) fn builtin_atomics_wait(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let ta_v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let idx_v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let val_v = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let to_v = args.get(3).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_ta = scope.root(ta_v);
    let h_idx = scope.root(idx_v);
    let h_val = scope.root(val_v);
    let h_to = scope.root(to_v);

    let ta_live = scope.get(h_ta);
    let (_, kind, len, is_shared) = validate_integer_typed_array(scope.vm(), ta_live, true)?;
    if !is_shared {
        return Err(scope
            .vm()
            .make_type_error("Atomics.wait requires a SharedArrayBuffer-backed TypedArray"));
    }
    let idx_live = scope.get(h_idx);
    let idx = validate_atomic_access(scope.vm(), idx_live, len)?;
    let (expected, width, es) = if kind == TypedArrayKind::BigInt64 {
        let v = scope.get(h_val);
        let u = to_bigint_val_and_u64(scope.vm(), v)?.1;
        (u as i64, WaitWidth::I64, 8usize)
    } else {
        let v = scope.get(h_val);
        let n = ibex_vm::coerce::to_number(scope.vm(), v)?;
        (to_int32(n) as i64, WaitWidth::I32, 4usize)
    };
    let to_live = scope.get(h_to);
    let timeout = parse_wait_timeout(scope.vm(), to_live)?;

    let cfg_opt = scope.vm_ref().shared_mem.as_ref().and_then(|slot| {
        slot.state
            .downcast_ref::<SharedMemHostState>()
            .map(|st| (st.policy.can_block, st.policy.interrupt.clone()))
    });
    let Some((can_block, interrupt)) = cfg_opt else {
        return Err(scope.vm().make_type_error("Shared memory is not installed on this realm"));
    };
    if !can_block {
        return Err(scope
            .vm()
            .make_type_error("Atomics.wait cannot be called in this context"));
    }

    let ta_ptr = scope.get_ptr(h_ta);
    let Some((backing, base_off, _)) = ta_shared_backing_and_range(scope.vm_ref(), ta_ptr) else {
        return Err(scope
            .vm()
            .make_type_error("Atomics.wait requires a valid SharedArrayBuffer"));
    };
    let byte_off = base_off + idx * es;
    let outcome = waiter::wait_sync(
        &backing,
        byte_off,
        expected,
        width,
        timeout,
        interrupt.as_ref(),
    );
    let s = match outcome {
        SyncWaitOutcome::Ok => "ok",
        SyncWaitOutcome::NotEqual => "not-equal",
        SyncWaitOutcome::TimedOut => "timed-out",
    };
    let sp = scope
        .vm()
        .alloc_str(s)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(Value::from_string(sp))
}

/// `Atomics.waitAsync(typedArray, index, value, timeout)` per ES2024 §25.4.13.
pub(crate) fn builtin_atomics_wait_async(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let ta_v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let idx_v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let val_v = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let to_v = args.get(3).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_ta = scope.root(ta_v);
    let h_idx = scope.root(idx_v);
    let h_val = scope.root(val_v);
    let h_to = scope.root(to_v);

    let ta_live = scope.get(h_ta);
    let (_, kind, len, is_shared) = validate_integer_typed_array(scope.vm(), ta_live, true)?;
    if !is_shared {
        return Err(scope
            .vm()
            .make_type_error("Atomics.waitAsync requires a SharedArrayBuffer-backed TypedArray"));
    }
    let idx_live = scope.get(h_idx);
    let idx = validate_atomic_access(scope.vm(), idx_live, len)?;
    let (expected, width, es) = if kind == TypedArrayKind::BigInt64 {
        let v = scope.get(h_val);
        let u = to_bigint_val_and_u64(scope.vm(), v)?.1;
        (u as i64, WaitWidth::I64, 8usize)
    } else {
        let v = scope.get(h_val);
        let n = ibex_vm::coerce::to_number(scope.vm(), v)?;
        (to_int32(n) as i64, WaitWidth::I32, 4usize)
    };
    let to_live = scope.get(h_to);
    let timeout = parse_wait_timeout(scope.vm(), to_live)?;

    let ta_ptr = scope.get_ptr(h_ta);
    let Some((backing, base_off, _)) = ta_shared_backing_and_range(scope.vm_ref(), ta_ptr) else {
        return Err(scope
            .vm()
            .make_type_error("Atomics.waitAsync requires a valid SharedArrayBuffer"));
    };
    let byte_off = base_off + idx * es;

    let state_info = scope.vm().shared_mem.as_mut().and_then(|slot| {
        slot.state.downcast_mut::<SharedMemHostState>().map(|st| {
            let pending_len = st.pending_async.len();
            let max_waiters = st.policy.max_async_waiters;
            let tok = st.next_token;
            st.next_token = st.next_token.wrapping_add(1);
            (
                st.realm_id,
                tok,
                Arc::clone(&st.ready_queue),
                st.policy.wakeup.clone(),
                max_waiters,
                pending_len,
            )
        })
    });
    let Some((realm_id, token, ready_queue, wakeup, max_waiters, pending_len)) = state_info else {
        return Err(scope.vm().make_type_error("Shared memory is not installed on this realm"));
    };

    if pending_len >= max_waiters {
        return Err(scope
            .vm()
            .make_range_error("Atomics.waitAsync pending waiter limit exceeded"));
    }

    match waiter::wait_async_register(
        &backing,
        byte_off,
        expected,
        width,
        timeout,
        realm_id,
        token,
        ready_queue,
        wakeup.clone(),
    ) {
        AsyncWaitOutcome::NotEqual => {
            let s = scope
                .vm()
                .alloc_str("not-equal")
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            make_wait_async_result_obj(scope.vm(), false, Value::from_string(s))
        }
        AsyncWaitOutcome::ImmediateTimedOut => {
            let s = scope
                .vm()
                .alloc_str("timed-out")
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            make_wait_async_result_obj(scope.vm(), false, Value::from_string(s))
        }
        AsyncWaitOutcome::Queued { reg, deadline } => {
            // Pin the Promise under sentinel turn_id = u32::MAX so normal turn cleanup never unpins it.
            let (promise_val, hp) = match scope.vm().create_host_promise(u32::MAX) {
                Ok(v) => v,
                Err(_) => {
                    let _ = reg.complete_timeout();
                    return Err(scope.vm().make_range_error("Out of memory"));
                }
            };
            let h_prom = scope.root(promise_val);
            if let Some(slot) = scope.vm().shared_mem.as_mut()
                && let Some(st) = slot.state.downcast_mut::<SharedMemHostState>()
            {
                st.pending_async.insert(token, hp);
            }
            if let (Some(w), Some(dl)) = (wakeup, deadline) {
                w.schedule_timeout(reg, dl);
            }
            let pv = scope.get(h_prom);
            make_wait_async_result_obj(scope.vm(), true, pv)
        }
    }
}

/// `Atomics.notify(typedArray, index, count)` per ES2024 §25.4.11.
pub(crate) fn builtin_atomics_notify(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let ta_v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let idx_v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let cnt_v = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_ta = scope.root(ta_v);
    let h_idx = scope.root(idx_v);
    let h_cnt = scope.root(cnt_v);

    let ta_live = scope.get(h_ta);
    let (_, kind, len, is_shared) = validate_integer_typed_array(scope.vm(), ta_live, true)?;
    let idx_live = scope.get(h_idx);
    let idx = validate_atomic_access(scope.vm(), idx_live, len)?;
    let count_v = scope.get(h_cnt);
    let count: u32 = if count_v.is_undefined() {
        u32::MAX
    } else {
        let c = to_integer_or_infinity(scope.vm(), count_v)?;
        if c <= 0.0 {
            0
        } else if !c.is_finite() || c >= u32::MAX as f64 {
            u32::MAX
        } else {
            c as u32
        }
    };
    if !is_shared {
        // ES2024 §25.4.11 step 6: non-shared Int32Array/BigInt64Array returns 0 (does NOT throw).
        return Ok(Value::from_f64(0.0));
    }
    let ta_ptr = scope.get_ptr(h_ta);
    let Some((backing, base_off, _)) = ta_shared_backing_and_range(scope.vm_ref(), ta_ptr) else {
        return Ok(Value::from_f64(0.0));
    };
    let es = typed_array_elem_size(kind);
    let woken = waiter::notify(&backing, base_off + idx * es, count);
    // Immediately settle any same-realm `Atomics.waitAsync` promises woken by this notify so
    // microtasks observe them within the same turn (per ES2024 §25.4.11).
    let _ = drain_same_turn_ready(scope.vm());
    Ok(Value::from_f64(woken as f64))
}
