//! ES2024 `SharedArrayBuffer` constructor and `SharedArrayBuffer.prototype` methods (`LLP 0012`).
//!
//! @ref LLP 0012#3-architecture--crate-boundary — SharedArrayBuffer builtins

use crate::{OP_SAB_BYTE_LENGTH, OP_SAB_CTOR, OP_SAB_SLICE, OP_SAB_SPECIES, SharedMemHostState};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, FLAG_AB_SHARED, SharedBacking};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::collections::{SYM_SPECIES, SYM_TO_STRING_TAG};
use ibex_vm::descriptor::alloc_accessor_pair;
use ibex_vm::object::{
    alloc_object_with_proto, get_prop_result, put_own_prop_with_attrs,
};
use ibex_vm::shape::{PROP_ACCESSOR, PROP_CONFIGURABLE, PROP_WRITABLE};
use ibex_vm::typed_array_shared::{ab_shared_backing, alloc_shared_atomic_array_buffer};
use ibex_vm::{
    Vm, VmError, alloc_external_native_fn, alloc_external_native_method,
};
use std::sync::Arc;

/// Install `SharedArrayBuffer` and `SharedArrayBuffer.prototype` onto `vm`'s global object.
/// Returns `(sab_ctor_ptr, sab_proto_ptr)`.
pub(crate) fn install_shared_array_buffer(
    vm: &mut Vm,
    mod_id: u16,
) -> Result<(HeapPtr32, HeapPtr32), VmError> {
    let mut scope = vm.root_scope();
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let sab_proto = alloc_object_with_proto(scope.vm(), op, 6).map_err(|_| VmError::OutOfMemory)?;
    let h_proto = scope.root(Value::from_object(sab_proto));

    let sab_ctor = alloc_external_native_fn(scope.vm(), "SharedArrayBuffer", mod_id, OP_SAB_CTOR)
        .map_err(|_| VmError::OutOfMemory)?;
    let h_ctor = scope.root(Value::from_object(sab_ctor));

    // SharedArrayBuffer.length = 1 (non-writable, non-enumerable, configurable)
    let a_len = scope.vm().roots.atoms.intern("length");
    let ctor_live = scope.get_ptr(h_ctor);
    put_own_prop_with_attrs(
        scope.vm(),
        ctor_live,
        a_len,
        Value::from_f64(1.0),
        PROP_CONFIGURABLE,
    )
    .map_err(|_| VmError::OutOfMemory)?;

    // SharedArrayBuffer.prototype (non-writable, non-enumerable, non-configurable)
    let a_proto = scope.vm().roots.atoms.intern("prototype");
    let ctor_live = scope.get_ptr(h_ctor);
    let proto_v = scope.get(h_proto);
    put_own_prop_with_attrs(scope.vm(), ctor_live, a_proto, proto_v, 0)
        .map_err(|_| VmError::OutOfMemory)?;

    // SharedArrayBuffer[Symbol.species] getter
    let sp_fn = alloc_external_native_method(
        scope.vm(),
        "get [Symbol.species]",
        mod_id,
        OP_SAB_SPECIES,
    )
    .map_err(|_| VmError::OutOfMemory)?;
    let h_sp = scope.root(Value::from_object(sp_fn));
    let sp_live = scope.get_ptr(h_sp);
    put_own_prop_with_attrs(scope.vm(), sp_live, a_len, Value::from_f64(0.0), PROP_CONFIGURABLE)
        .map_err(|_| VmError::OutOfMemory)?;
    let sp_val = scope.get(h_sp);
    let sp_pair = alloc_accessor_pair(scope.vm(), sp_val, Value::UNDEFINED)
        .map_err(|_| VmError::OutOfMemory)?;
    let a_species = scope.vm().roots.atoms.intern_symbol(SYM_SPECIES);
    let ctor_live = scope.get_ptr(h_ctor);
    put_own_prop_with_attrs(
        scope.vm(),
        ctor_live,
        a_species,
        sp_pair,
        PROP_ACCESSOR | PROP_CONFIGURABLE,
    )
    .map_err(|_| VmError::OutOfMemory)?;

    // SharedArrayBuffer.prototype.constructor = SharedArrayBuffer (writable, configurable)
    let a_ctor = scope.vm().roots.atoms.intern("constructor");
    let proto_live = scope.get_ptr(h_proto);
    let ctor_v = scope.get(h_ctor);
    put_own_prop_with_attrs(
        scope.vm(),
        proto_live,
        a_ctor,
        ctor_v,
        PROP_WRITABLE | PROP_CONFIGURABLE,
    )
    .map_err(|_| VmError::OutOfMemory)?;

    // SharedArrayBuffer.prototype.byteLength getter
    let bl_fn = alloc_external_native_method(
        scope.vm(),
        "get byteLength",
        mod_id,
        OP_SAB_BYTE_LENGTH,
    )
    .map_err(|_| VmError::OutOfMemory)?;
    let h_bl = scope.root(Value::from_object(bl_fn));
    let bl_live = scope.get_ptr(h_bl);
    put_own_prop_with_attrs(scope.vm(), bl_live, a_len, Value::from_f64(0.0), PROP_CONFIGURABLE)
        .map_err(|_| VmError::OutOfMemory)?;
    let bl_val = scope.get(h_bl);
    let bl_pair = alloc_accessor_pair(scope.vm(), bl_val, Value::UNDEFINED)
        .map_err(|_| VmError::OutOfMemory)?;
    let a_bl = scope.vm().roots.atoms.intern("byteLength");
    let proto_live = scope.get_ptr(h_proto);
    put_own_prop_with_attrs(
        scope.vm(),
        proto_live,
        a_bl,
        bl_pair,
        PROP_ACCESSOR | PROP_CONFIGURABLE,
    )
    .map_err(|_| VmError::OutOfMemory)?;

    // SharedArrayBuffer.prototype.slice (length = 2)
    let slice_fn = alloc_external_native_method(scope.vm(), "slice", mod_id, OP_SAB_SLICE)
        .map_err(|_| VmError::OutOfMemory)?;
    let h_slice = scope.root(Value::from_object(slice_fn));
    let slice_live = scope.get_ptr(h_slice);
    put_own_prop_with_attrs(
        scope.vm(),
        slice_live,
        a_len,
        Value::from_f64(2.0),
        PROP_CONFIGURABLE,
    )
    .map_err(|_| VmError::OutOfMemory)?;
    let a_slice = scope.vm().roots.atoms.intern("slice");
    let proto_live = scope.get_ptr(h_proto);
    let slice_v = scope.get(h_slice);
    put_own_prop_with_attrs(
        scope.vm(),
        proto_live,
        a_slice,
        slice_v,
        PROP_WRITABLE | PROP_CONFIGURABLE,
    )
    .map_err(|_| VmError::OutOfMemory)?;

    // SharedArrayBuffer.prototype[Symbol.toStringTag] = "SharedArrayBuffer" (configurable only)
    let tag_str = scope
        .vm()
        .alloc_str("SharedArrayBuffer")
        .map_err(|_| VmError::OutOfMemory)?;
    let h_tag = scope.root(Value::from_string(tag_str));
    let a_tag = scope.vm().roots.atoms.intern_symbol(SYM_TO_STRING_TAG);
    let proto_live = scope.get_ptr(h_proto);
    let tag_v = scope.get(h_tag);
    put_own_prop_with_attrs(scope.vm(), proto_live, a_tag, tag_v, PROP_CONFIGURABLE)
        .map_err(|_| VmError::OutOfMemory)?;

    // Install on globalThis (writable, configurable, non-enumerable)
    let g = scope.vm_ref().roots.intrinsics.global_obj;
    let a_sab = scope.vm().roots.atoms.intern("SharedArrayBuffer");
    let ctor_v = scope.get(h_ctor);
    put_own_prop_with_attrs(
        scope.vm(),
        g,
        a_sab,
        ctor_v,
        PROP_WRITABLE | PROP_CONFIGURABLE,
    )
    .map_err(|_| VmError::OutOfMemory)?;

    Ok((scope.get_ptr(h_ctor), scope.get_ptr(h_proto)))
}

/// ES2024 §7.1.22 `ToIndex(value)` returning `usize` (`RangeError` if `< 0` or `> 2^53 - 1`).
pub(crate) fn to_index_u64(vm: &mut Vm, val: Value) -> Result<u64, Value> {
    if val.is_undefined() {
        return Ok(0);
    }
    let n = ibex_vm::coerce::to_number(vm, val)?;
    if n.is_nan() || n == 0.0 {
        return Ok(0);
    }
    if !n.is_finite() {
        return Err(vm.make_range_error("Invalid SharedArrayBuffer length or index"));
    }
    let t = n.trunc();
    if t < 0.0 || t > 9_007_199_254_740_991.0 {
        return Err(vm.make_range_error("Invalid SharedArrayBuffer length or index"));
    }
    Ok(t as u64)
}

/// `new SharedArrayBuffer(length)` per ES2024 §25.2.2.1.
pub(crate) fn builtin_sab_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let Some(new_target) = vm.take_external_new_target() else {
        return Err(vm.make_type_error("Constructor SharedArrayBuffer requires 'new'"));
    };
    let mut scope = vm.root_scope();
    let h_nt = scope.root(new_target);
    let h_len = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));

    // Step 2: ToIndex(length)
    let len_v = scope.get(h_len);
    let byte_len_u64 = to_index_u64(scope.vm(), len_v)?;

    // Step 3a: GetPrototypeFromConstructor(NewTarget, "%SharedArrayBuffer.prototype%")
    let proto_info = scope.vm_ref().shared_mem.as_ref().and_then(|slot| {
        scope
            .vm_ref()
            .read_host_root(&slot.sab_proto)
            .and_then(|v| v.as_ptr().filter(|_| v.is_object()))
            .map(|p| (p, slot.max_shared_bytes))
    });
    let Some((default_proto, max_shared)) = proto_info else {
        return Err(scope
            .vm()
            .make_type_error("SharedArrayBuffer is not installed on this realm"));
    };
    let h_def_proto = scope.root(Value::from_object(default_proto));
    let nt_live = scope.get(h_nt);
    let proto_atom = scope.vm_ref().wk.prototype;
    let p_val = get_prop_result(scope.vm(), nt_live, proto_atom, None)?;
    let proto_ptr = if p_val.is_object() {
        p_val.as_ptr().unwrap()
    } else {
        scope.get_ptr(h_def_proto)
    };
    let h_proto = scope.root(Value::from_object(proto_ptr));

    // Step 3b: Validate caps & allocate untyped 8-aligned raw SharedBacking
    if byte_len_u64 > max_shared as u64
        || byte_len_u64 > scope.vm_ref().heap.max_heap_bytes as u64
        || byte_len_u64 > u32::MAX as u64
    {
        return Err(scope
            .vm()
            .make_range_error("SharedArrayBuffer byteLength exceeds realm limit"));
    }
    let byte_len = byte_len_u64 as usize;
    let backing = Arc::new(
        SharedBacking::new(byte_len)
            .map_err(|_| scope.vm().make_range_error("Out of memory allocating SharedArrayBuffer"))?,
    );
    let proto_live = scope.get_ptr(h_proto);
    let ab = alloc_shared_atomic_array_buffer(scope.vm(), backing, max_shared, proto_live)
        .map_err(|_| scope.vm().make_range_error("SharedArrayBuffer exceeds realm memory cap"))?;
    Ok(Value::from_object(ab))
}

fn require_sab(vm: &mut Vm, this_val: Value, method: &str) -> Result<HeapPtr32, Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error(&format!(
            "SharedArrayBuffer.prototype.{method} called on incompatible receiver"
        )));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::ArrayBuffer) || (hdr.flags() & FLAG_AB_SHARED) == 0 {
        return Err(vm.make_type_error(&format!(
            "SharedArrayBuffer.prototype.{method} called on incompatible receiver"
        )));
    }
    Ok(ptr)
}

/// `get SharedArrayBuffer.prototype.byteLength` per ES2024 §25.2.5.1.
pub(crate) fn builtin_sab_byte_length(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    let ptr = require_sab(vm, this_val, "byteLength")?;
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
    Ok(Value::from_f64(ab.header.extra as f64))
}

/// `SharedArrayBuffer.prototype.slice(start, end)` per ES2024 §25.2.5.4.
pub(crate) fn builtin_sab_slice(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let ptr = require_sab(vm, this_val, "slice")?;
    let len = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell)).header.extra as i64 };
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));

    let a0 = scope.get(h_a0);
    let first = ibex_vm::typed_array_es2024::ta_relative_index(scope.vm(), a0, 0, len)?;
    let a1 = scope.get(h_a1);
    let final_idx = ibex_vm::typed_array_es2024::ta_relative_index(scope.vm(), a1, len, len)?;
    let new_len = (final_idx - first).max(0) as usize;

    let slot_info = scope.vm_ref().shared_mem.as_ref().and_then(|slot| {
        let st = slot.state.downcast_ref::<SharedMemHostState>()?;
        let ctor = scope.vm_ref().read_host_root(&st.sab_ctor)?;
        let proto = scope
            .vm_ref()
            .read_host_root(&slot.sab_proto)
            .and_then(|v| v.as_ptr().filter(|_| v.is_object()))?;
        Some((ctor, proto, slot.max_shared_bytes))
    });
    let Some((def_ctor, def_proto, max_shared)) = slot_info else {
        return Err(scope
            .vm()
            .make_type_error("SharedArrayBuffer is not installed on this realm"));
    };
    let h_def_ctor = scope.root(def_ctor);
    let h_def_proto = scope.root(Value::from_object(def_proto));

    let tv = scope.get(h_this);
    let dc = scope.get(h_def_ctor);
    let ctor = ibex_vm::regexp_es2024::species_constructor(scope.vm(), tv, dc)?;
    let new_val = if ctor == scope.get(h_def_ctor) {
        let backing = Arc::new(
            SharedBacking::new(new_len)
                .map_err(|_| scope.vm().make_range_error("Out of memory allocating SharedArrayBuffer"))?,
        );
        let p = scope.get_ptr(h_def_proto);
        let ab = alloc_shared_atomic_array_buffer(scope.vm(), backing, max_shared, p)
            .map_err(|_| scope.vm().make_range_error("SharedArrayBuffer exceeds realm memory cap"))?;
        Value::from_object(ab)
    } else {
        let h_ctor = scope.root(ctor);
        let arr = ibex_vm::array::alloc_array(scope.vm(), 1, ibex_heap::ElementsKind::PackedValues)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_arr = scope.root(Value::from_object(arr));
        let arr_ptr = scope.get_ptr(h_arr);
        ibex_vm::array::array_push(scope.vm(), arr_ptr, Value::from_f64(new_len as f64))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let c_live = scope.get(h_ctor);
        let a_live = scope.get(h_arr);
        ibex_vm::es2024_ops::builtin_reflect_construct(scope.vm(), &[c_live, a_live])?
    };

    let h_new = scope.root(new_val);
    let Some(new_ptr) = new_val.as_ptr().filter(|_| new_val.is_object()) else {
        return Err(scope
            .vm()
            .make_type_error("Species constructor did not return a SharedArrayBuffer"));
    };
    let new_hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(new_ptr) as *const CellHeader) };
    if new_hdr.kind() != Some(CellKind::ArrayBuffer) || (new_hdr.flags() & FLAG_AB_SHARED) == 0 {
        return Err(scope
            .vm()
            .make_type_error("Species constructor did not return a SharedArrayBuffer"));
    }
    if new_ptr == scope.get_ptr(h_this) {
        return Err(scope
            .vm()
            .make_type_error("Species constructor returned same SharedArrayBuffer"));
    }
    if (new_hdr.extra as usize) < new_len {
        return Err(scope
            .vm()
            .make_type_error("Species constructor returned SharedArrayBuffer too small"));
    }
    if new_len > 0 {
        let src_ptr = scope.get_ptr(h_this);
        let (Some(src_b), Some(dst_b)) = (
            ab_shared_backing(scope.vm_ref(), src_ptr),
            ab_shared_backing(scope.vm_ref(), new_ptr),
        ) else {
            return Err(scope.vm().make_type_error("Invalid SharedArrayBuffer backing"));
        };
        let _ = src_b.copy_to_shared_relaxed(first as usize, &dst_b, 0, new_len);
    }
    Ok(scope.get(h_new))
}
