//! Opt-in `SharedArrayBuffer` VM hooks: allocation, relaxed ISA-level `TypedArray`/`DataView`
//! element & bulk operations, and `structuredClone` sharing (`LLP 0012`).
//!
//! Compiled ONLY when `--features shared-memory` is enabled (0 bytes in default builds).
//! Never creates `&[u8]` or `&mut [u8]` slices over `SharedBacking` memory; every access goes
//! through `ibex_heap::shared_mem` ISA-level atomic primitives.
//!
//! @ref LLP 0012#42-untyped-raw-sharedbacking--audited-isa-level-primitive-layer — VM atomic slow paths

use crate::host::HostRoot;
use crate::object::to_int32;
use crate::typed_array::{typed_array_elem_size, typed_array_kind_from_u16};
use crate::vm::Vm;
use ibex_heap::shared_mem::{
    raw_copy_from_shared, raw_copy_shared_to_shared, raw_copy_to_shared, raw_fill_shared,
    raw_load_relaxed_u8, raw_load_relaxed_u16, raw_load_relaxed_u32, raw_load_relaxed_u64,
    raw_store_relaxed_u8, raw_store_relaxed_u16, raw_store_relaxed_u32, raw_store_relaxed_u64,
};
use ibex_heap::{
    ArrayBufferCell, CellHeader, CellKind, FLAG_AB_SHARED, FLAG_EXTERNAL, OutOfMemory,
    SharedBacking, TypedArrayCell,
};
use ibex_value::{HeapPtr32, Value};
use std::any::Any;
use std::sync::Arc;

/// Realm-scoped slot stored on `Vm::shared_mem` when `ibex_shared_mem::install` is called.
/// Dropping `Vm` drops `state` (`SharedMemHostState`), cancelling all pending async waiters.
pub struct SharedMemSlot {
    pub state: Box<dyn Any>,
    pub sab_proto: HostRoot,
    pub max_shared_bytes: usize,
}

/// Allocate an `ArrayBufferCell` bearing `FLAG_AB_SHARED` backed by `Arc<SharedBacking>`
/// under `EPT_KIND_BUFFER_SHARED` (`5`), enforcing `max_shared_bytes` and `max_heap_bytes`.
pub fn alloc_shared_atomic_array_buffer(
    vm: &mut Vm,
    backing: Arc<SharedBacking>,
    max_shared_bytes: usize,
    proto: HeapPtr32,
) -> Result<HeapPtr32, OutOfMemory> {
    let byte_len = backing.byte_len();
    if vm.heap.is_poisoned()
        || byte_len > max_shared_bytes
        || byte_len > vm.heap.max_heap_bytes
        || byte_len > u32::MAX as usize
    {
        return Err(OutOfMemory);
    }
    let mut scope = vm.root_scope();
    let h_proto = scope.root(Value::from_object(proto));
    let ptr = scope
        .vm()
        .alloc_gc(core::mem::size_of::<ArrayBufferCell>())?;
    let proto_live = scope.get_ptr(h_proto);
    unsafe {
        *(scope.vm_ref().heap.ptr_to_raw(ptr) as *mut ArrayBufferCell) = ArrayBufferCell {
            header: CellHeader::new(CellKind::ArrayBuffer, 0, 0, 0),
            ext_id: 0,
            proto: proto_live,
            ept_handle: 0,
            ept_pad: 0,
            props: HeapPtr32::NULL,
            pad: 0,
        };
    }
    let h_ab = scope.root(Value::from_object(ptr));
    let v = scope.vm();
    v.sync_heap_from_state();
    let prev_gcs = v.heap.minor_gcs + v.heap.major_gcs;
    let res = v
        .heap
        .alloc_external_shared_atomic_gc(backing, max_shared_bytes, &mut v.roots);
    if v.heap.minor_gcs + v.heap.major_gcs != prev_gcs {
        v.shapes.bump_proto_epoch();
    }
    v.sync_state_from_heap();
    let (ext_id, ept_handle) = res?;
    let live_ptr = scope.get_ptr(h_ab);
    unsafe {
        let ab = scope.vm_ref().heap.ptr_to_raw(live_ptr) as *mut ArrayBufferCell;
        (*ab).header = CellHeader::new(
            CellKind::ArrayBuffer,
            FLAG_EXTERNAL | FLAG_AB_SHARED,
            0,
            byte_len as u32,
        );
        (*ab).ext_id = ext_id;
        (*ab).ept_handle = ept_handle;
    }
    Ok(live_ptr)
}

#[inline(always)]
pub fn is_ab_shared_atomic(vm: &Vm, ab_ptr: HeapPtr32) -> bool {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ab_ptr) as *const CellHeader) };
    hdr.kind() == Some(CellKind::ArrayBuffer) && (hdr.flags() & FLAG_AB_SHARED) != 0
}

/// Extract the underlying `Arc<SharedBacking>` from a `FLAG_AB_SHARED` `ArrayBufferCell`.
pub fn ab_shared_backing(vm: &Vm, ab_ptr: HeapPtr32) -> Option<Arc<SharedBacking>> {
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
    if ab.header.kind() != Some(CellKind::ArrayBuffer)
        || (ab.header.flags() & FLAG_AB_SHARED) == 0
        || !vm.heap.ept.is_shared_buffer(ab.ept_handle)
    {
        return None;
    }
    vm.heap.external_shared_atomic(ab.ext_id).cloned()
}

/// Resolve a `TypedArrayCell` backed by a `SharedArrayBuffer` into `(backing, byte_offset, byte_len)`.
pub fn ta_shared_backing_and_range(
    vm: &Vm,
    ta_ptr: HeapPtr32,
) -> Option<(Arc<SharedBacking>, usize, usize)> {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if ta.header.kind() != Some(CellKind::TypedArray) || ta.buffer.is_null() {
        return None;
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ta.buffer) as *const ArrayBufferCell) };
    if ab.ept_handle != ta.ept_handle || (ab.header.flags() & FLAG_AB_SHARED) == 0 {
        return None;
    }
    let backing = ab_shared_backing(vm, ta.buffer)?;
    let off = ta.byte_offset as usize;
    let len = ta.byte_len as usize;
    let end = off.checked_add(len)?;
    if end > backing.byte_len() {
        return None;
    }
    Some((backing, off, len))
}

#[inline(always)]
pub(crate) fn ta_resolve_shared_bytes(
    vm: &Vm,
    ta: &TypedArrayCell,
    elem_byte_off: usize,
    nbytes: usize,
) -> Option<*mut u8> {
    if ta.buffer.is_null() {
        return None;
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ta.buffer) as *const ArrayBufferCell) };
    if ab.header.kind() != Some(CellKind::ArrayBuffer)
        || (ab.header.flags() & FLAG_AB_SHARED) == 0
        || ab.ept_handle != ta.ept_handle
    {
        return None;
    }
    let (buf_ptr, buf_len) = vm.heap.ept.resolve_buffer_shared(ta.ept_handle)?;
    let start = (ta.byte_offset as usize).checked_add(elem_byte_off)?;
    let end = start.checked_add(nbytes)?;
    if end > buf_len {
        return None;
    }
    Some(unsafe { buf_ptr.add(start) })
}

#[inline]
pub(crate) fn ta_shared_get_f64(vm: &Vm, ta: &TypedArrayCell, idx: usize) -> f64 {
    let aux = ta.header.aux();
    let Some(es) = typed_array_kind_from_u16(aux).map(typed_array_elem_size) else {
        return f64::NAN;
    };
    let Some(p) = idx
        .checked_mul(es)
        .and_then(|off| ta_resolve_shared_bytes(vm, ta, off, es))
    else {
        return f64::NAN;
    };
    if (p as usize & (es - 1)) != 0 {
        return f64::NAN;
    }
    unsafe {
        match aux {
            0 | 2 => raw_load_relaxed_u8(p) as f64,
            1 => (raw_load_relaxed_u8(p) as i8) as f64,
            3 => (raw_load_relaxed_u16(p) as i16) as f64,
            4 => raw_load_relaxed_u16(p) as f64,
            5 => (raw_load_relaxed_u32(p) as i32) as f64,
            6 => raw_load_relaxed_u32(p) as f64,
            7 => f32::from_bits(raw_load_relaxed_u32(p)) as f64,
            8 => f64::from_bits(raw_load_relaxed_u64(p)),
            _ => f64::NAN,
        }
    }
}

#[inline]
pub(crate) fn ta_shared_get_u64(vm: &Vm, ta: &TypedArrayCell, idx: usize) -> Option<u64> {
    let p = idx
        .checked_mul(8)
        .and_then(|off| ta_resolve_shared_bytes(vm, ta, off, 8))?;
    if (p as usize & 7) != 0 {
        return None;
    }
    Some(unsafe { raw_load_relaxed_u64(p) })
}

#[inline]
pub(crate) fn ta_shared_set_f64(vm: &Vm, ta: &TypedArrayCell, idx: usize, n: f64) {
    let aux = ta.header.aux();
    let Some(es) = typed_array_kind_from_u16(aux).map(typed_array_elem_size) else {
        return;
    };
    let Some(p) = idx
        .checked_mul(es)
        .and_then(|off| ta_resolve_shared_bytes(vm, ta, off, es))
    else {
        return;
    };
    if (p as usize & (es - 1)) != 0 {
        return;
    }
    unsafe {
        match aux {
            0 => raw_store_relaxed_u8(p, to_int32(n) as u8),
            1 => raw_store_relaxed_u8(p, (to_int32(n) as i8) as u8),
            2 => raw_store_relaxed_u8(p, n.clamp(0.0, 255.0).round_ties_even() as u8),
            3 => raw_store_relaxed_u16(p, (to_int32(n) as i16) as u16),
            4 => raw_store_relaxed_u16(p, to_int32(n) as u16),
            5 => raw_store_relaxed_u32(p, to_int32(n) as u32),
            6 => raw_store_relaxed_u32(p, to_int32(n) as u32),
            7 => raw_store_relaxed_u32(p, (n as f32).to_bits()),
            8 => raw_store_relaxed_u64(p, n.to_bits()),
            _ => {}
        }
    }
}

#[inline]
pub(crate) fn ta_shared_set_u64(vm: &Vm, ta: &TypedArrayCell, idx: usize, u: u64) {
    if let Some(p) = idx
        .checked_mul(8)
        .and_then(|off| ta_resolve_shared_bytes(vm, ta, off, 8))
        && (p as usize & 7) == 0
    {
        unsafe { raw_store_relaxed_u64(p, u) };
    }
}

#[inline]
pub(crate) fn ta_shared_fill_u8(vm: &Vm, ta: &TypedArrayCell, start: usize, len: usize, byte: u8) {
    if let Some(dp) = ta_resolve_shared_bytes(vm, ta, start, len) {
        unsafe { raw_fill_shared(dp, len, byte) };
    }
}

#[inline]
pub(crate) fn ta_shared_copy_within(
    vm: &Vm,
    ta: &TypedArrayCell,
    from_byte: usize,
    to_byte: usize,
    len: usize,
) {
    let max_end = from_byte.max(to_byte).saturating_add(len);
    if let Some(base) = ta_resolve_shared_bytes(vm, ta, 0, max_end) {
        unsafe { raw_copy_shared_to_shared(base.add(from_byte), base.add(to_byte), len) };
    }
}

/// Bulk same-kind `TypedArray.prototype.set` when either `src` or `dst` (or both) is shared-atomic.
/// Returns `true` if handled via atomic primitives; `false` if neither is shared-atomic.
pub(crate) fn ta_shared_set_same_kind(
    vm: &Vm,
    s_cell: &TypedArrayCell,
    d_cell: &TypedArrayCell,
    dst_byte_off: usize,
    nbytes: usize,
) -> bool {
    let s_shared = ta_resolve_shared_bytes(vm, s_cell, 0, nbytes);
    let d_shared = ta_resolve_shared_bytes(vm, d_cell, dst_byte_off, nbytes);
    match (s_shared, d_shared) {
        (Some(sp), Some(dp)) => {
            unsafe { raw_copy_shared_to_shared(sp, dp, nbytes) };
            true
        }
        (Some(sp), None) => {
            if let Some(dp) = crate::typed_array::ta_resolve_bytes_rw(vm, d_cell, dst_byte_off, nbytes) {
                unsafe { raw_copy_from_shared(sp, dp, nbytes) };
            }
            true
        }
        (None, Some(dp)) => {
            if let Some(sp) = crate::typed_array::ta_resolve_bytes_ro(vm, s_cell, 0, nbytes) {
                unsafe { raw_copy_to_shared(sp, dp, nbytes) };
            }
            true
        }
        (None, None) => false,
    }
}

/// Read `dst.len()` bytes from a `DataView` over a `SharedArrayBuffer` using per-byte relaxed
/// ISA loads (zero alignment UB, zero Rust data-race UB).
pub(crate) fn dv_shared_read_bytes(
    vm: &mut Vm,
    ab_ptr: HeapPtr32,
    view_off: usize,
    view_len: usize,
    get_off: usize,
    dst: &mut [u8],
) -> Result<(), Value> {
    let end = get_off
        .checked_add(dst.len())
        .ok_or_else(|| vm.make_range_error("Offset is outside the bounds of the DataView"))?;
    if end > view_len {
        return Err(vm.make_range_error("Offset is outside the bounds of the DataView"));
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
    let Some((ab_dp, ab_ept_len)) = vm.heap.ept.resolve_buffer_shared(ab.ept_handle) else {
        return Err(vm.make_type_error("Cannot perform DataView operation on a detached ArrayBuffer"));
    };
    let total_end = view_off
        .checked_add(end)
        .ok_or_else(|| vm.make_range_error("Offset is outside the bounds of the DataView"))?;
    if total_end > (ab.header.extra as usize).min(ab_ept_len) {
        return Err(vm.make_range_error("Offset is outside the bounds of the DataView"));
    }
    unsafe {
        raw_copy_from_shared(ab_dp.add(view_off + get_off), dst.as_mut_ptr(), dst.len());
    }
    Ok(())
}

/// Write `src.len()` bytes to a `DataView` over a `SharedArrayBuffer` using per-byte relaxed
/// ISA stores (zero alignment UB, zero Rust data-race UB).
pub(crate) fn dv_shared_write_bytes(
    vm: &mut Vm,
    ab_ptr: HeapPtr32,
    view_off: usize,
    view_len: usize,
    set_off: usize,
    src: &[u8],
) -> Result<(), Value> {
    let end = set_off
        .checked_add(src.len())
        .ok_or_else(|| vm.make_range_error("Offset is outside the bounds of the DataView"))?;
    if end > view_len {
        return Err(vm.make_range_error("Offset is outside the bounds of the DataView"));
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
    let Some((ab_dp, ab_ept_len)) = vm.heap.ept.resolve_buffer_shared(ab.ept_handle) else {
        return Err(vm.make_type_error("Cannot perform DataView operation on a detached ArrayBuffer"));
    };
    let total_end = view_off
        .checked_add(end)
        .ok_or_else(|| vm.make_range_error("Offset is outside the bounds of the DataView"))?;
    if total_end > (ab.header.extra as usize).min(ab_ept_len) {
        return Err(vm.make_range_error("Offset is outside the bounds of the DataView"));
    }
    unsafe {
        raw_copy_to_shared(src.as_ptr(), ab_dp.add(view_off + set_off), src.len());
    }
    Ok(())
}

/// `structuredClone` for a `SharedArrayBuffer`: shares the same `Arc<SharedBacking>` iff the
/// realm has opted into shared memory (`vm.shared_mem.is_some()`), else throws `TypeError`.
pub(crate) fn structured_clone_shared_ab(vm: &mut Vm, ab_ptr: HeapPtr32) -> Result<HeapPtr32, Value> {
    let Some(backing) = ab_shared_backing(vm, ab_ptr) else {
        return Err(vm.make_type_error("Cannot clone invalid SharedArrayBuffer"));
    };
    let Some((proto, max_shared)) = vm.shared_mem.as_ref().and_then(|s| {
        vm.read_host_root(&s.sab_proto)
            .and_then(|v| v.as_ptr().filter(|_| v.is_object()))
            .map(|p| (p, s.max_shared_bytes))
    }) else {
        return Err(vm.make_type_error(
            "SharedArrayBuffer cannot be cloned without shared-memory capability",
        ));
    };
    alloc_shared_atomic_array_buffer(vm, backing, max_shared, proto)
        .map_err(|_| vm.make_range_error("Out of memory"))
}
