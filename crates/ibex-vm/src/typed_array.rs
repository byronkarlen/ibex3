//! `ArrayBuffer` and `TypedArray` view allocation, indexed access, `subarray`, `set`, and `fill`.
//!
//! Preserves shared `ArrayBuffer` windows (`byte_offset`, `byte_len`, `elem_len`) across
//! constructor buffer views and derived `.subarray(...)` views, and supports TypedArray,
//! ordinary Array, and array-like sources in `TypedArray.prototype.set` including overlapping
//! same-buffer copies.

use crate::object::{array_get, array_len, get_prop_result, to_int32, value_to_number};
use crate::string::heap_string_to_rust;
use crate::vm::Vm;
use ibex_heap::{
    ArrayBufferCell, CellHeader, CellKind, EPT_KIND_BUFFER, FLAG_AB_RESIZABLE, FLAG_AB_SHARED,
    FLAG_EXTERNAL, FLAG_TA_AUTO_LEN, OutOfMemory, TypedArrayCell, TypedArrayKind,
};
use ibex_value::{HeapPtr32, Value};

#[inline]
pub const fn typed_array_elem_size(kind: TypedArrayKind) -> usize {
    match kind {
        TypedArrayKind::Uint8 | TypedArrayKind::Int8 | TypedArrayKind::Uint8Clamped => 1,
        TypedArrayKind::Int16 | TypedArrayKind::Uint16 => 2,
        TypedArrayKind::Int32 | TypedArrayKind::Uint32 | TypedArrayKind::Float32 => 4,
        TypedArrayKind::Float64 | TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64 => 8,
    }
}

#[inline]
pub const fn is_bigint_typed_array(kind: TypedArrayKind) -> bool {
    matches!(kind, TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64)
}

#[inline]
pub const fn typed_array_kind_from_u16(aux: u16) -> Option<TypedArrayKind> {
    match aux {
        0 => Some(TypedArrayKind::Uint8),
        1 => Some(TypedArrayKind::Int8),
        2 => Some(TypedArrayKind::Uint8Clamped),
        3 => Some(TypedArrayKind::Int16),
        4 => Some(TypedArrayKind::Uint16),
        5 => Some(TypedArrayKind::Int32),
        6 => Some(TypedArrayKind::Uint32),
        7 => Some(TypedArrayKind::Float32),
        8 => Some(TypedArrayKind::Float64),
        9 => Some(TypedArrayKind::BigInt64),
        10 => Some(TypedArrayKind::BigUint64),
        _ => None,
    }
}

#[inline]
pub(crate) fn proto_for_kind(vm: &Vm, kind: TypedArrayKind) -> HeapPtr32 {
    let intr = &vm.roots.intrinsics;
    match kind {
        TypedArrayKind::Uint8 => intr.uint8_array_proto,
        TypedArrayKind::Int8 => intr.extra_ta_protos[0],
        TypedArrayKind::Uint8Clamped => intr.extra_ta_protos[1],
        TypedArrayKind::Int16 => intr.extra_ta_protos[2],
        TypedArrayKind::Uint16 => intr.extra_ta_protos[3],
        TypedArrayKind::Int32 => intr.int32_array_proto,
        TypedArrayKind::Uint32 => intr.extra_ta_protos[4],
        TypedArrayKind::Float32 => intr.extra_ta_protos[5],
        TypedArrayKind::Float64 => intr.float64_array_proto,
        TypedArrayKind::BigInt64 => intr.extra_ta_protos[6],
        TypedArrayKind::BigUint64 => intr.extra_ta_protos[7],
    }
}

pub fn alloc_array_buffer(vm: &mut Vm, byte_len: usize) -> Result<HeapPtr32, OutOfMemory> {
    if vm.heap.is_poisoned() || byte_len > vm.heap.max_heap_bytes {
        vm.heap.latch_oom();
        return Err(OutOfMemory);
    }
    let data = vec![0u8; byte_len].into_boxed_slice();
    alloc_array_buffer_from_box(vm, data)
}

/// Allocate and initialize an empty non-external `ArrayBufferCell` BEFORE allocating an
/// external payload so a GC inside `alloc_gc` can never sweep an unrooted `ext_id`.
fn alloc_empty_ab_cell(vm: &mut Vm) -> Result<HeapPtr32, OutOfMemory> {
    let ptr = vm.alloc_gc(core::mem::size_of::<ArrayBufferCell>())?;
    let ab_proto = vm.roots.intrinsics.array_buffer_proto;
    unsafe {
        *(vm.heap.ptr_to_raw(ptr) as *mut ArrayBufferCell) = ArrayBufferCell {
            header: CellHeader::new(CellKind::ArrayBuffer, 0, 0, 0),
            ext_id: 0,
            proto: ab_proto,
            ept_handle: 0,
            ept_pad: 0,
            props: HeapPtr32::NULL,
            pad: 0,
        };
    }
    Ok(ptr)
}

/// Allocate an `ArrayBufferCell` adopting an existing caller-owned `Box<[u8]>` with zero copies.
///
/// @ref LLP 0007#23-framebuffer--ringslab--single-writer-ping-pong-numeric--command-arena — zero-copy buffer adoption
pub fn alloc_array_buffer_from_box(vm: &mut Vm, data: Box<[u8]>) -> Result<HeapPtr32, OutOfMemory> {
    let byte_len = data.len();
    if vm.heap.is_poisoned() || byte_len > vm.heap.max_heap_bytes {
        vm.heap.latch_oom();
        return Err(OutOfMemory);
    }
    let ptr = alloc_empty_ab_cell(vm)?;
    let mut scope = vm.root_scope();
    let h_ab = scope.root(Value::from_object(ptr));
    let (ext_id, ept_handle) = scope.vm().alloc_external_gc(data, EPT_KIND_BUFFER)?;
    let live_ptr = scope.get_ptr(h_ab);
    unsafe {
        let ab = scope.vm_ref().heap.ptr_to_raw(live_ptr) as *mut ArrayBufferCell;
        (*ab).header = CellHeader::new(CellKind::ArrayBuffer, FLAG_EXTERNAL, 0, byte_len as u32);
        (*ab).ext_id = ext_id;
        (*ab).ept_handle = ept_handle;
    }
    Ok(live_ptr)
}

/// Allocate a read-only `ArrayBufferCell` backed by a host-shared `Arc<[u8]>` in O(1) zero-copy.
///
/// Registered strictly under `EPT_KIND_BUFFER_RO` so JS/C/AOT writes fail closed and throw `TypeError`.
///
/// @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — O(1) read-only shared ArrayBuffer
pub fn alloc_shared_array_buffer(
    vm: &mut Vm,
    data: std::sync::Arc<[u8]>,
) -> Result<HeapPtr32, OutOfMemory> {
    let byte_len = data.len();
    if vm.heap.is_poisoned() || byte_len > vm.heap.max_heap_bytes {
        vm.heap.latch_oom();
        return Err(OutOfMemory);
    }
    let ptr = alloc_empty_ab_cell(vm)?;
    let mut scope = vm.root_scope();
    let h_ab = scope.root(Value::from_object(ptr));
    let v = scope.vm();
    v.sync_heap_from_state();
    let prev_gcs = v.heap.minor_gcs + v.heap.major_gcs;
    let res = v.heap.alloc_external_shared_gc(data, &mut v.roots);
    if v.heap.minor_gcs + v.heap.major_gcs != prev_gcs {
        v.shapes.bump_proto_epoch();
    }
    v.sync_state_from_heap();
    let (ext_id, ept_handle) = res?;
    let live_ptr = scope.get_ptr(h_ab);
    unsafe {
        let ab = scope.vm_ref().heap.ptr_to_raw(live_ptr) as *mut ArrayBufferCell;
        (*ab).header = CellHeader::new(CellKind::ArrayBuffer, FLAG_EXTERNAL, 0, byte_len as u32);
        (*ab).ext_id = ext_id;
        (*ab).ept_handle = ept_handle;
    }
    Ok(live_ptr)
}

/// Allocate a resizable `ArrayBufferCell` backed by `max_byte_len` bytes, initially `byte_len`.
pub fn alloc_resizable_array_buffer(
    vm: &mut Vm,
    byte_len: usize,
    max_byte_len: usize,
) -> Result<HeapPtr32, OutOfMemory> {
    if vm.heap.is_poisoned() || max_byte_len > vm.heap.max_heap_bytes || byte_len > max_byte_len {
        vm.heap.latch_oom();
        return Err(OutOfMemory);
    }
    let data = vec![0u8; max_byte_len].into_boxed_slice();
    let ptr = alloc_array_buffer_from_box(vm, data)?;
    unsafe {
        let ab = vm.heap.ptr_to_raw(ptr) as *mut ArrayBufferCell;
        (*ab).header = CellHeader::new(
            CellKind::ArrayBuffer,
            FLAG_EXTERNAL | FLAG_AB_RESIZABLE,
            0,
            byte_len as u32,
        );
        (*ab).pad = max_byte_len as u32;
    }
    Ok(ptr)
}

#[inline(always)]
pub fn is_array_buffer_resizable(ab: &ArrayBufferCell) -> bool {
    (ab.header.flags() & FLAG_AB_RESIZABLE) != 0
}

#[inline(always)]
pub fn array_buffer_max_byte_len(ab: &ArrayBufferCell) -> usize {
    if ab.ept_handle == 0 {
        0
    } else if is_array_buffer_resizable(ab) {
        ab.pad as usize
    } else {
        ab.header.extra as usize
    }
}

/// Resolve a kernel-bounds-checked read-only pointer into `ta`'s backing buffer at `elem_byte_off..+nbytes`.
#[inline(always)]
pub(crate) fn ta_resolve_bytes_ro(
    vm: &Vm,
    ta: &TypedArrayCell,
    elem_byte_off: usize,
    nbytes: usize,
) -> Option<*const u8> {
    if ta.buffer.is_null() {
        return None;
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ta.buffer) as *const ArrayBufferCell) };
    if ab.header.kind() != Some(CellKind::ArrayBuffer) || ab.ept_handle != ta.ept_handle {
        return None;
    }
    let (buf_ptr, buf_len) = vm.heap.ept.resolve_buffer_ro(ta.ept_handle)?;
    let start = (ta.byte_offset as usize).checked_add(elem_byte_off)?;
    let end = start.checked_add(nbytes)?;
    if end > buf_len {
        return None;
    }
    Some(unsafe { buf_ptr.add(start) })
}

/// Resolve a kernel-bounds-checked writable pointer into `ta`'s backing buffer (fails closed on `EPT_KIND_BUFFER_RO`).
#[inline(always)]
pub(crate) fn ta_resolve_bytes_rw(
    vm: &Vm,
    ta: &TypedArrayCell,
    elem_byte_off: usize,
    nbytes: usize,
) -> Option<*mut u8> {
    if ta.buffer.is_null() {
        return None;
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ta.buffer) as *const ArrayBufferCell) };
    if ab.header.kind() != Some(CellKind::ArrayBuffer) || ab.ept_handle != ta.ept_handle {
        return None;
    }
    let (buf_ptr, buf_len) = vm.heap.ept.resolve_buffer_rw(ta.ept_handle)?;
    let start = (ta.byte_offset as usize).checked_add(elem_byte_off)?;
    let end = start.checked_add(nbytes)?;
    if end > buf_len {
        return None;
    }
    Some(unsafe { buf_ptr.add(start) })
}

#[inline]
pub(crate) fn require_typed_array_writable(vm: &mut Vm, ta_ptr: HeapPtr32) -> Result<(), Value> {
    let ept_handle = unsafe { (*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell)).ept_handle };
    if vm.heap.ept.is_readonly_buffer(ept_handle) {
        return Err(vm.make_type_error("Cannot modify read-only shared ArrayBuffer"));
    }
    Ok(())
}

/// Allocate a `TypedArrayCell` viewing `ab_ptr[byte_offset .. byte_offset + elem_len * elem_size]`.
pub fn alloc_typed_array_view(
    vm: &mut Vm,
    kind: TypedArrayKind,
    ab_ptr: HeapPtr32,
    byte_offset: usize,
    elem_len: usize,
) -> Result<HeapPtr32, OutOfMemory> {
    alloc_typed_array_view_with_auto(vm, kind, ab_ptr, byte_offset, elem_len, false)
}

pub fn alloc_typed_array_view_with_auto(
    vm: &mut Vm,
    kind: TypedArrayKind,
    ab_ptr: HeapPtr32,
    byte_offset: usize,
    elem_len: usize,
    auto_len: bool,
) -> Result<HeapPtr32, OutOfMemory> {
    let elem_size = typed_array_elem_size(kind);
    let byte_len = elem_len.checked_mul(elem_size).ok_or(OutOfMemory)?;
    let saved = vm.push_root(Value::from_object(ab_ptr));
    let ta = vm.alloc_gc(core::mem::size_of::<TypedArrayCell>()).inspect_err(|_| vm.pop_roots(saved))?;
    let ab_live = vm.root_at(saved).as_ptr().unwrap();
    let proto = proto_for_kind(vm, kind);
    let ept_handle = unsafe {
        let ab = vm.heap.ptr_to_raw(ab_live) as *mut ArrayBufferCell;
        let views = (*ab).header.aux().saturating_add(1);
        (*ab).header = CellHeader::new(
            CellKind::ArrayBuffer,
            (*ab).header.flags(),
            views,
            (*ab).header.extra,
        );
        (*ab).ept_handle
    };
    let ta_flags = if auto_len { FLAG_TA_AUTO_LEN } else { 0 };
    unsafe {
        let cell = vm.heap.ptr_to_raw(ta) as *mut TypedArrayCell;
        (*cell).header =
            CellHeader::new(CellKind::TypedArray, ta_flags, kind as u16, elem_len as u32);
        (*cell).buffer = ab_live;
        (*cell).byte_offset = byte_offset as u32;
        (*cell).byte_len = byte_len as u32;
        (*cell).proto = proto;
        (*cell).ept_handle = ept_handle;
        (*cell).ept_pad = 0;
        (*cell).props = HeapPtr32::NULL;
        (*cell).pad = 0;
    }
    vm.pop_roots(saved);
    vm.heap.write_barrier_ptr(ta, ab_live);
    Ok(ta)
}

pub fn alloc_typed_array(
    vm: &mut Vm,
    kind: TypedArrayKind,
    elem_len: usize,
) -> Result<HeapPtr32, OutOfMemory> {
    let elem_size = typed_array_elem_size(kind);
    let byte_len = elem_len.checked_mul(elem_size).ok_or(OutOfMemory)?;
    let ab = alloc_array_buffer(vm, byte_len)?;
    alloc_typed_array_view(vm, kind, ab, 0, elem_len)
}

#[inline(always)]
pub fn is_typed_array_detached(vm: &Vm, ta: &TypedArrayCell) -> bool {
    if !vm.heap.ept.is_buffer_attached(ta.ept_handle) {
        return true;
    }
    if !ta.buffer.is_null() {
        let ab = unsafe { &*(vm.heap.ptr_to_raw(ta.buffer) as *const ArrayBufferCell) };
        if !vm.heap.ept.is_buffer_attached(ab.ept_handle) || ab.ept_handle != ta.ept_handle {
            return true;
        }
        let ab_len = ab.header.extra as usize;
        if (ta.header.flags() & FLAG_TA_AUTO_LEN) != 0 {
            return (ta.byte_offset as usize) > ab_len;
        }
        let end = (ta.byte_offset as usize).saturating_add(ta.byte_len as usize);
        return end > ab_len;
    }
    false
}

#[inline(always)]
pub fn typed_array_effective_len(vm: &Vm, ta: &TypedArrayCell) -> usize {
    if is_typed_array_detached(vm, ta) {
        return 0;
    }
    if (ta.header.flags() & FLAG_TA_AUTO_LEN) != 0 && !ta.buffer.is_null() {
        let ab = unsafe { &*(vm.heap.ptr_to_raw(ta.buffer) as *const ArrayBufferCell) };
        let ab_len = ab.header.extra as usize;
        let rem = ab_len.saturating_sub(ta.byte_offset as usize);
        let elem_size = typed_array_kind_from_u16(ta.header.aux())
            .map(typed_array_elem_size)
            .unwrap_or(1);
        return rem / elem_size;
    }
    ta.header.extra as usize
}

#[inline(always)]
pub fn typed_array_effective_byte_len(vm: &Vm, ta: &TypedArrayCell) -> usize {
    let elem_size = typed_array_kind_from_u16(ta.header.aux())
        .map(typed_array_elem_size)
        .unwrap_or(1);
    typed_array_effective_len(vm, ta).saturating_mul(elem_size)
}

#[inline]
pub fn typed_array_get_f64(vm: &Vm, ta_ptr: HeapPtr32, idx: usize) -> f64 {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if idx >= typed_array_effective_len(vm, ta) {
        return f64::NAN;
    }
    let aux = ta.header.aux();
    let Some(es) = typed_array_kind_from_u16(aux).map(typed_array_elem_size) else {
        return f64::NAN;
    };
    let Some(p) = idx
        .checked_mul(es)
        .and_then(|off| ta_resolve_bytes_ro(vm, ta, off, es))
    else {
        #[cfg(feature = "shared-memory")]
        if vm.heap.ept.is_shared_buffer(ta.ept_handle) {
            return crate::typed_array_shared::ta_shared_get_f64(vm, ta, idx);
        }
        return f64::NAN;
    };
    unsafe {
        match aux {
            0 | 2 => *p as f64,
            1 => *(p as *const i8) as f64,
            3 => core::ptr::read_unaligned(p as *const i16) as f64,
            4 => core::ptr::read_unaligned(p as *const u16) as f64,
            5 => core::ptr::read_unaligned(p as *const i32) as f64,
            6 => core::ptr::read_unaligned(p as *const u32) as f64,
            7 => core::ptr::read_unaligned(p as *const f32) as f64,
            8 => core::ptr::read_unaligned(p as *const f64),
            _ => f64::NAN,
        }
    }
}

#[inline]
pub fn typed_array_get_val(vm: &mut Vm, ta_ptr: HeapPtr32, idx: usize) -> Result<Value, Value> {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if idx >= typed_array_effective_len(vm, ta) {
        return Ok(Value::UNDEFINED);
    }
    match ta.header.aux() {
        9 => {
            let v = if let Some(p) = idx.checked_mul(8).and_then(|off| ta_resolve_bytes_ro(vm, ta, off, 8)) {
                unsafe { core::ptr::read_unaligned(p as *const i64) }
            } else {
                #[cfg(feature = "shared-memory")]
                if let Some(u) = crate::typed_array_shared::ta_shared_get_u64(vm, ta, idx) {
                    u as i64
                } else {
                    return Ok(Value::UNDEFINED);
                }
                #[cfg(not(feature = "shared-memory"))]
                return Ok(Value::UNDEFINED);
            };
            crate::bigint::alloc_bigint(vm, &crate::bigint::BigIntVal::from_i64(v))
                .map_err(|_| vm.make_range_error("Out of memory"))
        }
        10 => {
            let v = if let Some(p) = idx.checked_mul(8).and_then(|off| ta_resolve_bytes_ro(vm, ta, off, 8)) {
                unsafe { core::ptr::read_unaligned(p as *const u64) }
            } else {
                #[cfg(feature = "shared-memory")]
                if let Some(u) = crate::typed_array_shared::ta_shared_get_u64(vm, ta, idx) {
                    u
                } else {
                    return Ok(Value::UNDEFINED);
                }
                #[cfg(not(feature = "shared-memory"))]
                return Ok(Value::UNDEFINED);
            };
            crate::bigint::alloc_bigint(vm, &crate::bigint::BigIntVal::from_u64(v))
                .map_err(|_| vm.make_range_error("Out of memory"))
        }
        _ => Ok(Value::from_f64(typed_array_get_f64(vm, ta_ptr, idx))),
    }
}

#[inline]
pub fn typed_array_set_val(
    vm: &mut Vm,
    ta_ptr: HeapPtr32,
    idx: usize,
    val: Value,
) -> Result<(), Value> {
    let aux = unsafe {
        (*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell))
            .header
            .aux()
    };
    if aux == 9 || aux == 10 {
        let saved = vm.push_root(Value::from_object(ta_ptr));
        let u = to_bigint_u64(vm, val).inspect_err(|_| vm.pop_roots(saved))?;
        let live_ptr = vm.root_at(saved).as_ptr().unwrap();
        vm.pop_roots(saved);
        let ta = unsafe { &*(vm.heap.ptr_to_raw(live_ptr) as *const TypedArrayCell) };
        if vm.heap.ept.is_readonly_buffer(ta.ept_handle) {
            return Err(vm.make_type_error("Cannot modify read-only shared ArrayBuffer"));
        }
        if idx < typed_array_effective_len(vm, ta) {
            if let Some(p) = idx.checked_mul(8).and_then(|off| ta_resolve_bytes_rw(vm, ta, off, 8)) {
                unsafe { core::ptr::write_unaligned(p as *mut u64, u); }
            } else {
                #[cfg(feature = "shared-memory")]
                crate::typed_array_shared::ta_shared_set_u64(vm, ta, idx, u);
            }
        }
        return Ok(());
    }
    let saved = vm.push_root(Value::from_object(ta_ptr));
    let n = crate::coerce::to_number(vm, val).inspect_err(|_| vm.pop_roots(saved))?;
    let live_ptr = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    require_typed_array_writable(vm, live_ptr)?;
    typed_array_set_f64(vm, live_ptr, idx, n);
    Ok(())
}

pub(crate) fn to_bigint_u64(vm: &mut Vm, val: Value) -> Result<u64, Value> {
    let prim = crate::coerce::to_primitive(vm, val, crate::coerce::PrimHint::Number)?;
    if prim.is_bigint() {
        let bi = crate::bigint::read_bigint(vm, prim.as_ptr().unwrap());
        let lo = bi.limbs.first().copied().unwrap_or(0) as u64;
        let hi = bi.limbs.get(1).copied().unwrap_or(0) as u64;
        let mag = lo | (hi << 32);
        return Ok(if bi.neg { mag.wrapping_neg() } else { mag });
    }
    if prim.is_bool() {
        return Ok(if prim.as_bool() == Some(true) { 1 } else { 0 });
    }
    if prim.is_string() {
        let s = unsafe { heap_string_to_rust(&vm.heap, prim.as_ptr().unwrap()) };
        if let Some(bi) = crate::coerce::parse_js_string_to_bigint(&s) {
            let lo = bi.limbs.first().copied().unwrap_or(0) as u64;
            let hi = bi.limbs.get(1).copied().unwrap_or(0) as u64;
            let mag = lo | (hi << 32);
            return Ok(if bi.neg { mag.wrapping_neg() } else { mag });
        }
        return Err(vm.make_syntax_error("Cannot convert string to a BigInt"));
    }
    Err(vm.make_type_error("Cannot convert value to a BigInt"))
}

#[inline]
pub fn typed_array_get(vm: &Vm, ta_ptr: HeapPtr32, idx: usize) -> Value {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if idx >= typed_array_effective_len(vm, ta) {
        return Value::UNDEFINED;
    }
    Value::from_f64(typed_array_get_f64(vm, ta_ptr, idx))
}

#[inline]
pub fn typed_array_set_f64(vm: &Vm, ta_ptr: HeapPtr32, idx: usize, n: f64) {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if idx >= typed_array_effective_len(vm, ta) {
        return;
    }
    let aux = ta.header.aux();
    let Some(es) = typed_array_kind_from_u16(aux).map(typed_array_elem_size) else {
        return;
    };
    let Some(p) = idx
        .checked_mul(es)
        .and_then(|off| ta_resolve_bytes_rw(vm, ta, off, es))
    else {
        #[cfg(feature = "shared-memory")]
        if vm.heap.ept.is_shared_buffer(ta.ept_handle) {
            crate::typed_array_shared::ta_shared_set_f64(vm, ta, idx, n);
        }
        return;
    };
    unsafe {
        match aux {
            0 => *p = to_int32(n) as u8,
            1 => *(p as *mut i8) = to_int32(n) as i8,
            2 => *p = n.clamp(0.0, 255.0).round_ties_even() as u8,
            3 => core::ptr::write_unaligned(p as *mut i16, to_int32(n) as i16),
            4 => core::ptr::write_unaligned(p as *mut u16, to_int32(n) as u16),
            5 => core::ptr::write_unaligned(p as *mut i32, to_int32(n)),
            6 => core::ptr::write_unaligned(p as *mut u32, to_int32(n) as u32),
            7 => core::ptr::write_unaligned(p as *mut f32, n as f32),
            8 => core::ptr::write_unaligned(p as *mut f64, n),
            _ => {}
        }
    }
}

#[inline]
pub fn typed_array_set(vm: &Vm, ta_ptr: HeapPtr32, idx: usize, val: Value) {
    let n = value_to_number(vm, val);
    typed_array_set_f64(vm, ta_ptr, idx, n);
}

pub(crate) fn parse_ta_index(vm: &mut Vm, v: Value, msg: &str) -> Result<usize, Value> {
    if v.is_undefined() {
        return Ok(0);
    }
    let n = crate::coerce::to_number(vm, v)?;
    if n.is_nan() || n == 0.0 {
        return Ok(0);
    }
    let t = n.trunc();
    if !t.is_finite() || t < 0.0 || t > (u32::MAX as f64) {
        return Err(vm.make_range_error(msg));
    }
    Ok(t as usize)
}

fn to_length_usize(n: f64) -> usize {
    if n.is_nan() || n <= 0.0 {
        0
    } else if !n.is_finite() || n > (u32::MAX as f64) {
        u32::MAX as usize
    } else {
        n.trunc() as usize
    }
}

/// Construct a `TypedArray` from a length, `ArrayBuffer` (+ optional `byteOffset`, `length`),
/// another `TypedArray`, an `Array`, or an array-like object.
pub fn alloc_ta_from_arg(
    vm: &mut Vm,
    kind: TypedArrayKind,
    args: &[Value],
) -> Result<Value, Value> {
    let first = args.first().copied().unwrap_or(Value::UNDEFINED);
    if first.is_object() {
        let ptr = first.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::ArrayBuffer) => {
                let elem_size = typed_array_elem_size(kind);
                let mut scope = vm.root_scope();
                let h_buf = scope.root(first);
                let h_off = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
                let h_len = scope.root(args.get(2).copied().unwrap_or(Value::UNDEFINED));
                let off_arg = scope.get(h_off);
                let byte_offset = if off_arg.is_undefined() {
                    0
                } else {
                    parse_ta_index(scope.vm(), off_arg, "Invalid typed array offset")?
                };
                if !byte_offset.is_multiple_of(elem_size) {
                    return Err(scope.vm().make_range_error(
                        "start offset of TypedArray should be a multiple of element size",
                    ));
                }
                let len_arg = scope.get(h_len);
                let req_len = if len_arg.is_undefined() {
                    None
                } else {
                    Some(parse_ta_index(
                        scope.vm(),
                        len_arg,
                        "Invalid typed array length",
                    )?)
                };
                let buf_ptr = scope.get_ptr(h_buf);
                let (buf_byte_len, is_detached, is_resizable) = unsafe {
                    let ab = &*(scope.vm_ref().heap.ptr_to_raw(buf_ptr) as *const ArrayBufferCell);
                    (
                        ab.header.extra as usize,
                        !scope.vm_ref().heap.ept.is_buffer_attached(ab.ept_handle),
                        is_array_buffer_resizable(ab),
                    )
                };
                if is_detached {
                    return Err(scope
                        .vm()
                        .make_type_error("Cannot construct TypedArray on a detached ArrayBuffer"));
                }
                if byte_offset > buf_byte_len {
                    return Err(scope
                        .vm()
                        .make_range_error("Start offset is outside the bounds of the buffer"));
                }
                let auto_len = req_len.is_none() && is_resizable;
                let elem_len = match req_len {
                    None => {
                        let rem = buf_byte_len - byte_offset;
                        if !is_resizable && !rem.is_multiple_of(elem_size) {
                            return Err(scope.vm().make_range_error(
                                "byte length of TypedArray should be a multiple of element size",
                            ));
                        }
                        rem / elem_size
                    }
                    Some(n) => {
                        let end = n
                            .checked_mul(elem_size)
                            .and_then(|b| byte_offset.checked_add(b));
                        if end.is_none_or(|e| e > buf_byte_len) {
                            return Err(scope.vm().make_range_error("Invalid typed array length"));
                        }
                        n
                    }
                };
                let ta = alloc_typed_array_view_with_auto(
                    scope.vm(),
                    kind,
                    buf_ptr,
                    byte_offset,
                    elem_len,
                    auto_len,
                )
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                return Ok(Value::from_object(ta));
            }
            Some(CellKind::TypedArray) => {
                let src_kind =
                    typed_array_kind_from_u16(hdr.aux()).unwrap_or(TypedArrayKind::Uint8);
                if crate::typed_array_es2024::is_bigint_ta_kind(kind)
                    != crate::typed_array_es2024::is_bigint_ta_kind(src_kind)
                {
                    return Err(vm.make_type_error(
                        "Cannot mix BigInt and other types, use explicit conversions",
                    ));
                }
                let n = unsafe {
                    let ta = &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell);
                    if is_typed_array_detached(vm, ta) {
                        return Err(
                            vm.make_type_error("Cannot construct TypedArray from detached buffer")
                        );
                    }
                    typed_array_effective_len(vm, ta)
                };
                let saved = vm.push_root(first);
                let ta = alloc_typed_array(vm, kind, n).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
                let tr = vm.push_root(Value::from_object(ta));
                let src_live = vm.root_at(saved).as_ptr().unwrap();
                let dst_live = vm.root_at(tr).as_ptr().unwrap();
                let fast_copied = if src_kind == kind && n > 0 {
                    let nbytes = n * typed_array_elem_size(kind);
                    let s_cell = unsafe { &*(vm.heap.ptr_to_raw(src_live) as *const TypedArrayCell) };
                    let d_cell = unsafe { &*(vm.heap.ptr_to_raw(dst_live) as *const TypedArrayCell) };
                    if let (Some(sp), Some(dp)) = (
                        ta_resolve_bytes_ro(vm, s_cell, 0, nbytes),
                        ta_resolve_bytes_rw(vm, d_cell, 0, nbytes),
                    ) {
                        unsafe { core::ptr::copy_nonoverlapping(sp, dp, nbytes); }
                        true
                    } else { false }
                } else { n == 0 };
                if !fast_copied {
                    for i in 0..n {
                        let sl = vm.root_at(saved).as_ptr().unwrap();
                        let v = typed_array_get_val(vm, sl, i).inspect_err(|_| vm.pop_roots(saved))?;
                        let dl = vm.root_at(tr).as_ptr().unwrap();
                        typed_array_set_val(vm, dl, i, v).inspect_err(|_| vm.pop_roots(saved))?;
                    }
                }
                let out = vm.root_at(tr);
                vm.pop_roots(saved);
                return Ok(out);
            }
            _ => {
                let saved = vm.push_root(first);
                let iter_atom = vm.roots.atoms.intern_symbol(crate::collections::SYM_ITERATOR);
                let iter_fn = get_prop_result(vm, vm.root_at(saved), iter_atom, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                if !iter_fn.is_undefined() && !iter_fn.is_null() {
                    let items = crate::collections::collect_iterable_with_method(
                        vm,
                        vm.root_at(saved),
                        iter_fn,
                    )
                    .inspect_err(|_| vm.pop_roots(saved))?;
                    let mut roots = Vec::with_capacity(items.len());
                    for v in items {
                        roots.push(vm.push_root(v));
                    }
                    let ta = alloc_typed_array(vm, kind, roots.len()).map_err(|_| {
                        vm.pop_roots(saved);
                        vm.make_range_error("Out of memory")
                    })?;
                    let tr = vm.push_root(Value::from_object(ta));
                    for (i, r_v) in roots.into_iter().enumerate() {
                        let elem = vm.root_at(r_v);
                        typed_array_set_val(vm, vm.root_at(tr).as_ptr().unwrap(), i, elem)
                            .inspect_err(|_| vm.pop_roots(saved))?;
                    }
                    let out = vm.root_at(tr);
                    vm.pop_roots(saved);
                    return Ok(out);
                }
                let len_v = get_prop_result(vm, vm.root_at(saved), vm.wk.length, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let len_n =
                    crate::coerce::to_number(vm, len_v).inspect_err(|_| vm.pop_roots(saved))?;
                let n = to_length_usize(len_n);
                let elem_size = typed_array_elem_size(kind);
                if n.checked_mul(elem_size)
                    .is_none_or(|b| b > vm.heap.max_heap_bytes)
                {
                    vm.pop_roots(saved);
                    return Err(vm.make_range_error("Invalid typed array length"));
                }
                let ta = alloc_typed_array(vm, kind, n).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
                let tr = vm.push_root(Value::from_object(ta));
                for i in 0..n {
                    let atom = vm.roots.atoms.intern(&i.to_string());
                    let elem = get_prop_result(vm, vm.root_at(saved), atom, None)
                        .inspect_err(|_| vm.pop_roots(saved))?;
                    typed_array_set_val(vm, vm.root_at(tr).as_ptr().unwrap(), i, elem)
                        .inspect_err(|_| vm.pop_roots(saved))?;
                }
                let out = vm.root_at(tr);
                vm.pop_roots(saved);
                return Ok(out);
            }
        }
    }
    let len = parse_ta_index(vm, first, "Invalid typed array length")?;
    let ta = alloc_typed_array(vm, kind, len).map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_object(ta))
}

/// `TypedArray.prototype.subarray(begin?, end?)` — returns a new view sharing the same buffer.
pub fn builtin_typed_array_subarray(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error("TypedArray.prototype.subarray called on non-TypedArray"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::TypedArray) {
        return Err(vm.make_type_error("TypedArray.prototype.subarray called on non-TypedArray"));
    }
    let Some(kind) = typed_array_kind_from_u16(hdr.aux()) else {
        return Err(vm.make_type_error("Invalid TypedArray kind"));
    };
    let (src_len, src_byte_offset, src_buf) = unsafe {
        let ta = &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell);
        if is_typed_array_detached(vm, ta) {
            (0i64, 0usize, ta.buffer)
        } else {
            (
                typed_array_effective_len(vm, ta) as i64,
                ta.byte_offset as usize,
                ta.buffer,
            )
        }
    };
    let is_auto_len = (hdr.flags() & FLAG_TA_AUTO_LEN) != 0;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_buf = scope.root(Value::from_object(src_buf));
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let a0 = scope.get(h_a0);
    let begin = crate::typed_array_es2024::ta_relative_index(scope.vm(), a0, 0, src_len)?;
    let a1 = scope.get(h_a1);
    let end_is_undef = a1.is_undefined();
    let end = crate::typed_array_es2024::ta_relative_index(scope.vm(), a1, src_len, src_len)?;
    let new_len = (end - begin).max(0) as usize;
    let elem_size = typed_array_elem_size(kind);
    let new_byte_offset = src_byte_offset + (begin as usize) * elem_size;
    let tv = scope.get(h_this);
    let bv = scope.get(h_buf);
    if is_auto_len && end_is_undef {
        crate::typed_array_es2024::typed_array_species_create(
            scope.vm(),
            tv,
            kind,
            &[bv, Value::from_f64(new_byte_offset as f64)],
            None,
        )
    } else {
        crate::typed_array_es2024::typed_array_species_create(
            scope.vm(),
            tv,
            kind,
            &[
                bv,
                Value::from_f64(new_byte_offset as f64),
                Value::from_f64(new_len as f64),
            ],
            None,
        )
    }
}

/// `ArrayBuffer.prototype.slice(begin, end)` (ES2024 §25.1.5.3 with `SpeciesConstructor`).
pub fn builtin_array_buffer_slice(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(
            vm.make_type_error("ArrayBuffer.prototype.slice called on incompatible receiver")
        );
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::ArrayBuffer) || (hdr.flags() & FLAG_AB_SHARED) != 0 {
        return Err(
            vm.make_type_error("ArrayBuffer.prototype.slice called on incompatible receiver")
        );
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
    if !vm.heap.ept.is_live(ab.ept_handle, EPT_KIND_BUFFER) {
        return Err(vm.make_type_error("Cannot slice a detached ArrayBuffer"));
    }
    let len = hdr.extra as i64;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let a0 = scope.get(h_a0);
    let first = crate::typed_array_es2024::ta_relative_index(scope.vm(), a0, 0, len)?;
    let a1 = scope.get(h_a1);
    let final_idx = crate::typed_array_es2024::ta_relative_index(scope.vm(), a1, len, len)?;
    let new_len = (final_idx - first).max(0) as usize;
    let def_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.array_buffer_ctor);
    let tv = scope.get(h_this);
    let ctor = crate::regexp_es2024::species_constructor(scope.vm(), tv, def_ctor)?;
    let new_val = if ctor == def_ctor {
        let ab = alloc_array_buffer(scope.vm(), new_len)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        Value::from_object(ab)
    } else {
        crate::es2024_wave2::construct_value(scope.vm(), ctor, &[Value::from_f64(new_len as f64)])?
    };
    let h_new = scope.root(new_val);
    let Some(new_ptr) = new_val.as_ptr().filter(|_| new_val.is_object()) else {
        return Err(scope
            .vm()
            .make_type_error("Species constructor did not return an ArrayBuffer"));
    };
    let new_hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(new_ptr) as *const CellHeader) };
    if new_hdr.kind() != Some(CellKind::ArrayBuffer) {
        return Err(scope
            .vm()
            .make_type_error("Species constructor did not return an ArrayBuffer"));
    }
    if new_ptr == scope.get_ptr(h_this) {
        return Err(scope
            .vm()
            .make_type_error("Species constructor returned same ArrayBuffer"));
    }
    if (new_hdr.extra as usize) < new_len {
        return Err(scope
            .vm()
            .make_type_error("Species constructor returned ArrayBuffer too small"));
    }
    let src_ptr = scope.get_ptr(h_this);
    let src_ab = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(src_ptr) as *const ArrayBufferCell) };
    let dst_ab = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(new_ptr) as *const ArrayBufferCell) };
    let (Some((src_dp, src_blen)), Some((dst_dp, dst_blen))) = (
        scope.vm_ref().heap.ept.resolve_buffer_ro(src_ab.ept_handle),
        scope.vm_ref().heap.ept.resolve_buffer_rw(dst_ab.ept_handle),
    ) else {
        return Err(scope
            .vm()
            .make_type_error("Cannot slice a detached ArrayBuffer"));
    };
    if new_len > 0 && (first as usize).saturating_add(new_len) <= src_blen && new_len <= dst_blen {
        unsafe {
            core::ptr::copy(src_dp.add(first as usize), dst_dp, new_len);
        }
    }
    Ok(scope.get(h_new))
}

/// `TypedArray.prototype.set(source, offset = 0)` — supports TypedArrays (including overlapping
/// same-buffer views and cross-type conversions), ordinary Arrays, and array-like objects.
pub fn builtin_typed_array_set(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let Some(dst) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error("TypedArray.prototype.set called on non-TypedArray"));
    };
    let dst_hdr = unsafe { *(vm.heap.ptr_to_raw(dst) as *const CellHeader) };
    if dst_hdr.kind() != Some(CellKind::TypedArray) {
        return Err(vm.make_type_error("TypedArray.prototype.set called on non-TypedArray"));
    }
    let Some(dst_kind) = typed_array_kind_from_u16(dst_hdr.aux()) else {
        return Err(vm.make_type_error("Invalid TypedArray kind"));
    };
    let source = args.first().copied().unwrap_or(Value::UNDEFINED);
    let offset_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let saved_set = vm.push_root(this_val);
    let r_src = vm.push_root(source);
    let offset = if offset_arg.is_undefined() {
        0usize
    } else {
        let n =
            crate::coerce::to_number(vm, offset_arg).inspect_err(|_| vm.pop_roots(saved_set))?;
        if n.is_nan() || n == 0.0 || n.trunc() == 0.0 {
            0usize
        } else if !n.is_finite() || n < 0.0 || n.trunc() > (usize::MAX as f64) {
            vm.pop_roots(saved_set);
            return Err(vm.make_range_error("offset is out of bounds"));
        } else {
            n.trunc() as usize
        }
    };
    let dst = vm.root_at(saved_set).as_ptr().unwrap();
    let source = vm.root_at(r_src);
    vm.pop_roots(saved_set);
    if source.is_null() || source.is_undefined() {
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    }
    let dst_len = unsafe {
        let ta = &*(vm.heap.ptr_to_raw(dst) as *const TypedArrayCell);
        typed_array_effective_len(vm, ta)
    };
    if source.is_object() {
        let src = source.as_ptr().unwrap();
        let src_hdr = unsafe { *(vm.heap.ptr_to_raw(src) as *const CellHeader) };
        match src_hdr.kind() {
            Some(CellKind::TypedArray) => {
                let src_kind =
                    typed_array_kind_from_u16(src_hdr.aux()).unwrap_or(TypedArrayKind::Uint8);
                if crate::typed_array_es2024::is_bigint_ta_kind(dst_kind)
                    != crate::typed_array_es2024::is_bigint_ta_kind(src_kind)
                {
                    return Err(vm.make_type_error(
                        "Cannot mix BigInt and other types, use explicit conversions",
                    ));
                }
                let src_len = unsafe {
                    let ta = &*(vm.heap.ptr_to_raw(src) as *const TypedArrayCell);
                    if is_typed_array_detached(vm, ta) {
                        return Err(vm.make_type_error(
                            "Cannot perform TypedArray.prototype.set on detached buffer",
                        ));
                    }
                    typed_array_effective_len(vm, ta)
                };
                if offset > dst_len || src_len > dst_len - offset {
                    return Err(vm.make_range_error("offset is out of bounds"));
                }
                if src_len == 0 {
                    return Ok(Value::UNDEFINED);
                }
                require_typed_array_writable(vm, dst)?;
                let (s_aux, s_buf, d_aux, d_buf) = unsafe {
                    let s = &*(vm.heap.ptr_to_raw(src) as *const TypedArrayCell);
                    let d = &*(vm.heap.ptr_to_raw(dst) as *const TypedArrayCell);
                    (s.header.aux(), s.buffer, d.header.aux(), d.buffer)
                };
                if s_aux == d_aux {
                    let elem_size = typed_array_elem_size(dst_kind);
                    let nbytes = src_len * elem_size;
                    let s_cell = unsafe { &*(vm.heap.ptr_to_raw(src) as *const TypedArrayCell) };
                    let d_cell = unsafe { &*(vm.heap.ptr_to_raw(dst) as *const TypedArrayCell) };
                    #[cfg(feature = "shared-memory")]
                    let handled_shared = crate::typed_array_shared::ta_shared_set_same_kind(
                        vm, s_cell, d_cell, offset * elem_size, nbytes,
                    );
                    #[cfg(not(feature = "shared-memory"))]
                    let handled_shared = false;
                    if !handled_shared
                        && let (Some(sp), Some(dp)) = (
                            ta_resolve_bytes_ro(vm, s_cell, 0, nbytes),
                            ta_resolve_bytes_rw(vm, d_cell, offset * elem_size, nbytes),
                        )
                    {
                        unsafe { core::ptr::copy(sp, dp, nbytes); }
                    }
                } else if crate::typed_array_es2024::is_bigint_ta_kind(dst_kind) {
                    let mut scope = vm.root_scope();
                    let h_d = scope.root(Value::from_object(dst));
                    let h_s = scope.root(Value::from_object(src));
                    let mut tmp = Vec::with_capacity(src_len);
                    for i in 0..src_len {
                        let sp = scope.get_ptr(h_s);
                        let v = typed_array_get_val(scope.vm(), sp, i)?;
                        tmp.push(scope.root(v));
                    }
                    for (i, hv) in tmp.into_iter().enumerate() {
                        let dp = scope.get_ptr(h_d);
                        let v = scope.get(hv);
                        typed_array_set_val(scope.vm(), dp, offset + i, v)?;
                    }
                } else if s_buf == d_buf {
                    let mut tmp = Vec::with_capacity(src_len);
                    for i in 0..src_len {
                        tmp.push(typed_array_get_f64(vm, src, i));
                    }
                    for (i, n) in tmp.into_iter().enumerate() {
                        typed_array_set_f64(vm, dst, offset + i, n);
                    }
                } else {
                    for i in 0..src_len {
                        let n = typed_array_get_f64(vm, src, i);
                        typed_array_set_f64(vm, dst, offset + i, n);
                    }
                }
                return Ok(Value::UNDEFINED);
            }
            Some(CellKind::Array) => {
                let src_len = array_len(vm, src);
                if offset > dst_len || src_len > dst_len - offset {
                    return Err(vm.make_range_error("offset is out of bounds"));
                }
                let mut scope = vm.root_scope();
                let h_d = scope.root(Value::from_object(dst));
                let h_s = scope.root(Value::from_object(src));
                for i in 0..src_len {
                    let sv = scope.get(h_s);
                    let v = crate::array_generic::elem_get(scope.vm(), sv, i as u64)?;
                    let dp = scope.get_ptr(h_d);
                    typed_array_set_val(scope.vm(), dp, offset + i, v)?;
                }
                return Ok(Value::UNDEFINED);
            }
            _ => {
                let mut scope = vm.root_scope();
                let h_d = scope.root(Value::from_object(dst));
                let h_s = scope.root(source);
                let sv = scope.get(h_s);
                let src_len = crate::array_generic::to_length(scope.vm(), sv)?;
                if (offset as u64) > (dst_len as u64) || src_len > (dst_len - offset) as u64 {
                    return Err(scope.vm().make_range_error("offset is out of bounds"));
                }
                for i in 0..(src_len as usize) {
                    let sv = scope.get(h_s);
                    let v = crate::array_generic::elem_get(scope.vm(), sv, i as u64)?;
                    let dp = scope.get_ptr(h_d);
                    typed_array_set_val(scope.vm(), dp, offset + i, v)?;
                }
                return Ok(Value::UNDEFINED);
            }
        }
    }
    if source.is_string() {
        let s = unsafe { heap_string_to_rust(&vm.heap, source.as_ptr().unwrap()) };
        let units: Vec<u16> = s.encode_utf16().collect();
        let src_len = units.len();
        if offset > dst_len || src_len > dst_len - offset {
            return Err(vm.make_range_error("offset is out of bounds"));
        }
        if src_len > 0 {
            require_typed_array_writable(vm, dst)?;
        }
        let mut scope = vm.root_scope();
        let h_d = scope.root(Value::from_object(dst));
        for (i, u) in units.into_iter().enumerate() {
            let ch = String::from_utf16_lossy(&[u]);
            let sp = scope.vm().alloc_str(&ch).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let dp = scope.get_ptr(h_d);
            typed_array_set_val(scope.vm(), dp, offset + i, Value::from_string(sp))?;
        }
        return Ok(Value::UNDEFINED);
    }
    if offset > dst_len {
        return Err(vm.make_range_error("offset is out of bounds"));
    }
    Ok(Value::UNDEFINED)
}

/// `TypedArray.prototype.fill(value, start?, end?)`.
pub fn builtin_typed_array_fill(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let (_, kind, ta_len) = require_typed_array(vm, this_val, "fill")?;
    let len = ta_len as i64;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_val = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_start = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let h_end = scope.root(args.get(2).copied().unwrap_or(Value::UNDEFINED));
    let raw_val = scope.get(h_val);
    let coerced_val = if crate::typed_array_es2024::is_bigint_ta_kind(kind) {
        let bits = to_bigint_u64(scope.vm(), raw_val)?;
        let bi = if kind == TypedArrayKind::BigInt64 {
            crate::bigint::BigIntVal::from_i64(bits as i64)
        } else {
            crate::bigint::BigIntVal::from_u64(bits)
        };
        crate::bigint::alloc_bigint(scope.vm(), &bi)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?
    } else {
        Value::from_f64(crate::coerce::to_number(scope.vm(), raw_val)?)
    };
    let h_cv = scope.root(coerced_val);
    let s_arg = scope.get(h_start);
    let start = crate::typed_array_es2024::ta_relative_index(scope.vm(), s_arg, 0, len)? as usize;
    let e_arg = scope.get(h_end);
    let end = crate::typed_array_es2024::ta_relative_index(scope.vm(), e_arg, len, len)? as usize;
    let ptr = scope.get_ptr(h_this);
    let ta_check = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(scope.vm_ref(), ta_check) {
        return Err(scope.vm().make_type_error(
            "Cannot perform TypedArray.prototype.fill on a detached ArrayBuffer",
        ));
    }
    if start < end {
        require_typed_array_writable(scope.vm(), ptr)?;
        if kind == TypedArrayKind::Uint8 {
            let b = to_int32(scope.get(h_cv).as_f64().unwrap_or(0.0)) as u8;
            let ta = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if let Some(dp) = ta_resolve_bytes_rw(scope.vm_ref(), ta, start, end - start) {
                unsafe { core::ptr::write_bytes(dp, b, end - start); }
            } else {
                #[cfg(feature = "shared-memory")]
                crate::typed_array_shared::ta_shared_fill_u8(scope.vm_ref(), ta, start, end - start, b);
            }
        } else {
            for i in start..end {
                let p = scope.get_ptr(h_this);
                let cv = scope.get(h_cv);
                typed_array_set_val(scope.vm(), p, i, cv)?;
            }
        }
    }
    Ok(scope.get(h_this))
}

pub(crate) fn require_typed_array(
    vm: &mut Vm,
    this_val: Value,
    method: &str,
) -> Result<(HeapPtr32, TypedArrayKind, usize), Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error(&format!(
            "TypedArray.prototype.{method} called on non-TypedArray"
        )));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::TypedArray) {
        return Err(vm.make_type_error(&format!(
            "TypedArray.prototype.{method} called on non-TypedArray"
        )));
    }
    let Some(kind) = typed_array_kind_from_u16(hdr.aux()) else {
        return Err(vm.make_type_error("Invalid TypedArray kind"));
    };
    let len = unsafe {
        let ta = &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell);
        if is_typed_array_detached(vm, ta) {
            return Err(
                vm.make_type_error("Cannot perform TypedArray operation on a detached ArrayBuffer")
            );
        }
        typed_array_effective_len(vm, ta)
    };
    Ok((ptr, kind, len))
}

/// `TypedArray.prototype.slice(start?, end?)` — returns a newly allocated TypedArray copy.
pub fn builtin_typed_array_slice(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "slice")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let a0 = scope.get(h_a0);
    let begin = crate::typed_array_es2024::ta_relative_index(scope.vm(), a0, 0, len as i64)?;
    let a1 = scope.get(h_a1);
    let end = crate::typed_array_es2024::ta_relative_index(scope.vm(), a1, len as i64, len as i64)?;
    let count = (end - begin).max(0) as usize;
    let tv = scope.get(h_this);
    let out = crate::typed_array_es2024::typed_array_species_create(
        scope.vm(),
        tv,
        kind,
        &[Value::from_f64(count as f64)],
        Some(count),
    )?;
    let h_out = scope.root(out);
    if count > 0 {
        let src_ptr = scope.get_ptr(h_this);
        let ta_check =
            unsafe { &*(scope.vm_ref().heap.ptr_to_raw(src_ptr) as *const TypedArrayCell) };
        if is_typed_array_detached(scope.vm_ref(), ta_check) {
            return Err(scope.vm().make_type_error(
                "Cannot perform TypedArray.prototype.slice on a detached ArrayBuffer",
            ));
        }
        for i in 0..count {
            let sp = scope.get_ptr(h_this);
            let v = typed_array_get_val(scope.vm(), sp, begin as usize + i)?;
            let dp = scope.get_ptr(h_out);
            typed_array_set_val(scope.vm(), dp, i, v)?;
        }
    }
    Ok(scope.get(h_out))
}

/// `TypedArray.prototype.toReversed()` — ES2023 non-mutating reversed TypedArray copy.
pub fn builtin_typed_array_to_reversed(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    let (_ptr, kind, len) = require_typed_array(vm, this_val, "toReversed")?;
    let saved = vm.push_root(this_val);
    let out = alloc_typed_array(vm, kind, len).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(out));
    let src_live = vm.root_at(saved).as_ptr().unwrap();
    let dst_live = vm.root_at(r_out).as_ptr().unwrap();
    for i in 0..len {
        let v = typed_array_get_f64(vm, src_live, len - 1 - i);
        typed_array_set_f64(vm, dst_live, i, v);
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

pub use crate::typed_array_es2024::builtin_typed_array_with;

/// `TypedArray.prototype.toSorted(compareFn?)` — ES2023 non-mutating numeric or comparator sort.
pub fn builtin_typed_array_to_sorted(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let cmp_fn = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !cmp_fn.is_undefined() && !crate::proxy::is_callable(vm, cmp_fn) {
        return Err(
            vm.make_type_error("The comparison function must be either a function or undefined")
        );
    }
    let (_ptr, kind, len) = require_typed_array(vm, this_val, "toSorted")?;
    if matches!(kind, TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64) {
        let mut scope = vm.root_scope();
        let h_src = scope.root(this_val);
        let h_cmp = scope.root(cmp_fn);
        let out = alloc_typed_array(scope.vm(), kind, len)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let src_live = scope.get(h_src);
        let cmp_live = scope.get(h_cmp);
        return crate::typed_array_methods::sort_bigint_typed_array(
            scope.vm(),
            src_live,
            Value::from_object(out),
            kind,
            len,
            cmp_live,
        );
    }
    let saved = vm.push_root(this_val);
    let r_cmp = vm.push_root(cmp_fn);
    let src_live = vm.root_at(saved).as_ptr().unwrap();
    let mut vals: Vec<f64> = (0..len)
        .map(|i| typed_array_get_f64(vm, src_live, i))
        .collect();
    if cmp_fn.is_undefined() {
        // ECMA-262 CompareTypedArrayElements: -0 < +0, NaN sorts last.
        vals.sort_by(|a, b| {
            if a.is_nan() && b.is_nan() {
                core::cmp::Ordering::Equal
            } else if a.is_nan() {
                core::cmp::Ordering::Greater
            } else if b.is_nan() {
                core::cmp::Ordering::Less
            } else if *a == 0.0 && *b == 0.0 {
                a.is_sign_positive().cmp(&b.is_sign_positive())
            } else {
                a.partial_cmp(b).unwrap_or(core::cmp::Ordering::Equal)
            }
        });
    } else {
        for i in 1..vals.len() {
            let mut j = i;
            while j > 0 {
                let cb = vm.root_at(r_cmp);
                let r = vm
                    .call_value(
                        cb,
                        Value::UNDEFINED,
                        &[Value::from_f64(vals[j - 1]), Value::from_f64(vals[j])],
                    )
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let cn = crate::coerce::to_number(vm, r).inspect_err(|_| vm.pop_roots(saved))?;
                if cn > 0.0 {
                    vals.swap(j - 1, j);
                    j -= 1;
                } else {
                    break;
                }
            }
        }
    }
    let out = alloc_typed_array(vm, kind, len).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(out));
    let dst_live = vm.root_at(r_out).as_ptr().unwrap();
    for (i, v) in vals.into_iter().enumerate() {
        typed_array_set_f64(vm, dst_live, i, v);
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

/// `TypedArray.from(source, mapFn?, thisArg?)`.
pub fn builtin_typed_array_from(
    vm: &mut Vm,
    kind: TypedArrayKind,
    args: &[Value],
) -> Result<Value, Value> {
    let src = args.first().copied().unwrap_or(Value::UNDEFINED);
    let map_fn = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let this_arg = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    if !map_fn.is_undefined() && !crate::proxy::is_callable(vm, map_fn) {
        return Err(vm.make_type_error("TypedArray.from mapFn is not a function"));
    }
    let saved = vm.push_root(src);
    let r_map = vm.push_root(map_fn);
    let r_this = vm.push_root(this_arg);
    let items: Vec<Value> = if src.is_object() {
        let ptr = src.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Array) => {
                let n = array_len(vm, ptr);
                let mut v = Vec::with_capacity(n);
                for i in 0..n {
                    v.push(array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i));
                }
                v
            }
            Some(CellKind::TypedArray) => {
                let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
                let n = typed_array_effective_len(vm, ta);
                let mut v = Vec::with_capacity(n);
                for i in 0..n {
                    v.push(typed_array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i));
                }
                v
            }
            _ => {
                let len_v = get_prop_result(vm, vm.root_at(saved), vm.wk.length, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let n = to_length_usize(value_to_number(vm, len_v));
                let mut v = Vec::with_capacity(n);
                for i in 0..n {
                    let atom = vm.roots.atoms.intern(&i.to_string());
                    let elem = get_prop_result(vm, vm.root_at(saved), atom, None)
                        .inspect_err(|_| vm.pop_roots(saved))?;
                    v.push(elem);
                }
                v
            }
        }
    } else if src.is_string() {
        let s = unsafe { heap_string_to_rust(&vm.heap, src.as_ptr().unwrap()) };
        let mut v = Vec::new();
        for ch in s.chars() {
            let cs = vm.alloc_str(&ch.to_string()).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            v.push(Value::from_string(cs));
        }
        v
    } else {
        vm.pop_roots(saved);
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    };
    let n = items.len();
    let item_base = vm.roots.handles.len();
    for &v in &items {
        vm.push_root(v);
    }
    let ta = alloc_typed_array(vm, kind, n).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(ta));
    for i in 0..n {
        let mut val = vm.root_at(item_base + i);
        let mf = vm.root_at(r_map);
        if !mf.is_undefined() {
            let th = vm.root_at(r_this);
            val = vm
                .call_value(mf, th, &[val, Value::from_f64(i as f64)])
                .inspect_err(|_| vm.pop_roots(saved))?;
        }
        let num = crate::coerce::to_number(vm, val).inspect_err(|_| vm.pop_roots(saved))?;
        typed_array_set_f64(vm, vm.root_at(r_out).as_ptr().unwrap(), i, num);
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

/// `TypedArray.of(...items)`.
pub fn builtin_typed_array_of(
    vm: &mut Vm,
    kind: TypedArrayKind,
    args: &[Value],
) -> Result<Value, Value> {
    let saved = vm.roots.handles.len();
    for &v in args {
        vm.push_root(v);
    }
    let ta = alloc_typed_array(vm, kind, args.len()).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(ta));
    for i in 0..args.len() {
        let num = crate::coerce::to_number(vm, vm.root_at(saved + i))
            .inspect_err(|_| vm.pop_roots(saved))?;
        typed_array_set_f64(vm, vm.root_at(r_out).as_ptr().unwrap(), i, num);
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

pub use crate::typed_array_methods::{
    AB_OP_DETACHED, AB_OP_MAX_BYTE_LENGTH, AB_OP_RESIZABLE, AB_OP_RESIZE, AB_OP_TRANSFER,
    AB_OP_TRANSFER_FIXED, builtin_array_buffer_proto_op,
};
