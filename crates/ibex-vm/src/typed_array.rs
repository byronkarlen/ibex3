//! `ArrayBuffer` and `TypedArray` view allocation, indexed access, `subarray`, `set`, and `fill`.
//!
//! Preserves shared `ArrayBuffer` windows (`byte_offset`, `byte_len`, `elem_len`) across
//! constructor buffer views and derived `.subarray(...)` views, and supports TypedArray,
//! ordinary Array, and array-like sources in `TypedArray.prototype.set` including overlapping
//! same-buffer copies.

use crate::object::{array_get, array_len, get_prop_result, to_int32, value_to_number};
use crate::string::{heap_string_to_rust, js_str_to_f64};
use crate::vm::Vm;
use ibex_heap::{
    ArrayBufferCell, CellHeader, CellKind, FLAG_EXTERNAL, OutOfMemory, TypedArrayCell,
    TypedArrayKind,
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
fn proto_for_kind(vm: &Vm, kind: TypedArrayKind) -> HeapPtr32 {
    match kind {
        TypedArrayKind::Int32 => vm.roots.intrinsics.int32_array_proto,
        TypedArrayKind::Float64 => vm.roots.intrinsics.float64_array_proto,
        _ => vm.roots.intrinsics.uint8_array_proto,
    }
}

pub fn alloc_array_buffer(vm: &mut Vm, byte_len: usize) -> Result<HeapPtr32, OutOfMemory> {
    if vm.heap.is_poisoned() || byte_len > vm.heap.max_heap_bytes {
        vm.heap.poison();
        return Err(OutOfMemory);
    }
    let data = vec![0u8; byte_len].into_boxed_slice();
    alloc_array_buffer_from_box(vm, data)
}

/// Allocate an `ArrayBufferCell` adopting an existing caller-owned `Box<[u8]>` with zero copies.
///
/// @ref LLP 0007#23-framebuffer--ringslab--single-writer-ping-pong-numeric--command-arena — zero-copy buffer adoption
pub fn alloc_array_buffer_from_box(
    vm: &mut Vm,
    data: Box<[u8]>,
) -> Result<HeapPtr32, OutOfMemory> {
    let byte_len = data.len();
    if vm.heap.is_poisoned() || byte_len > vm.heap.max_heap_bytes {
        vm.heap.poison();
        return Err(OutOfMemory);
    }
    vm.sync_heap_from_state();
    let prev_gcs = vm.heap.minor_gcs + vm.heap.major_gcs;
    let (ext_id, data_ptr) = vm.heap.alloc_external_gc(data, &mut vm.roots)?;
    if vm.heap.minor_gcs + vm.heap.major_gcs != prev_gcs {
        vm.shapes.bump_proto_epoch();
    }
    vm.sync_state_from_heap();
    let ptr = vm.alloc_gc(core::mem::size_of::<ArrayBufferCell>())?;
    unsafe {
        let ab = vm.heap.ptr_to_raw(ptr) as *mut ArrayBufferCell;
        (*ab).header = CellHeader::new(CellKind::ArrayBuffer, FLAG_EXTERNAL, 0, byte_len as u32);
        (*ab).ext_id = ext_id;
        (*ab).pad = 0;
        (*ab).data_ptr = data_ptr;
    }
    Ok(ptr)
}

/// Allocate a `TypedArrayCell` viewing `ab_ptr[byte_offset .. byte_offset + elem_len * elem_size]`.
pub fn alloc_typed_array_view(
    vm: &mut Vm,
    kind: TypedArrayKind,
    ab_ptr: HeapPtr32,
    byte_offset: usize,
    elem_len: usize,
) -> Result<HeapPtr32, OutOfMemory> {
    let elem_size = typed_array_elem_size(kind);
    let byte_len = elem_len.checked_mul(elem_size).ok_or(OutOfMemory)?;
    let saved = vm.push_root(Value::from_object(ab_ptr));
    let ta = vm.alloc_gc(core::mem::size_of::<TypedArrayCell>())?;
    let ab_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    let base_ptr = unsafe {
        let ab = vm.heap.ptr_to_raw(ab_live) as *mut ArrayBufferCell;
        let views = (*ab).header.aux().saturating_add(1);
        (*ab).header = CellHeader::new(
            CellKind::ArrayBuffer,
            (*ab).header.flags(),
            views,
            (*ab).header.extra,
        );
        (*ab).data_ptr
    };
    let data_ptr = if base_ptr.is_null() {
        core::ptr::null_mut()
    } else if byte_offset == 0 {
        base_ptr
    } else {
        unsafe { base_ptr.add(byte_offset) }
    };
    let proto = proto_for_kind(vm, kind);
    unsafe {
        let cell = vm.heap.ptr_to_raw(ta) as *mut TypedArrayCell;
        (*cell).header = CellHeader::new(CellKind::TypedArray, 0, kind as u16, elem_len as u32);
        (*cell).buffer = ab_live;
        (*cell).byte_offset = byte_offset as u32;
        (*cell).byte_len = byte_len as u32;
        (*cell).proto = proto;
        (*cell).data_ptr = data_ptr;
    }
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
    if ta.data_ptr.is_null() {
        return true;
    }
    if !ta.buffer.is_null() {
        let ab = unsafe { &*(vm.heap.ptr_to_raw(ta.buffer) as *const ArrayBufferCell) };
        return ab.data_ptr.is_null();
    }
    false
}

#[inline(always)]
pub fn typed_array_effective_len(vm: &Vm, ta: &TypedArrayCell) -> usize {
    if is_typed_array_detached(vm, ta) {
        0
    } else {
        ta.header.extra as usize
    }
}

#[inline]
pub fn typed_array_get_f64(vm: &Vm, ta_ptr: HeapPtr32, idx: usize) -> f64 {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if idx >= typed_array_effective_len(vm, ta) {
        return f64::NAN;
    }
    unsafe {
        match ta.header.aux() {
            0 | 2 => *ta.data_ptr.add(idx) as f64,
            1 => *(ta.data_ptr.add(idx) as *const i8) as f64,
            3 => core::ptr::read_unaligned((ta.data_ptr as *const i16).add(idx)) as f64,
            4 => core::ptr::read_unaligned((ta.data_ptr as *const u16).add(idx)) as f64,
            5 => core::ptr::read_unaligned((ta.data_ptr as *const i32).add(idx)) as f64,
            6 => core::ptr::read_unaligned((ta.data_ptr as *const u32).add(idx)) as f64,
            7 => core::ptr::read_unaligned((ta.data_ptr as *const f32).add(idx)) as f64,
            8 => core::ptr::read_unaligned((ta.data_ptr as *const f64).add(idx)),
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
            let v = unsafe { core::ptr::read_unaligned((ta.data_ptr as *const i64).add(idx)) };
            crate::bigint::alloc_bigint(vm, &crate::bigint::BigIntVal::from_i64(v))
                .map_err(|_| vm.make_range_error("Out of memory"))
        }
        10 => {
            let v = unsafe { core::ptr::read_unaligned((ta.data_ptr as *const u64).add(idx)) };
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
    let aux = unsafe { (*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell)).header.aux() };
    if aux == 9 || aux == 10 {
        let saved = vm.push_root(Value::from_object(ta_ptr));
        let u = to_bigint_u64(vm, val).inspect_err(|_| vm.pop_roots(saved))?;
        let live_ptr = vm.root_at(saved).as_ptr().unwrap();
        vm.pop_roots(saved);
        let ta = unsafe { &*(vm.heap.ptr_to_raw(live_ptr) as *const TypedArrayCell) };
        if idx < typed_array_effective_len(vm, ta) {
            unsafe {
                core::ptr::write_unaligned((ta.data_ptr as *mut u64).add(idx), u);
            }
        }
        return Ok(());
    }
    let n = crate::coerce::to_number(vm, val)?;
    typed_array_set_f64(vm, ta_ptr, idx, n);
    Ok(())
}

fn to_bigint_u64(vm: &mut Vm, val: Value) -> Result<u64, Value> {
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
        let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), prim.as_ptr().unwrap()) };
        if let Ok(bi) = crate::bigint::BigIntVal::parse_str(s.trim()) {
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
    unsafe {
        match ta.header.aux() {
            0 => *ta.data_ptr.add(idx) = to_int32(n) as u8,
            1 => *(ta.data_ptr.add(idx) as *mut i8) = to_int32(n) as i8,
            2 => *ta.data_ptr.add(idx) = n.clamp(0.0, 255.0).round_ties_even() as u8,
            3 => core::ptr::write_unaligned((ta.data_ptr as *mut i16).add(idx), to_int32(n) as i16),
            4 => core::ptr::write_unaligned((ta.data_ptr as *mut u16).add(idx), to_int32(n) as u16),
            5 => core::ptr::write_unaligned((ta.data_ptr as *mut i32).add(idx), to_int32(n)),
            6 => core::ptr::write_unaligned((ta.data_ptr as *mut u32).add(idx), to_int32(n) as u32),
            7 => core::ptr::write_unaligned((ta.data_ptr as *mut f32).add(idx), n as f32),
            8 => core::ptr::write_unaligned((ta.data_ptr as *mut f64).add(idx), n),
            _ => {}
        }
    }
}

#[inline]
pub fn typed_array_set(vm: &Vm, ta_ptr: HeapPtr32, idx: usize, val: Value) {
    let n = value_to_number(vm, val);
    typed_array_set_f64(vm, ta_ptr, idx, n);
}

fn parse_ta_index(vm: &mut Vm, v: Value, msg: &str) -> Result<usize, Value> {
    if v.is_undefined() {
        return Ok(0);
    }
    let n = value_to_number(vm, v);
    if n.is_nan() || n == 0.0 {
        return Ok(0);
    }
    if !n.is_finite() || n < 0.0 {
        return Err(vm.make_range_error(msg));
    }
    let t = n.trunc();
    if t > (u32::MAX as f64) {
        return Err(vm.make_range_error(msg));
    }
    Ok(t as usize)
}

pub(crate) fn relative_index(vm: &Vm, arg: Option<Value>, default: i64, len: i64) -> i64 {
    let Some(v) = arg else {
        return default;
    };
    if v.is_undefined() {
        return default;
    }
    let n = value_to_number(vm, v);
    if n.is_nan() {
        return 0;
    }
    if n.is_infinite() {
        return if n.is_sign_negative() { 0 } else { len };
    }
    let k = n.trunc() as i64;
    if k < 0 {
        (len + k).max(0)
    } else {
        k.min(len)
    }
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
                let buf_byte_len = hdr.extra as usize;
                let byte_offset = match args.get(1).copied() {
                    None => 0,
                    Some(v) if v.is_undefined() => 0,
                    Some(v) => parse_ta_index(vm, v, "Invalid typed array offset")?,
                };
                if !byte_offset.is_multiple_of(elem_size) {
                    return Err(vm.make_range_error(
                        "start offset of TypedArray should be a multiple of element size",
                    ));
                }
                if byte_offset > buf_byte_len {
                    return Err(vm.make_range_error(
                        "Start offset is outside the bounds of the buffer",
                    ));
                }
                let elem_len = match args.get(2).copied() {
                    None => {
                        let rem = buf_byte_len - byte_offset;
                        if !rem.is_multiple_of(elem_size) {
                            return Err(vm.make_range_error(
                                "byte length of TypedArray should be a multiple of element size",
                            ));
                        }
                        rem / elem_size
                    }
                    Some(v) if v.is_undefined() => {
                        let rem = buf_byte_len - byte_offset;
                        if !rem.is_multiple_of(elem_size) {
                            return Err(vm.make_range_error(
                                "byte length of TypedArray should be a multiple of element size",
                            ));
                        }
                        rem / elem_size
                    }
                    Some(v) => {
                        let n = parse_ta_index(vm, v, "Invalid typed array length")?;
                        let end = n
                            .checked_mul(elem_size)
                            .and_then(|b| byte_offset.checked_add(b));
                        if end.is_none_or(|e| e > buf_byte_len) {
                            return Err(vm.make_range_error("Invalid typed array length"));
                        }
                        n
                    }
                };
                let ta = alloc_typed_array_view(vm, kind, ptr, byte_offset, elem_len)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                return Ok(Value::from_object(ta));
            }
            Some(CellKind::TypedArray) => {
                let n = hdr.extra as usize;
                let saved = vm.push_root(first);
                let ta = alloc_typed_array(vm, kind, n)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                let tr = vm.push_root(Value::from_object(ta));
                for i in 0..n {
                    let src_live = vm.root_at(saved).as_ptr().unwrap();
                    let v = typed_array_get_val(vm, src_live, i).inspect_err(|_| vm.pop_roots(saved))?;
                    let dst_live = vm.root_at(tr).as_ptr().unwrap();
                    typed_array_set_val(vm, dst_live, i, v).inspect_err(|_| vm.pop_roots(saved))?;
                }
                let out = vm.root_at(tr);
                vm.pop_roots(saved);
                return Ok(out);
            }
            Some(CellKind::Array) => {
                let n = array_len(vm, ptr);
                let saved = vm.push_root(first);
                let ta = alloc_typed_array(vm, kind, n)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                let tr = vm.push_root(Value::from_object(ta));
                for i in 0..n {
                    let elem = array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i);
                    typed_array_set_val(vm, vm.root_at(tr).as_ptr().unwrap(), i, elem)
                        .inspect_err(|_| vm.pop_roots(saved))?;
                }
                let out = vm.root_at(tr);
                vm.pop_roots(saved);
                return Ok(out);
            }
            _ => {
                let saved = vm.push_root(first);
                let sym_iter_key =
                    crate::collections::symbol_to_prop_key(crate::collections::SYM_ITERATOR);
                let iter_atom = vm.roots.atoms.intern(&sym_iter_key);
                let iter_fn = get_prop_result(vm, vm.root_at(saved), iter_atom, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                if !iter_fn.is_undefined() && !iter_fn.is_null() {
                    let items = crate::collections::collect_iterable(vm, vm.root_at(saved))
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
                let n = to_length_usize(value_to_number(vm, len_v));
                let ta = alloc_typed_array(vm, kind, n)
                    .map_err(|_| {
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
            (ta.header.extra as i64, ta.byte_offset as usize, ta.buffer)
        }
    };
    let begin = relative_index(vm, args.first().copied(), 0, src_len);
    let end = relative_index(vm, args.get(1).copied(), src_len, src_len);
    let new_len = (end - begin).max(0) as usize;
    let elem_size = typed_array_elem_size(kind);
    let new_byte_offset = src_byte_offset + (begin as usize) * elem_size;
    // ES2024 23.2.3.28: consult SpeciesConstructor(O, defaultConstructor)
    let saved = vm.push_root(this_val);
    let r_buf = vm.push_root(Value::from_object(src_buf));
    let a_ctor = vm.roots.atoms.intern("constructor");
    let ctor = crate::object::get_prop_result(vm, vm.root_at(saved), a_ctor, None)
        .inspect_err(|_| vm.pop_roots(saved))?;
    if !ctor.is_undefined() {
        if !ctor.is_object() {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("constructor property is not an object"));
        }
        let r_ctor = vm.push_root(ctor);
        let a_sp = vm.roots.atoms.intern(&crate::collections::symbol_to_prop_key(
            crate::collections::SYM_SPECIES,
        ));
        let sp = crate::object::get_prop_result(vm, vm.root_at(r_ctor), a_sp, None)
            .inspect_err(|_| vm.pop_roots(saved))?;
        if !sp.is_undefined() && !sp.is_null() && !crate::proxy::is_callable(vm, sp) {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("Species is not a constructor"));
        }
    }
    let buf_live = vm.root_at(r_buf).as_ptr().unwrap();
    vm.pop_roots(saved);
    let view = alloc_typed_array_view(vm, kind, buf_live, new_byte_offset, new_len)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_object(view))
}

/// `ArrayBuffer.prototype.slice(begin, end)` (ES2015 §24.1.4.3).
pub fn builtin_array_buffer_slice(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error("ArrayBuffer.prototype.slice called on incompatible receiver"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::ArrayBuffer) {
        return Err(vm.make_type_error("ArrayBuffer.prototype.slice called on incompatible receiver"));
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
    if ab.data_ptr.is_null() {
        return Err(vm.make_type_error("Cannot slice a detached ArrayBuffer"));
    }
    let len = hdr.extra as i64;
    let clamp = |v: Value, default: i64| -> i64 {
        if v.is_undefined() {
            return default;
        }
        let n = value_to_number(vm, v);
        let rel = if n.is_nan() || n == 0.0 {
            0i64
        } else if n == f64::INFINITY {
            len
        } else if n == f64::NEG_INFINITY {
            0
        } else {
            n.trunc() as i64
        };
        if rel < 0 {
            (len + rel).max(0)
        } else {
            rel.min(len)
        }
    };
    let first = clamp(args.first().copied().unwrap_or(Value::UNDEFINED), 0);
    let final_idx = clamp(args.get(1).copied().unwrap_or(Value::UNDEFINED), len);
    let new_len = (final_idx - first).max(0) as usize;
    let mut copy = vec![0u8; new_len];
    if new_len > 0 {
        let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
        if ab.data_ptr.is_null() {
            return Err(vm.make_type_error("Cannot slice a detached ArrayBuffer"));
        }
        unsafe {
            core::ptr::copy_nonoverlapping(ab.data_ptr.add(first as usize), copy.as_mut_ptr(), new_len);
        }
    }
    let new_ab = alloc_array_buffer_from_box(vm, copy.into_boxed_slice())
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_object(new_ab))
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
        let n = crate::coerce::to_number(vm, offset_arg).inspect_err(|_| vm.pop_roots(saved_set))?;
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
                let src_len = unsafe {
                    let ta = &*(vm.heap.ptr_to_raw(src) as *const TypedArrayCell);
                    typed_array_effective_len(vm, ta)
                };
                if offset > dst_len || src_len > dst_len - offset {
                    return Err(vm.make_range_error("offset is out of bounds"));
                }
                if src_len == 0 {
                    return Ok(Value::UNDEFINED);
                }
                let (s_aux, s_buf, s_data, d_aux, d_buf, d_data) = unsafe {
                    let s = &*(vm.heap.ptr_to_raw(src) as *const TypedArrayCell);
                    let d = &*(vm.heap.ptr_to_raw(dst) as *const TypedArrayCell);
                    (
                        s.header.aux(),
                        s.buffer,
                        s.data_ptr,
                        d.header.aux(),
                        d.buffer,
                        d.data_ptr,
                    )
                };
                if s_aux == d_aux {
                    let elem_size = typed_array_elem_size(dst_kind);
                    unsafe {
                        core::ptr::copy(
                            s_data,
                            d_data.add(offset * elem_size),
                            src_len * elem_size,
                        );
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
                for i in 0..src_len {
                    let v = array_get(vm, src, i);
                    typed_array_set(vm, dst, offset + i, v);
                }
                return Ok(Value::UNDEFINED);
            }
            _ => {
                let saved = vm.push_root(this_val);
                vm.push_root(source);
                let len_v = get_prop_result(vm, vm.root_at(saved + 1), vm.wk.length, None)?;
                let src_len = to_length_usize(value_to_number(vm, len_v));
                if offset > dst_len || src_len > dst_len - offset {
                    vm.pop_roots(saved);
                    return Err(vm.make_range_error("offset is out of bounds"));
                }
                for i in 0..src_len {
                    let atom = vm.roots.atoms.intern(&i.to_string());
                    let v = get_prop_result(vm, vm.root_at(saved + 1), atom, None)?;
                    let dst_live = vm.root_at(saved).as_ptr().unwrap();
                    typed_array_set(vm, dst_live, offset + i, v);
                }
                vm.pop_roots(saved);
                return Ok(Value::UNDEFINED);
            }
        }
    }
    if source.is_string() {
        let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), source.as_ptr().unwrap()) };
        let units: Vec<u16> = s.encode_utf16().collect();
        let src_len = units.len();
        if offset > dst_len || src_len > dst_len - offset {
            return Err(vm.make_range_error("offset is out of bounds"));
        }
        for (i, u) in units.into_iter().enumerate() {
            let ch = String::from_utf16_lossy(&[u]);
            typed_array_set_f64(vm, dst, offset + i, js_str_to_f64(&ch));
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
    if let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::TypedArray) {
            let ta_len = unsafe {
                let ta = &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell);
                typed_array_effective_len(vm, ta)
            };
            let len = ta_len as i64;
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            let start = relative_index(vm, args.get(1).copied(), 0, len) as usize;
            let end = relative_index(vm, args.get(2).copied(), len, len) as usize;
            if start < end {
                let n = value_to_number(vm, val);
                let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
                if ta.header.aux() == (TypedArrayKind::Uint8 as u16) {
                    let b = to_int32(n) as u8;
                    unsafe { core::ptr::write_bytes(ta.data_ptr.add(start), b, end - start) };
                } else {
                    for i in start..end {
                        typed_array_set_f64(vm, ptr, i, n);
                    }
                }
            }
        }
    }
    Ok(this_val)
}

pub(crate) fn require_typed_array(vm: &mut Vm, this_val: Value, method: &str) -> Result<(HeapPtr32, TypedArrayKind, usize), Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error(&format!("TypedArray.prototype.{method} called on non-TypedArray")));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::TypedArray) {
        return Err(vm.make_type_error(&format!("TypedArray.prototype.{method} called on non-TypedArray")));
    }
    let Some(kind) = typed_array_kind_from_u16(hdr.aux()) else {
        return Err(vm.make_type_error("Invalid TypedArray kind"));
    };
    let len = unsafe {
        let ta = &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell);
        if is_typed_array_detached(vm, ta) {
            return Err(vm.make_type_error("Cannot perform TypedArray operation on a detached ArrayBuffer"));
        }
        ta.header.extra as usize
    };
    Ok((ptr, kind, len))
}

/// `TypedArray.prototype.slice(start?, end?)` — returns a newly allocated TypedArray copy.
pub fn builtin_typed_array_slice(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let (_ptr, kind, len) = require_typed_array(vm, this_val, "slice")?;
    let saved = vm.push_root(this_val);
    let begin = relative_index(vm, args.first().copied(), 0, len as i64);
    let end = relative_index(vm, args.get(1).copied(), len as i64, len as i64);
    let count = (end - begin).max(0) as usize;
    let out = alloc_typed_array(vm, kind, count).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(out));
    let src_live = vm.root_at(saved).as_ptr().unwrap();
    let dst_live = vm.root_at(r_out).as_ptr().unwrap();
    for i in 0..count {
        let v = typed_array_get_f64(vm, src_live, begin as usize + i);
        typed_array_set_f64(vm, dst_live, i, v);
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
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

/// `TypedArray.prototype.with(index, value)` — ES2023 non-mutating replacement.
pub fn builtin_typed_array_with(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let (_ptr, kind, len) = require_typed_array(vm, this_val, "with")?;
    let saved = vm.push_root(this_val);
    let r_idx = vm.push_root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let r_val = vm.push_root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let rel_n = crate::coerce::to_number(vm, vm.root_at(r_idx))
        .inspect_err(|_| vm.pop_roots(saved))?;
    let num_v = crate::coerce::to_number(vm, vm.root_at(r_val))
        .inspect_err(|_| vm.pop_roots(saved))?;
    if rel_n.is_infinite() {
        vm.pop_roots(saved);
        return Err(vm.make_range_error("Invalid index"));
    }
    let rel = if rel_n.is_nan() { 0i64 } else { rel_n.trunc() as i64 };
    let actual = if rel >= 0 { rel } else { len as i64 + rel };
    if actual < 0 || actual >= len as i64 {
        vm.pop_roots(saved);
        return Err(vm.make_range_error("Invalid index"));
    }
    let out = alloc_typed_array(vm, kind, len).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(out));
    let src_live = vm.root_at(saved).as_ptr().unwrap();
    let dst_live = vm.root_at(r_out).as_ptr().unwrap();
    for i in 0..len {
        let v = if i == actual as usize {
            num_v
        } else {
            typed_array_get_f64(vm, src_live, i)
        };
        typed_array_set_f64(vm, dst_live, i, v);
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

/// `TypedArray.prototype.toSorted(compareFn?)` — ES2023 non-mutating numeric or comparator sort.
pub fn builtin_typed_array_to_sorted(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let cmp_fn = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !cmp_fn.is_undefined() && !crate::proxy::is_callable(vm, cmp_fn) {
        return Err(vm.make_type_error(
            "The comparison function must be either a function or undefined",
        ));
    }
    let (_ptr, kind, len) = require_typed_array(vm, this_val, "toSorted")?;
    let saved = vm.push_root(this_val);
    let r_cmp = vm.push_root(cmp_fn);
    let src_live = vm.root_at(saved).as_ptr().unwrap();
    let mut vals: Vec<f64> = (0..len).map(|i| typed_array_get_f64(vm, src_live, i)).collect();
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
        let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), src.as_ptr().unwrap()) };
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
