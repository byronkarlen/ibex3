//! `ElementsKind` arrays (`PackedDouble`, `PackedValues`, `HoleyValues`), hole-safe length
//! transitions, element deletion, and `Array.prototype.copyWithin`.
//!
//! Invariant: whenever an array has `ElementsKind::PackedDouble`, `da.len == arr.header.extra`
//! and every index `0..len` is present. Growing length or deleting elements transitions to
//! `ElementsKind::HoleyValues` where holes are represented by `SmallValue::EMPTY` (distinct
//! from explicitly stored `SmallValue::UNDEFINED`).

use crate::array_generic::{
    elem_delete, elem_get, elem_has, elem_set, require_coercible, to_length,
};
use crate::object::{put_own_prop_unchecked, read_own_slot};
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, DoubleArrayCell, ElementsKind, ObjectCell, OutOfMemory,
    SmallValueArrayCell, double_array_size, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

/// Minimum index before a 4x capacity jump is routed to sparse `ArrayCell.props` storage.
const SPARSE_GAP_MIN: usize = 1_024;
/// Hard ceiling on dense backing-store capacity (64M elements) so `next_power_of_two` and
/// `sv_array_size` / `double_array_size` never overflow `u32`.
const MAX_DENSE_ARRAY_CAP: usize = 1 << 26;
/// Maximum dense array index guaranteed below sparse backing threshold.
pub const DENSE_INDEX_LIMIT: usize = 1_000_000;

#[inline]
fn is_sparse_index(idx: usize, cap: usize) -> bool {
    idx >= MAX_DENSE_ARRAY_CAP
        || (idx >= SPARSE_GAP_MIN
            && (idx >= cap.saturating_mul(4) || idx.saturating_sub(cap) > SPARSE_GAP_MIN))
}

#[inline]
fn format_u32_buf(mut n: u32, buf: &mut [u8; 10]) -> &str {
    let mut i = 10;
    if n == 0 {
        buf[9] = b'0';
        return unsafe { core::str::from_utf8_unchecked(&buf[9..]) };
    }
    while n > 0 {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
    }
    unsafe { core::str::from_utf8_unchecked(&buf[i..]) }
}

#[inline]
fn sparse_lookup(vm: &Vm, props: HeapPtr32, idx: usize) -> Option<crate::shape::PropDesc> {
    if props.is_null() || idx >= u32::MAX as usize {
        return None;
    }
    let mut buf = [0u8; 10];
    let key = format_u32_buf(idx as u32, &mut buf);
    let atom = *vm.roots.atoms.by_name.get(key)?;
    let ps = unsafe {
        (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
            .header
            .extra
    };
    vm.shapes.lookup(ps, atom)
}

/// @ref LLP 0007.011#24-nursery-bump-alloc-for-nativefncell-arraycell--promise-reactions-pic_cachers-arrayrs-promisers — dual nursery bump-alloc for storage + ArrayCell
pub fn alloc_array(
    vm: &mut Vm,
    initial_cap: usize,
    kind: ElementsKind,
) -> Result<HeapPtr32, OutOfMemory> {
    let cap = initial_cap.max(4) as u32;
    if vm.can_nursery_bump() && cap <= 1024 {
        let storage_sz = match kind {
            ElementsKind::PackedDouble => double_array_size(cap),
            _ => sv_array_size(cap),
        } as u32;
        let arr_sz = ibex_heap::align8(core::mem::size_of::<ArrayCell>()) as u32;
        let off = vm.state.nursery_ptr;
        if let Some(arr_off) = off.checked_add(storage_sz)
            && let Some(next) = arr_off.checked_add(arr_sz)
            && next <= vm.state.nursery_end
        {
            vm.state.nursery_ptr = next;
            vm.heap.nursery_ptr = next;
            let storage = HeapPtr32::new(off);
            let arr = HeapPtr32::new(arr_off);
            let aproto = vm.roots.intrinsics.array_proto;
            let root_shape = vm.shapes.root_shape_id();
            unsafe {
                let base = vm.state.cage_base;
                let st_raw = base.add(off as usize);
                match kind {
                    ElementsKind::PackedDouble => {
                        let c = st_raw as *mut DoubleArrayCell;
                        (*c).header = CellHeader::new(CellKind::DoubleArray, 0, 0, cap);
                        (*c).len = 0;
                        (*c).pad = 0;
                    }
                    _ => {
                        let c = st_raw as *mut SmallValueArrayCell;
                        (*c).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, cap);
                        (*c).len = 0;
                        (*c).pad = 0;
                        core::slice::from_raw_parts_mut(
                            st_raw.add(core::mem::size_of::<SmallValueArrayCell>())
                                as *mut SmallValue,
                            cap as usize,
                        )
                        .fill(SmallValue::EMPTY);
                    }
                }
                let cell = base.add(arr_off as usize) as *mut ArrayCell;
                (*cell).header = CellHeader::new(CellKind::Array, 0, kind as u16, 0);
                (*cell).proto = aproto;
                (*cell).storage = storage;
                (*cell).props = HeapPtr32::NULL;
                (*cell).shape_id = root_shape;
            }
            return Ok(arr);
        }
    }
    let storage = match kind {
        ElementsKind::PackedDouble => {
            let p = vm.alloc_gc(double_array_size(cap))?;
            unsafe {
                let raw = vm.heap.ptr_to_raw(p);
                let c = raw as *mut DoubleArrayCell;
                (*c).header = CellHeader::new(CellKind::DoubleArray, 0, 0, cap);
                (*c).len = 0;
                (*c).pad = 0;
            }
            p
        }
        _ => {
            let p = vm.alloc_gc(sv_array_size(cap))?;
            unsafe {
                let raw = vm.heap.ptr_to_raw(p);
                let c = raw as *mut SmallValueArrayCell;
                (*c).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, cap);
                (*c).len = 0;
                (*c).pad = 0;
                let elems = core::slice::from_raw_parts_mut(
                    raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                    cap as usize,
                );
                elems.fill(SmallValue::EMPTY);
            }
            p
        }
    };
    let saved = vm.push_root(Value::from_cell(storage));
    let arr = vm.alloc_gc(core::mem::size_of::<ArrayCell>())?;
    let storage_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    let aproto = vm.roots.intrinsics.array_proto;
    unsafe {
        let cell = vm.heap.ptr_to_raw(arr) as *mut ArrayCell;
        (*cell).header = CellHeader::new(CellKind::Array, 0, kind as u16, 0);
        (*cell).proto = aproto;
        (*cell).storage = storage_live;
        (*cell).props = HeapPtr32::NULL;
        (*cell).shape_id = vm.shapes.root_shape_id();
    }
    Ok(arr)
}

#[inline]
pub fn array_len(vm: &Vm, arr_ptr: HeapPtr32) -> usize {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(arr_ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Array) {
        return 0;
    }
    hdr.extra as usize
}

#[inline]
pub fn array_has(vm: &Vm, arr_ptr: HeapPtr32, idx: usize) -> bool {
    let raw = vm.heap.ptr_to_raw(arr_ptr);
    let arr = unsafe { &*(raw as *const ArrayCell) };
    let len = arr.header.extra as usize;
    if idx >= len {
        return false;
    }
    if !arr.storage.is_null() {
        let st_raw = vm.heap.ptr_to_raw(arr.storage);
        if arr.header.aux() == (ElementsKind::PackedDouble as u16) {
            let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
            if idx < da.len as usize {
                return true;
            }
        } else {
            let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
            if idx < sva.len as usize {
                let sv = unsafe {
                    *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                        .add(idx)
                };
                if sv != SmallValue::EMPTY {
                    return true;
                }
            }
        }
    }
    if !arr.props.is_null() {
        return sparse_lookup(vm, arr.props, idx).is_some();
    }
    false
}

/// Read an own dense array element at `idx` (ignoring `arr.props` sparse/accessor slots).
#[inline]
pub(crate) fn array_get_dense(vm: &Vm, arr_ptr: HeapPtr32, idx: usize) -> Option<Value> {
    let arr = unsafe { &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell) };
    if arr.header.kind() != Some(CellKind::Array)
        || idx >= arr.header.extra as usize
        || arr.storage.is_null()
    {
        return None;
    }
    let st_raw = vm.heap.ptr_to_raw(arr.storage);
    match arr.header.aux() {
        0 => {
            let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
            if idx < da.len as usize {
                let d = unsafe {
                    *(st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64).add(idx)
                };
                return Some(Value::from_f64(d));
            }
        }
        _ => {
            let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
            if idx < sva.len as usize {
                let sv = unsafe {
                    *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                        .add(idx)
                };
                if sv != SmallValue::EMPTY {
                    return Some(vm.unpack_small_value(sv));
                }
            }
        }
    }
    None
}

/// Delete an array element at `idx`, creating a hole (`SmallValue::EMPTY`) without shrinking `length`.
pub fn array_delete(vm: &mut Vm, arr_ptr: HeapPtr32, idx: usize) -> Result<bool, OutOfMemory> {
    let (kind, len) = unsafe {
        let arr = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
        (arr.header.aux(), arr.header.extra as usize)
    };
    if idx >= len {
        return Ok(true);
    }
    let saved = vm.push_root(Value::from_object(arr_ptr));
    if kind == (ElementsKind::PackedDouble as u16) {
        let cap = unsafe {
            let arr = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
            if arr.storage.is_null() {
                0
            } else {
                (*(vm.heap.ptr_to_raw(arr.storage) as *const DoubleArrayCell))
                    .header
                    .extra as usize
            }
        };
        array_transition_double_to_values(vm, arr_ptr, ElementsKind::HoleyValues, len.min(cap))?;
    }
    let arr_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    let props_ptr = unsafe {
        let arr = &mut *(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell);
        arr.header = CellHeader::new(
            CellKind::Array,
            arr.header.flags(),
            ElementsKind::HoleyValues as u16,
            arr.header.extra,
        );
        if !arr.storage.is_null() {
            let st_raw = vm.heap.ptr_to_raw(arr.storage);
            let sva = &*(st_raw as *const SmallValueArrayCell);
            if idx < sva.len as usize {
                *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue)
                    .add(idx) = SmallValue::EMPTY;
            }
        }
        arr.props
    };
    if !props_ptr.is_null() && idx < u32::MAX as usize {
        let mut buf = [0u8; 10];
        let key = format_u32_buf(idx as u32, &mut buf);
        if let Some(&atom) = vm.roots.atoms.by_name.get(key) {
            let _ = crate::object::delete_prop_by_atom(vm, Value::from_object(props_ptr), atom);
        }
    }
    Ok(true)
}

#[inline]
pub fn array_get(vm: &Vm, arr_ptr: HeapPtr32, idx: usize) -> Value {
    let raw = vm.heap.ptr_to_raw(arr_ptr);
    let arr = unsafe { &*(raw as *const ArrayCell) };
    if arr.header.kind() != Some(CellKind::Array) {
        return Value::UNDEFINED;
    }
    let len = arr.header.extra as usize;
    if idx >= len {
        return Value::UNDEFINED;
    }
    if !arr.storage.is_null() {
        let st_raw = vm.heap.ptr_to_raw(arr.storage);
        match arr.header.aux() {
            0 => {
                let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
                if idx < da.len as usize {
                    let d = unsafe {
                        *(st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64)
                            .add(idx)
                    };
                    return Value::from_f64(d);
                }
            }
            _ => {
                let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
                if idx < sva.len as usize {
                    let sv = unsafe {
                        *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>())
                            as *const SmallValue)
                            .add(idx)
                    };
                    if sv != SmallValue::EMPTY {
                        return vm.unpack_small_value(sv);
                    }
                }
            }
        }
    }
    if !arr.props.is_null()
        && let Some(desc) = sparse_lookup(vm, arr.props, idx)
        && (desc.attrs & crate::shape::PROP_ACCESSOR) == 0
    {
        return read_own_slot(vm, arr.props, desc.slot);
    }
    Value::UNDEFINED
}

fn array_transition_double_to_values(
    vm: &mut Vm,
    arr_ptr: HeapPtr32,
    new_kind: ElementsKind,
    min_cap: usize,
) -> Result<(), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(arr_ptr));
    let (old_len, old_cap) = unsafe {
        let arr = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
        if arr.storage.is_null() {
            (0, 0)
        } else {
            let da = &*(vm.heap.ptr_to_raw(arr.storage) as *const DoubleArrayCell);
            (da.len as usize, da.header.extra as usize)
        }
    };
    let cap = old_cap.max(min_cap).max(4) as u32;
    let new_st = vm.alloc_gc(sv_array_size(cap))?;
    vm.push_root(Value::from_cell(new_st));
    unsafe {
        let dst_raw = vm.heap.ptr_to_raw(new_st);
        let dst = dst_raw as *mut SmallValueArrayCell;
        (*dst).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, cap);
        (*dst).len = old_len as u32;
        (*dst).pad = 0;
        let dst_elems = core::slice::from_raw_parts_mut(
            dst_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            cap as usize,
        );
        dst_elems.fill(SmallValue::EMPTY);
    }
    for i in 0..old_len {
        let d = unsafe {
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            let arr = &*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell);
            let src_raw = vm.heap.ptr_to_raw(arr.storage);
            *(src_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64).add(i)
        };
        let sv = vm.pack_small_value(Value::from_f64(d))?;
        let st_live = vm.root_at(saved + 1).as_ptr().unwrap();
        unsafe {
            let dst_raw = vm.heap.ptr_to_raw(st_live);
            *(dst_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue).add(i) =
                sv;
        }
        vm.heap.write_barrier_sv(st_live, sv);
    }
    let arr_live = vm.root_at(saved).as_ptr().unwrap();
    let st_live = vm.root_at(saved + 1).as_ptr().unwrap();
    unsafe {
        let arr = &mut *(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell);
        arr.header = CellHeader::new(CellKind::Array, arr.header.flags(), new_kind as u16, arr.header.extra);
        arr.storage = st_live;
    }
    vm.heap.write_barrier_ptr(arr_live, st_live);
    vm.pop_roots(saved);
    Ok(())
}

pub fn array_set(
    vm: &mut Vm,
    arr_ptr: HeapPtr32,
    idx: usize,
    val: Value,
) -> Result<(), OutOfMemory> {
    let saved = vm.roots.handles.len();
    vm.push_root(Value::from_object(arr_ptr));
    vm.push_root(val);

    let (kind, cur_len) = unsafe {
        let arr = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
        if arr.header.kind() != Some(CellKind::Array) {
            vm.pop_roots(saved);
            return Ok(());
        }
        (arr.header.aux(), arr.header.extra as usize)
    };

    if kind == (ElementsKind::PackedDouble as u16) {
        let st_chk = unsafe { (*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell)).storage };
        let (da_len, cap_now) = if st_chk.is_null() {
            (0usize, 0usize)
        } else {
            unsafe {
                let da = &*(vm.heap.ptr_to_raw(st_chk) as *const DoubleArrayCell);
                (da.len as usize, da.header.extra as usize)
            }
        };
        if val.is_number() && idx <= cur_len && da_len == cur_len && idx < MAX_DENSE_ARRAY_CAP {
            if st_chk.is_null() || idx >= cap_now {
                let new_cap = (idx + 1).next_power_of_two().max(4) as u32;
                let new_st = vm.alloc_gc(double_array_size(new_cap))?;
                let arr_live = vm.root_at(saved).as_ptr().unwrap();
                unsafe {
                    let old_st = (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage;
                    let dst_raw = vm.heap.ptr_to_raw(new_st);
                    let dst = dst_raw as *mut DoubleArrayCell;
                    (*dst).header = CellHeader::new(CellKind::DoubleArray, 0, 0, new_cap);
                    (*dst).pad = 0;
                    if old_st.is_null() {
                        (*dst).len = 0;
                    } else {
                        let src_raw = vm.heap.ptr_to_raw(old_st);
                        let old_len = (*(src_raw as *const DoubleArrayCell)).len as usize;
                        (*dst).len = old_len as u32;
                        core::ptr::copy_nonoverlapping(
                            src_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64,
                            dst_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *mut f64,
                            old_len,
                        );
                    }
                    (*(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell)).storage = new_st;
                }
                vm.heap.write_barrier_ptr(arr_live, new_st);
            }
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            unsafe {
                let arr = &mut *(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell);
                let st_raw = vm.heap.ptr_to_raw(arr.storage);
                let da = &mut *(st_raw as *mut DoubleArrayCell);
                *(st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *mut f64).add(idx) =
                    val.as_f64_unchecked();
                if idx >= da.len as usize {
                    da.len = (idx + 1) as u32;
                }
                if idx >= arr.header.extra as usize {
                    arr.header.extra = (idx + 1) as u32;
                }
            }
            vm.pop_roots(saved);
            return Ok(());
        } else {
            let new_kind = if idx > cur_len || da_len < cur_len {
                ElementsKind::HoleyValues
            } else {
                ElementsKind::PackedValues
            };
            let is_sparse = idx >= cap_now && is_sparse_index(idx, cap_now);
            let target_cap = if is_sparse { cap_now } else { idx + 1 };
            array_transition_double_to_values(vm, arr_ptr, new_kind, target_cap)?;
        }
    }

    // SmallValueArray path
    let arr_live = vm.root_at(saved).as_ptr().unwrap();
    let st_ptr = unsafe { (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage };
    let cap = if st_ptr.is_null() {
        0usize
    } else {
        unsafe {
            (*(vm.heap.ptr_to_raw(st_ptr) as *const SmallValueArrayCell))
                .header
                .extra as usize
        }
    };
    if st_ptr.is_null() || idx >= cap {
        if is_sparse_index(idx, cap) {
            let mut buf = [0u8; 10];
            let atom = if idx < u32::MAX as usize {
                vm.roots.atoms.intern(format_u32_buf(idx as u32, &mut buf))
            } else {
                vm.roots.atoms.intern(&idx.to_string())
            };
            let val_live = vm.root_at(saved + 1);
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            put_own_prop_unchecked(vm, arr_live, atom, val_live)?;
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            if idx < u32::MAX as usize {
                unsafe {
                    let arr = &mut *(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell);
                    let new_len = arr.header.extra.max((idx + 1) as u32);
                    arr.header = CellHeader::new(
                        CellKind::Array,
                        arr.header.flags() | ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS,
                        ElementsKind::HoleyValues as u16,
                        new_len,
                    );
                }
            }
            vm.pop_roots(saved);
            return Ok(());
        }
        let new_cap = (idx + 1).next_power_of_two().max(4) as u32;
        let new_st = vm.alloc_gc(sv_array_size(new_cap))?;
        let arr_live = vm.root_at(saved).as_ptr().unwrap();
        unsafe {
            let old_st = (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage;
            let dst_raw = vm.heap.ptr_to_raw(new_st);
            let dst = dst_raw as *mut SmallValueArrayCell;
            (*dst).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, new_cap);
            (*dst).pad = 0;
            let dst_elems = core::slice::from_raw_parts_mut(
                dst_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                new_cap as usize,
            );
            dst_elems.fill(SmallValue::EMPTY);
            if old_st.is_null() {
                (*dst).len = 0;
            } else {
                let src_raw = vm.heap.ptr_to_raw(old_st);
                let old_len = (*(src_raw as *const SmallValueArrayCell)).len as usize;
                (*dst).len = old_len as u32;
                core::ptr::copy_nonoverlapping(
                    src_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                    dst_elems.as_mut_ptr(),
                    old_len,
                );
            }
            (*(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell)).storage = new_st;
        }
        vm.heap.write_barrier_ptr(arr_live, new_st);
        if !vm.heap.is_nursery(new_st) {
            vm.heap.remember_container(new_st);
        }
    }

    let val_live = vm.root_at(saved + 1);
    let sv = vm.pack_small_value(val_live)?;
    let arr_live = vm.root_at(saved).as_ptr().unwrap();
    let st_ptr = unsafe { (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage };
    if st_ptr.is_null() {
        vm.pop_roots(saved);
        return Err(OutOfMemory);
    }
    unsafe {
        let arr = &mut *(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell);
        let st_raw = vm.heap.ptr_to_raw(st_ptr);
        let sva = &mut *(st_raw as *mut SmallValueArrayCell);
        let elems = st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
        let old_len = sva.len as usize;
        if idx > old_len {
            for fill in old_len..idx {
                *elems.add(fill) = SmallValue::EMPTY;
            }
        }
        *elems.add(idx) = sv;
        if idx >= old_len {
            sva.len = (idx + 1) as u32;
        }
        if idx >= arr.header.extra as usize {
            if idx > arr.header.extra as usize {
                arr.header = CellHeader::new(
                    CellKind::Array,
                    arr.header.flags(),
                    ElementsKind::HoleyValues as u16,
                    (idx + 1) as u32,
                );
            } else {
                arr.header.extra = (idx + 1) as u32;
            }
        }
    }
    vm.heap.write_barrier_sv(st_ptr, sv);
    vm.pop_roots(saved);
    Ok(())
}

pub fn array_push(vm: &mut Vm, arr_ptr: HeapPtr32, val: Value) -> Result<usize, OutOfMemory> {
    let idx = array_len(vm, arr_ptr);
    array_set(vm, arr_ptr, idx, val)?;
    Ok(idx + 1)
}

pub fn array_pop(vm: &mut Vm, arr_ptr: HeapPtr32) -> Value {
    let len = array_len(vm, arr_ptr);
    if len == 0 {
        return Value::UNDEFINED;
    }
    let val = array_get(vm, arr_ptr, len - 1);
    let _ = array_set_length(vm, arr_ptr, (len - 1) as u32);
    val
}

pub fn array_set_length(vm: &mut Vm, arr_ptr: HeapPtr32, new_len: u32) -> Result<(), OutOfMemory> {
    let (kind, old_len) = unsafe {
        let arr = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
        (arr.header.aux(), arr.header.extra)
    };
    if new_len > old_len {
        if kind == (ElementsKind::PackedDouble as u16) {
            let saved = vm.push_root(Value::from_object(arr_ptr));
            let res = array_transition_double_to_values(
                vm,
                arr_ptr,
                ElementsKind::HoleyValues,
                old_len as usize,
            );
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            vm.pop_roots(saved);
            res?;
            unsafe {
                (*(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell))
                    .header
                    .extra = new_len;
            }
            return Ok(());
        }
        unsafe {
            let arr = &mut *(vm.heap.ptr_to_raw(arr_ptr) as *mut ArrayCell);
            arr.header = CellHeader::new(
                CellKind::Array,
                arr.header.flags(),
                ElementsKind::HoleyValues as u16,
                new_len,
            );
        }
        return Ok(());
    }
    let props_ptr = unsafe {
        let arr = &mut *(vm.heap.ptr_to_raw(arr_ptr) as *mut ArrayCell);
        arr.header.extra = new_len;
        if !arr.storage.is_null() {
            let st_raw = vm.heap.ptr_to_raw(arr.storage);
            if arr.header.aux() == (ElementsKind::PackedDouble as u16) {
                let da = &mut *(st_raw as *mut DoubleArrayCell);
                if da.len > new_len {
                    da.len = new_len;
                }
            } else {
                let sva = &mut *(st_raw as *mut SmallValueArrayCell);
                let cap = sva.header.extra;
                if sva.len > new_len {
                    let elems = core::slice::from_raw_parts_mut(
                        st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                        cap as usize,
                    );
                    for s in &mut elems[new_len as usize..sva.len as usize] {
                        *s = SmallValue::EMPTY;
                    }
                    sva.len = new_len;
                }
            }
        }
        arr.props
    };
    if !props_ptr.is_null() && new_len < old_len {
        let ps = unsafe {
            (*(vm.heap.ptr_to_raw(props_ptr) as *const ObjectCell))
                .header
                .extra
        };
        let keys = vm.shapes.own_keys_in_order(ps);
        let to_del: Vec<u32> = keys
            .into_iter()
            .filter_map(|(atom, _)| {
                let i = crate::descriptor::parse_array_index_str(vm.roots.atoms.get_str(atom))?;
                (i >= new_len).then_some(atom)
            })
            .collect();
        if !to_del.is_empty() {
            let saved = vm.push_root(Value::from_object(props_ptr));
            for atom in to_del {
                let pv = vm.root_at(saved);
                let _ = crate::object::delete_prop_by_atom(vm, pv, atom);
            }
            vm.pop_roots(saved);
        }
    }
    Ok(())
}

fn rel_idx_fallible(vm: &mut Vm, arg: Value, default: i64, len: i64) -> Result<i64, Value> {
    if arg.is_undefined() {
        return Ok(default);
    }
    let n = crate::coerce::to_number(vm, arg)?;
    Ok(clamp_rel(n, len))
}

/// `Array.prototype.copyWithin(target, start = 0, end = this.length)`.
pub fn builtin_array_copy_within(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let h_a2 = scope.root(args.get(2).copied().unwrap_or(Value::UNDEFINED));
    let this_obj = require_coercible(scope.vm(), this_val, "copyWithin")?;
    let h_this = scope.root(this_obj);
    let tv = scope.get(h_this);
    let len = to_length(scope.vm(), tv)? as i64;
    let a0 = scope.get(h_a0);
    let mut to = rel_idx_fallible(scope.vm(), a0, 0, len)?;
    let a1 = scope.get(h_a1);
    let mut from = rel_idx_fallible(scope.vm(), a1, 0, len)?;
    let a2 = scope.get(h_a2);
    let end = rel_idx_fallible(scope.vm(), a2, len, len)?;
    let mut count = (end - from).min(len - to).max(0);
    let direction: i64 = if from < to && to < from + count {
        from += count - 1;
        to += count - 1;
        -1
    } else {
        1
    };
    while count > 0 {
        let tv = scope.get(h_this);
        if elem_has(scope.vm(), tv, from as u64)? {
            let tv = scope.get(h_this);
            let v = elem_get(scope.vm(), tv, from as u64)?;
            let tv = scope.get(h_this);
            elem_set(scope.vm(), tv, to as u64, v)?;
        } else {
            let tv = scope.get(h_this);
            elem_delete(scope.vm(), tv, to as u64)?;
        }
        from += direction;
        to += direction;
        count -= 1;
    }
    Ok(scope.get(h_this))
}

/// `Array.prototype.fill(value, start = 0, end = this.length)` with full negative-index clamping.
pub fn builtin_array_fill(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    if let Some(res) = crate::fast_paths::try_fast_array_fill(vm, this_val, args)? {
        return Ok(res);
    }
    let mut scope = vm.root_scope();
    let h_val = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_start = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let h_end = scope.root(args.get(2).copied().unwrap_or(Value::UNDEFINED));
    let this_obj = require_coercible(scope.vm(), this_val, "fill")?;
    let h_this = scope.root(this_obj);
    let tv = scope.get(h_this);
    let len = to_length(scope.vm(), tv)? as i64;
    let start_arg = scope.get(h_start);
    let start = rel_idx_fallible(scope.vm(), start_arg, 0, len)?;
    let end_arg = scope.get(h_end);
    let end = rel_idx_fallible(scope.vm(), end_arg, len, len)?;
    if start < end {
        for i in (start as u64)..(end as u64) {
            let tv = scope.get(h_this);
            let v = scope.get(h_val);
            elem_set(scope.vm(), tv, i, v)?;
        }
    }
    Ok(scope.get(h_this))
}

#[inline]
fn clamp_rel(n: f64, len: i64) -> i64 {
    if n.is_nan() {
        0
    } else if n.is_infinite() {
        if n.is_sign_negative() { 0 } else { len }
    } else {
        let k = n.trunc() as i64;
        if k < 0 { (len + k).max(0) } else { k.min(len) }
    }
}

/// `Array.prototype.toSpliced(start, deleteCount, ...items)` — ES2023 non-mutating splice.
pub fn builtin_array_to_spliced(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let this_obj = require_coercible(vm, this_val, "toSpliced")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_obj);
    let h_args = scope.root_slice(args);
    let tv = scope.get(h_this);
    let len = to_length(scope.vm(), tv)? as i64;
    let actual_start = if args.is_empty() {
        0usize
    } else {
        let a0 = scope.slice_get(h_args, 0);
        let n = crate::coerce::to_number(scope.vm(), a0)?;
        clamp_rel(n, len) as usize
    };
    let insert_count = args.len().saturating_sub(2);
    let skip_count = if args.is_empty() {
        0usize
    } else if args.len() == 1 {
        (len as usize).saturating_sub(actual_start)
    } else {
        let a1 = scope.slice_get(h_args, 1);
        let n = crate::coerce::to_number(scope.vm(), a1)?;
        let rem = (len as usize).saturating_sub(actual_start) as i64;
        if n.is_nan() || n <= 0.0 {
            0
        } else if n.is_infinite() {
            rem as usize
        } else {
            (n.trunc() as i64).clamp(0, rem) as usize
        }
    };
    let new_len = (len as u64) - (skip_count as u64) + (insert_count as u64);
    if new_len > crate::array_generic::MAX_SAFE_INT {
        return Err(scope.vm().make_type_error("Invalid array length"));
    }
    if new_len > u32::MAX as u64 {
        return Err(scope.vm().make_range_error("Invalid array length"));
    }
    let out = alloc_array(
        scope.vm(),
        (new_len as usize).clamp(4, 1024),
        ElementsKind::PackedValues,
    )
    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out));
    for i in 0..actual_start {
        let tv = scope.get(h_this);
        let v = elem_get(scope.vm(), tv, i as u64)?;
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, v).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    for j in 0..insert_count {
        let v = scope.slice_get(h_args, 2 + j);
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, v).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    for i in (actual_start + skip_count)..(len as usize) {
        let tv = scope.get(h_this);
        let v = elem_get(scope.vm(), tv, i as u64)?;
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, v).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    Ok(scope.get(h_out))
}

/// `Array.prototype.with(index, value)` — ES2023 non-mutating element replacement.
pub fn builtin_array_with(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let this_obj = require_coercible(vm, this_val, "with")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_obj);
    let h_idx = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_val = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let tv = scope.get(h_this);
    let len = to_length(scope.vm(), tv)? as i64;
    let idx_v = scope.get(h_idx);
    let rel_n = crate::coerce::to_number(scope.vm(), idx_v)?;
    if rel_n.is_infinite() {
        return Err(scope.vm().make_range_error("Invalid index"));
    }
    let rel = if rel_n.is_nan() {
        0i64
    } else {
        rel_n.trunc() as i64
    };
    let actual = if rel >= 0 { rel } else { len + rel };
    if actual < 0 || actual >= len {
        return Err(scope.vm().make_range_error("Invalid index"));
    }
    if len > u32::MAX as i64 {
        return Err(scope.vm().make_range_error("Invalid array length"));
    }
    let actual = actual as u64;
    let out = alloc_array(
        scope.vm(),
        (len as usize).clamp(4, 1024),
        ElementsKind::PackedValues,
    )
    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out));
    for i in 0..(len as u64) {
        let v = if i == actual {
            scope.get(h_val)
        } else {
            let tv = scope.get(h_this);
            elem_get(scope.vm(), tv, i)?
        };
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, v).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    Ok(scope.get(h_out))
}

/// Return ascending dense-storage indices present in `arr_ptr` (excluding sparse/aux `arr.props`).
pub fn array_dense_indices(vm: &Vm, arr_ptr: HeapPtr32) -> Vec<usize> {
    let raw = vm.heap.ptr_to_raw(arr_ptr);
    let arr = unsafe { &*(raw as *const ArrayCell) };
    let len = arr.header.extra as usize;
    if len == 0 || arr.storage.is_null() {
        return Vec::new();
    }
    let st_raw = vm.heap.ptr_to_raw(arr.storage);
    if arr.header.aux() == (ElementsKind::PackedDouble as u16) {
        let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
        let n = (da.len as usize).min(len);
        (0..n).collect()
    } else {
        let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
        let n = (sva.len as usize).min(len);
        let elems = unsafe {
            core::slice::from_raw_parts(
                st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                n,
            )
        };
        let mut out = Vec::with_capacity(n);
        for (i, &sv) in elems.iter().enumerate() {
            if sv != SmallValue::EMPTY {
                out.push(i);
            }
        }
        out
    }
}

/// Fast path for `ArraySpeciesCreate(orig, length)` when `orig` is a plain Array and
/// `Array.prototype.constructor === Array` with unmodified `Array[Symbol.species]`.
pub(crate) fn try_array_species_default(
    vm: &mut Vm,
    orig: Value,
    length: u64,
) -> Option<Result<Value, Value>> {
    if !orig.is_object() {
        return None;
    }
    let ptr = orig.as_ptr().unwrap();
    let (hdr, proto, props) = unsafe {
        let a = &*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell);
        (a.header, a.proto, a.props)
    };
    if hdr.kind() != Some(CellKind::Array)
        || !props.is_null()
        || proto != vm.roots.intrinsics.array_proto
    {
        return None;
    }
    let array_ctor = Value::from_object(vm.roots.intrinsics.array_ctor);
    match crate::object_fast::fast_own_prop_desc(
        vm,
        Value::from_object(vm.roots.intrinsics.array_proto),
        vm.wk.constructor,
    ) {
        crate::object_fast::FastOwnProp::Data { val, .. } if val == array_ctor => {}
        _ => return None,
    }
    let a_spec = vm
        .roots
        .atoms
        .intern_symbol(crate::collections::SYM_SPECIES);
    let ctor_props = unsafe {
        (*(vm.heap.ptr_to_raw(vm.roots.intrinsics.array_ctor) as *const ibex_heap::NativeFnCell))
            .props
    };
    if ctor_props.is_null() {
        return None;
    }
    match crate::object_fast::fast_own_prop_desc(vm, Value::from_object(ctor_props), a_spec) {
        crate::object_fast::FastOwnProp::Accessor { get, .. }
            if get.is_object()
                && unsafe {
                    let h = *(vm.heap.ptr_to_raw(get.as_ptr().unwrap()) as *const CellHeader);
                    h.kind() == Some(CellKind::NativeFn)
                        && h.extra == (crate::builtin_ids::BuiltinId::ReturnThisSpecies as u32)
                } => {}
        _ => return None,
    }
    if length > u32::MAX as u64 {
        return Some(Err(vm.make_range_error("Invalid array length")));
    }
    let arr = match alloc_array(vm, (length as usize).min(64), ElementsKind::HoleyValues) {
        Ok(a) => a,
        Err(_) => return Some(Err(vm.make_range_error("Out of memory"))),
    };
    if array_set_length(vm, arr, length as u32).is_err() {
        return Some(Err(vm.make_range_error("Out of memory")));
    }
    Some(Ok(Value::from_object(arr)))
}

pub(crate) enum FastArrayElem {
    Present(Value),
    Hole,
    Slow,
}

/// Fast single-pass element read for dense `CELL_ARRAY` in higher-order Array methods.
#[inline]
pub(crate) fn try_fast_array_elem(vm: &Vm, arr_v: Value, idx: u64) -> FastArrayElem {
    if !arr_v.is_object() {
        return FastArrayElem::Slow;
    }
    let ptr = arr_v.as_ptr().unwrap();
    let arr = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell) };
    if arr.header.kind() != Some(CellKind::Array)
        || !arr.props.is_null()
        || (arr.header.meta & ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS) != 0
    {
        return FastArrayElem::Slow;
    }
    let len = arr.header.extra as u64;
    if idx >= len || arr.storage.is_null() {
        if arr.proto == vm.roots.intrinsics.array_proto
            && vm.state.fast_array_valid_epoch == vm.shapes.proto_epoch
        {
            return FastArrayElem::Hole;
        }
        return FastArrayElem::Slow;
    }
    let i = idx as usize;
    let st_raw = vm.heap.ptr_to_raw(arr.storage);
    let ek = arr.header.aux();
    if ek == ElementsKind::PackedDouble as u16 {
        let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
        if i < da.len as usize {
            let d = unsafe {
                *(st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64).add(i)
            };
            return FastArrayElem::Present(Value::from_f64(d));
        }
    } else if ek == ElementsKind::PackedValues as u16 || ek == ElementsKind::HoleyValues as u16 {
        let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
        if i < sva.len as usize {
            let sv = unsafe {
                *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                    .add(i)
            };
            if sv != SmallValue::EMPTY {
                return FastArrayElem::Present(vm.unpack_small_value(sv));
            }
        }
    } else {
        return FastArrayElem::Slow;
    }
    if arr.proto == vm.roots.intrinsics.array_proto
        && vm.state.fast_array_valid_epoch == vm.shapes.proto_epoch
    {
        FastArrayElem::Hole
    } else {
        FastArrayElem::Slow
    }
}

/// Fast `CreateDataPropertyOrThrow(out, idx, val)` for plain extensible `CELL_ARRAY` outputs.
#[inline]
pub(crate) fn try_fast_array_write(
    vm: &mut Vm,
    out_v: Value,
    idx: u64,
    val: Value,
) -> Result<bool, Value> {
    if !out_v.is_object() || idx >= u32::MAX as u64 {
        return Ok(false);
    }
    let ptr = out_v.as_ptr().unwrap();
    let (hdr, proto, props) = unsafe {
        let a = &*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell);
        (a.header, a.proto, a.props)
    };
    const GUARD: u32 = ibex_heap::FLAG_FROZEN | ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS;
    if hdr.kind() != Some(CellKind::Array)
        || !props.is_null()
        || proto != vm.roots.intrinsics.array_proto
        || (hdr.meta & GUARD) != 0
    {
        return Ok(false);
    }
    array_set(vm, ptr, idx as usize, val).map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(true)
}

/// Pre-verify a non-constructor `Closure` callback once before an Array iteration loop.
#[inline]
pub(crate) fn resolve_fast_closure(vm: &mut Vm, cb: Value) -> Option<(u32, u32, *const u8)> {
    if !cb.is_object() {
        return None;
    }
    let ptr = cb.as_ptr().unwrap();
    let (hdr, mod_id) = unsafe {
        let cl = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ClosureCell);
        (cl.header, cl.module_id)
    };
    if hdr.kind() != Some(CellKind::Closure) {
        return None;
    }
    let fn_id = hdr.extra;
    let fn_flags = vm
        .modules
        .get(mod_id as usize)
        .and_then(|m| m.func_metas.get(fn_id as usize))
        .map_or(0, |fm| fm.flags);
    if (fn_flags & ibex_bc::FUNC_FLAG_CLASS_CTOR) != 0 {
        return None;
    }
    let code_ptr = vm.ensure_verified_in(mod_id, fn_id).ok()?;
    Some((mod_id, fn_id, code_ptr))
}

/// Invoke a pre-verified closure (with already-rooted `cb`, `this_arg`, and `args`) or fall back.
#[inline]
pub(crate) fn call_iter_cb(
    vm: &mut Vm,
    fast: Option<(u32, u32, *const u8)>,
    cb: Value,
    this_arg: Value,
    args: &[Value],
) -> Result<Value, Value> {
    if let Some((mod_id, fn_id, code_ptr)) = fast {
        return match vm.enter_closure_inner(mod_id, fn_id, code_ptr, cb, this_arg, args, false) {
            Ok(crate::vm::RunOutcome::Completed(v)) => Ok(v),
            Ok(crate::vm::RunOutcome::OutOfFuel) => {
                vm.state.status = crate::abi::DISPATCH_BUDGET;
                Err(Value::UNDEFINED)
            }
            Err(crate::vm::VmError::Thrown(_)) => Err(vm.roots.pending_exception),
            Err(crate::vm::VmError::BudgetExceeded) => {
                vm.state.status = crate::abi::DISPATCH_BUDGET;
                Err(Value::UNDEFINED)
            }
            Err(crate::vm::VmError::OutOfMemory) => {
                vm.state.status = crate::abi::DISPATCH_OOM;
                Err(Value::UNDEFINED)
            }
            Err(e) => Err(vm.make_type_error(&e.to_string())),
        };
    }
    vm.call_value(cb, this_arg, args)
}
