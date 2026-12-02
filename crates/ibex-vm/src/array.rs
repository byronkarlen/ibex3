//! `ElementsKind` arrays (`PackedDouble`, `PackedValues`, `HoleyValues`), hole-safe length
//! transitions, element deletion, and `Array.prototype.copyWithin`.
//!
//! Invariant: whenever an array has `ElementsKind::PackedDouble`, `da.len == arr.header.extra`
//! and every index `0..len` is present. Growing length or deleting elements transitions to
//! `ElementsKind::HoleyValues` where holes are represented by `SmallValue::EMPTY` (distinct
//! from explicitly stored `SmallValue::UNDEFINED`).

use crate::object::value_to_number;
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, DoubleArrayCell, ElementsKind, OutOfMemory,
    SmallValueArrayCell, double_array_size, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

pub fn alloc_array(
    vm: &mut Vm,
    initial_cap: usize,
    kind: ElementsKind,
) -> Result<HeapPtr32, OutOfMemory> {
    let cap = initial_cap.max(4) as u32;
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
    hdr.extra as usize
}

#[inline]
pub fn array_has(vm: &Vm, arr_ptr: HeapPtr32, idx: usize) -> bool {
    let raw = vm.heap.ptr_to_raw(arr_ptr);
    let arr = unsafe { &*(raw as *const ArrayCell) };
    let len = arr.header.extra as usize;
    if idx >= len || arr.storage.is_null() {
        return false;
    }
    let st_raw = vm.heap.ptr_to_raw(arr.storage);
    if arr.header.aux() == (ElementsKind::PackedDouble as u16) {
        let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
        idx < da.len as usize
    } else {
        let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
        if idx >= sva.len as usize {
            return false;
        }
        let sv = unsafe {
            *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue).add(idx)
        };
        sv != SmallValue::EMPTY
    }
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
        array_transition_double_to_values(vm, arr_ptr, ElementsKind::HoleyValues, len)?;
    }
    let arr_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    unsafe {
        let arr = &mut *(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell);
        arr.header = CellHeader::new(
            CellKind::Array,
            0,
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
    }
    Ok(true)
}

#[inline]
pub fn array_get(vm: &Vm, arr_ptr: HeapPtr32, idx: usize) -> Value {
    let raw = vm.heap.ptr_to_raw(arr_ptr);
    let arr = unsafe { &*(raw as *const ArrayCell) };
    let len = arr.header.extra as usize;
    if idx >= len || arr.storage.is_null() {
        return Value::UNDEFINED;
    }
    let st_raw = vm.heap.ptr_to_raw(arr.storage);
    match arr.header.aux() {
        0 => {
            let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
            if idx >= da.len as usize {
                return Value::UNDEFINED;
            }
            let d = unsafe {
                *(st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64).add(idx)
            };
            Value::from_f64(d)
        }
        _ => {
            let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
            if idx >= sva.len as usize {
                return Value::UNDEFINED;
            }
            let sv = unsafe {
                *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                    .add(idx)
            };
            if sv == SmallValue::EMPTY {
                Value::UNDEFINED
            } else {
                vm.unpack_small_value(sv)
            }
        }
    }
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
        let da = &*(vm.heap.ptr_to_raw(arr.storage) as *const DoubleArrayCell);
        (da.len as usize, da.header.extra as usize)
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
        arr.header = CellHeader::new(CellKind::Array, 0, new_kind as u16, arr.header.extra);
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
        (arr.header.aux(), arr.header.extra as usize)
    };

    if kind == (ElementsKind::PackedDouble as u16) {
        let da_len = unsafe {
            let st = (*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell)).storage;
            (*(vm.heap.ptr_to_raw(st) as *const DoubleArrayCell)).len as usize
        };
        if val.is_number() && idx <= cur_len && da_len == cur_len {
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            let st_ptr = unsafe { (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage };
            let cap = unsafe {
                (*(vm.heap.ptr_to_raw(st_ptr) as *const DoubleArrayCell))
                    .header
                    .extra as usize
            };
            if idx >= cap {
                let new_cap = (idx + 1).next_power_of_two().max(4) as u32;
                let new_st = vm.alloc_gc(double_array_size(new_cap))?;
                let arr_live = vm.root_at(saved).as_ptr().unwrap();
                unsafe {
                    let old_st = (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage;
                    let src_raw = vm.heap.ptr_to_raw(old_st);
                    let old_len = (*(src_raw as *const DoubleArrayCell)).len as usize;
                    let dst_raw = vm.heap.ptr_to_raw(new_st);
                    let dst = dst_raw as *mut DoubleArrayCell;
                    (*dst).header = CellHeader::new(CellKind::DoubleArray, 0, 0, new_cap);
                    (*dst).len = old_len as u32;
                    (*dst).pad = 0;
                    core::ptr::copy_nonoverlapping(
                        src_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64,
                        dst_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *mut f64,
                        old_len,
                    );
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
            array_transition_double_to_values(vm, arr_ptr, new_kind, idx + 1)?;
        }
    }

    // SmallValueArray path
    let arr_live = vm.root_at(saved).as_ptr().unwrap();
    let st_ptr = unsafe { (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage };
    let cap = unsafe {
        (*(vm.heap.ptr_to_raw(st_ptr) as *const SmallValueArrayCell))
            .header
            .extra as usize
    };
    if idx >= cap {
        let new_cap = (idx + 1).next_power_of_two().max(4) as u32;
        let new_st = vm.alloc_gc(sv_array_size(new_cap))?;
        let arr_live = vm.root_at(saved).as_ptr().unwrap();
        unsafe {
            let old_st = (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage;
            let src_raw = vm.heap.ptr_to_raw(old_st);
            let old_len = (*(src_raw as *const SmallValueArrayCell)).len as usize;
            let dst_raw = vm.heap.ptr_to_raw(new_st);
            let dst = dst_raw as *mut SmallValueArrayCell;
            (*dst).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, new_cap);
            (*dst).len = old_len as u32;
            (*dst).pad = 0;
            let dst_elems = core::slice::from_raw_parts_mut(
                dst_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                new_cap as usize,
            );
            dst_elems.fill(SmallValue::EMPTY);
            core::ptr::copy_nonoverlapping(
                src_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                dst_elems.as_mut_ptr(),
                old_len,
            );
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
    unsafe {
        let arr = &mut *(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell);
        let st_raw = vm.heap.ptr_to_raw(st_ptr);
        let sva = &mut *(st_raw as *mut SmallValueArrayCell);
        *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue).add(idx) = sv;
        if idx >= sva.len as usize {
            sva.len = (idx + 1) as u32;
        }
        if idx >= arr.header.extra as usize {
            if idx > arr.header.extra as usize {
                arr.header = CellHeader::new(
                    CellKind::Array,
                    0,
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
    array_set_length(vm, arr_ptr, (len - 1) as u32);
    val
}

pub fn array_set_length(vm: &mut Vm, arr_ptr: HeapPtr32, new_len: u32) {
    let (kind, old_len) = unsafe {
        let arr = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
        (arr.header.aux(), arr.header.extra)
    };
    if new_len > old_len {
        if kind == (ElementsKind::PackedDouble as u16) {
            let saved = vm.push_root(Value::from_object(arr_ptr));
            let _ = array_transition_double_to_values(
                vm,
                arr_ptr,
                ElementsKind::HoleyValues,
                old_len as usize,
            );
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            vm.pop_roots(saved);
            unsafe {
                (*(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell)).header.extra = new_len;
            }
            return;
        }
        unsafe {
            let arr = &mut *(vm.heap.ptr_to_raw(arr_ptr) as *mut ArrayCell);
            arr.header = CellHeader::new(
                CellKind::Array,
                0,
                ElementsKind::HoleyValues as u16,
                new_len,
            );
        }
        return;
    }
    unsafe {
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
    }
}

fn rel_idx(vm: &Vm, arg: Option<Value>, default: i64, len: i64) -> i64 {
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

/// `Array.prototype.copyWithin(target, start = 0, end = this.length)`.
pub fn builtin_array_copy_within(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error("Array.prototype.copyWithin called on null or undefined"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Array) {
        return Ok(this_val);
    }
    let saved = vm.push_root(this_val);
    let len = array_len(vm, ptr) as i64;
    let mut to = rel_idx(vm, args.first().copied(), 0, len);
    let mut from = rel_idx(vm, args.get(1).copied(), 0, len);
    let end = rel_idx(vm, args.get(2).copied(), len, len);
    let mut count = (end - from).min(len - to).max(0);
    let direction: i64 = if from < to && to < from + count {
        from += count - 1;
        to += count - 1;
        -1
    } else {
        1
    };
    while count > 0 {
        let p = vm.root_at(saved).as_ptr().unwrap();
        if array_has(vm, p, from as usize) {
            let v = array_get(vm, p, from as usize);
            array_set(vm, p, to as usize, v).map_err(|_| vm.make_range_error("Out of memory"))?;
        } else {
            array_delete(vm, p, to as usize).map_err(|_| vm.make_range_error("Out of memory"))?;
        }
        from += direction;
        to += direction;
        count -= 1;
    }
    let out = vm.root_at(saved);
    vm.pop_roots(saved);
    Ok(out)
}
