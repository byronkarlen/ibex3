//! ES2024 `Map`, `Set`, `WeakMap`, `WeakSet`, `Symbol`, `Proxy`, `Reflect`, and Iterators.
//!
//! @ref LLP 0003#1-gc-cell-extensions-ibex-heap--ibex-vm — Collections, Symbol, Proxy & Reflect

use crate::bigint::bigint_eq;
use crate::builtins::BuiltinId;
use crate::object::{
    alloc_array, array_get, array_len, array_push, get_prop_result, typed_array_get,
};
use crate::string::{heap_string_to_rust, heap_strings_equal, value_to_bool};
use crate::vm::{BoundCallback, IterKind, Vm};
use ibex_heap::{
    CellHeader, CellKind, CollectionCell, ElementsKind, FLAG_WEAK_ENTRIES, OutOfMemory,
    SmallValueArrayCell, TypedArrayCell, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

pub use crate::symbol::*;

/// ES2024 `SameValueZero(a, b)` (used by `Map`, `Set`, `Array.prototype.includes`).
pub fn same_value_zero(vm: &Vm, a: Value, b: Value) -> bool {
    if a.raw() == b.raw() {
        return true;
    }
    if let (Some(na), Some(nb)) = (a.as_f64(), b.as_f64()) {
        return na == nb || (na.is_nan() && nb.is_nan());
    }
    if a.is_string() && b.is_string() {
        return unsafe {
            heap_strings_equal(
                &vm.heap,
                a.as_ptr().unwrap(),
                b.as_ptr().unwrap(),
            )
        };
    }
    if a.is_bigint() && b.is_bigint() {
        return bigint_eq(vm, a.as_ptr().unwrap(), b.as_ptr().unwrap());
    }
    false
}

/// ES2024 `SameValue(a, b)` (used by `Object.is` — distinguishes `+0` and `-0`).
pub fn same_value(vm: &Vm, a: Value, b: Value) -> bool {
    if let (Some(na), Some(nb)) = (a.as_f64(), b.as_f64()) {
        if na.is_nan() && nb.is_nan() {
            return true;
        }
        if na == 0.0 && nb == 0.0 {
            return na.to_bits() == nb.to_bits();
        }
        return na == nb;
    }
    same_value_zero(vm, a, b)
}

/// ES2024 `CanBeHeldWeakly(v)` — objects or non-registered Symbols!
pub fn can_be_held_weakly(vm: &Vm, v: Value) -> bool {
    if v.is_object() {
        return true;
    }
    if let Some(sym) = v.as_symbol() {
        return !vm.symbols.is_registered(sym);
    }
    false
}

// =============================================================================
// Map, Set, WeakMap, WeakSet
// =============================================================================

/// @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — RootScope in collection allocations
pub fn alloc_collection(
    vm: &mut Vm,
    kind: CellKind,
    proto: HeapPtr32,
) -> Result<HeapPtr32, OutOfMemory> {
    let mut scope = vm.root_scope();
    let h_proto = scope.root(Value::from_object(proto));
    let flags = if matches!(kind, CellKind::WeakMap | CellKind::WeakSet) {
        FLAG_WEAK_ENTRIES
    } else {
        0
    };
    let cap = 8u32;
    let entries = scope.vm().alloc_gc(sv_array_size(cap))?;
    unsafe {
        let raw = scope.vm_ref().heap.ptr_to_raw(entries);
        let ea = raw as *mut SmallValueArrayCell;
        (*ea).header = CellHeader::new(CellKind::SmallValueArray, flags, 0, cap);
        (*ea).len = 0;
        (*ea).pad = 0;
        let slots = core::slice::from_raw_parts_mut(
            raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            cap as usize,
        );
        slots.fill(SmallValue::EMPTY);
    }
    let h_entries = scope.root(Value::from_cell(entries));
    let ptr = scope
        .vm()
        .alloc_gc(core::mem::size_of::<CollectionCell>())?;
    let proto_live = scope.get_ptr(h_proto);
    let entries_live = scope.get_ptr(h_entries);
    unsafe {
        let c = scope.vm_ref().heap.ptr_to_raw(ptr) as *mut CollectionCell;
        (*c).header = CellHeader::new(kind, 0, 0, 0);
        (*c).proto = proto_live;
        (*c).entries = entries_live;
        (*c).props = HeapPtr32::NULL;
        (*c).clear_epoch = 0;
        (*c).hash_table = HeapPtr32::NULL;
        (*c).pad = 0;
        (*c).pad = 0;
    }
    Ok(ptr)
}

pub(super) fn ensure_entries_cap(
    vm: &mut Vm,
    col_ptr: HeapPtr32,
    need: u32,
) -> Result<HeapPtr32, OutOfMemory> {
    let mut scope = vm.root_scope();
    let h_col = scope.root(Value::from_object(col_ptr));
    let (entries, is_weak) = unsafe {
        let c = &*(scope.vm_ref().heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        let w = matches!(c.header.kind(), Some(CellKind::WeakMap | CellKind::WeakSet));
        (c.entries, w)
    };
    let (len, cap) = if entries.is_null() {
        (0u32, 0u32)
    } else {
        unsafe {
            let ea = &*(scope.vm_ref().heap.ptr_to_raw(entries) as *const SmallValueArrayCell);
            (ea.len, ea.header.extra)
        }
    };
    if need <= cap {
        return Ok(entries);
    }
    if is_weak && !entries.is_null() {
        // Compact before growing; grow only when live entries still fill half the table.
        let col_live = scope.get_ptr(h_col);
        let live = compact_weak_entries(scope.vm(), col_live, entries);
        if live + (need - len) <= cap && live <= cap / 2 {
            return Ok(entries);
        }
    }
    let len = if entries.is_null() {
        0
    } else {
        unsafe { (*(scope.vm_ref().heap.ptr_to_raw(entries) as *const SmallValueArrayCell)).len }
    };
    let new_cap = (cap * 2).max(8).max(need);
    let new_entries = scope.vm().alloc_gc(sv_array_size(new_cap))?;
    let col_live = scope.get_ptr(h_col);
    let vm = scope.vm();
    let old_entries = unsafe { (*(vm.heap.ptr_to_raw(col_live) as *const CollectionCell)).entries };
    let flags = if is_weak { FLAG_WEAK_ENTRIES } else { 0 };
    unsafe {
        let dst_raw = vm.heap.ptr_to_raw(new_entries);
        let dst = dst_raw as *mut SmallValueArrayCell;
        (*dst).header = CellHeader::new(CellKind::SmallValueArray, flags, 0, new_cap);
        (*dst).len = len;
        (*dst).pad = 0;
        let dst_slots = core::slice::from_raw_parts_mut(
            dst_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            new_cap as usize,
        );
        if !old_entries.is_null() && len > 0 {
            let src = vm.heap.ptr_to_raw(old_entries);
            core::ptr::copy_nonoverlapping(
                src.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                dst_slots.as_mut_ptr(),
                len as usize,
            );
        }
        dst_slots[len as usize..].fill(SmallValue::EMPTY);
        let c = vm.heap.ptr_to_raw(col_live) as *mut CollectionCell;
        (*c).entries = new_entries;
    }
    vm.heap.write_barrier_ptr(col_live, new_entries);
    Ok(new_entries)
}

pub(super) fn compact_weak_entries(vm: &mut Vm, col: HeapPtr32, entries: HeapPtr32) -> u32 {
    unsafe {
        let stride = match (*(vm.heap.ptr_to_raw(col) as *const CellHeader)).kind() {
            Some(CellKind::WeakMap) => 2,
            _ => 1,
        };
        let raw = vm.heap.ptr_to_raw(entries);
        let ea = raw as *mut SmallValueArrayCell;
        let len = (*ea).len as usize;
        let slots = core::slice::from_raw_parts_mut(
            raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            len,
        );
        let mut kept = 0;
        let mut i = 0;
        while i + stride <= len {
            if slots[i] != SmallValue::EMPTY {
                slots.copy_within(i..i + stride, kept);
                kept += stride;
            }
            i += stride;
        }
        slots[kept..].fill(SmallValue::EMPTY);
        (*ea).len = kept as u32;
        (*(vm.heap.ptr_to_raw(col) as *mut CollectionCell))
            .header
            .extra = (kept / stride) as u32;
        kept as u32
    }
}

pub(super) fn check_collection_kind(vm: &Vm, val: Value, expected: CellKind) -> Option<HeapPtr32> {
    if let Some(p) = val.as_ptr()
        && val.is_object()
    {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
        if hdr.kind() == Some(expected) {
            return Some(p);
        }
    }
    None
}

pub fn collection_size(vm: &Vm, col_ptr: HeapPtr32) -> u32 {
    unsafe {
        (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell))
            .header
            .extra
    }
}

pub fn map_get(vm: &Vm, col_ptr: HeapPtr32, key: Value) -> Option<Value> {
    if let Some(hit) = crate::collection_hash::try_hashed_map_get(vm, col_ptr, key) {
        return hit;
    }
    let entries = unsafe { (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell)).entries };
    if entries.is_null() {
        return None;
    }
    let raw = vm.heap.ptr_to_raw(entries);
    let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
    let slots = unsafe {
        core::slice::from_raw_parts(
            raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
            len,
        )
    };
    let mut i = 0;
    while i + 2 <= len {
        if slots[i] != SmallValue::EMPTY {
            let k = vm.unpack_small_value(slots[i]);
            if same_value_zero(vm, k, key) {
                return Some(vm.unpack_small_value(slots[i + 1]));
            }
        }
        i += 2;
    }
    None
}

pub fn map_set(
    vm: &mut Vm,
    col_ptr: HeapPtr32,
    key: Value,
    val: Value,
    is_weak: bool,
) -> Result<(), OutOfMemory> {
    // ES2024 §24.1.3.9 step 5: normalize -0 to +0 for Map keys.
    let key = if key.as_f64().is_some_and(|n| n == 0.0) {
        Value::from_f64(0.0)
    } else {
        key
    };
    let mut scope = vm.root_scope();
    let h_col = scope.root(Value::from_object(col_ptr));
    let h_key = scope.root(key);
    let h_val = scope.root(val);

    // Pack `val` BEFORE probing so GC / WeakMap compaction cannot shift `found_idx` afterward.
    let v_pre = scope.get(h_val);
    let pre_val_sv = scope.vm().pack_small_value(v_pre)?;
    let _pre_val_box = pre_val_sv
        .is_boxed_double()
        .then(|| scope.root(Value::from_cell(pre_val_sv.as_ptr().unwrap())));

    let col_live = scope.get_ptr(h_col);
    let key_live = scope.get(h_key);
    let entries =
        unsafe { (*(scope.vm_ref().heap.ptr_to_raw(col_live) as *const CollectionCell)).entries };
    if !entries.is_null() {
        let found_idx: Option<usize> =
            match crate::collection_hash::hash_probe(scope.vm_ref(), col_live, key_live) {
                Some(Ok(idx)) => Some(idx),
                Some(Err(_)) => None,
                None => {
                    let len = unsafe {
                        (*(scope.vm_ref().heap.ptr_to_raw(entries) as *const SmallValueArrayCell))
                            .len as usize
                    };
                    let mut hit: Option<usize> = None;
                    let mut i = 0;
                    while i + 2 <= len {
                        let sv_k = unsafe {
                            *((scope
                                .vm_ref()
                                .heap
                                .ptr_to_raw(entries)
                                .add(core::mem::size_of::<SmallValueArrayCell>())
                                as *const SmallValue)
                                .add(i))
                        };
                        if sv_k != SmallValue::EMPTY
                            && same_value_zero(
                                scope.vm_ref(),
                                scope.vm_ref().unpack_small_value(sv_k),
                                key_live,
                            )
                        {
                            hit = Some(i);
                            break;
                        }
                        i += 2;
                    }
                    hit
                }
            };
        if let Some(hit) = found_idx {
            let val_sv = if let Some(hb) = _pre_val_box {
                SmallValue::from_boxed_double(scope.get_ptr(hb))
            } else {
                pre_val_sv
            };
            let col_now = scope.get_ptr(h_col);
            let vm = scope.vm();
            let ent_now =
                unsafe { (*(vm.heap.ptr_to_raw(col_now) as *const CollectionCell)).entries };
            unsafe {
                let slots = vm
                    .heap
                    .ptr_to_raw(ent_now)
                    .add(core::mem::size_of::<SmallValueArrayCell>())
                    as *mut SmallValue;
                *slots.add(hit + 1) = val_sv;
            }
            vm.heap.write_barrier_sv(ent_now, val_sv);
            if is_weak {
                vm.heap.write_barrier_sv(col_now, val_sv);
            }
            return Ok(());
        }
    }

    let cur_len = if entries.is_null() {
        0u32
    } else {
        unsafe { (*(scope.vm_ref().heap.ptr_to_raw(entries) as *const SmallValueArrayCell)).len }
    };
    let _ = ensure_entries_cap(scope.vm(), col_live, cur_len + 2)?;
    let kv = scope.get(h_key);
    let key_sv = scope.vm().pack_small_value(kv)?;
    let key_box_root = key_sv
        .is_boxed_double()
        .then(|| scope.root(Value::from_cell(key_sv.as_ptr().unwrap())));
    let vv = scope.get(h_val);
    let val_sv = scope.vm().pack_small_value(vv)?;
    let key_sv = if let Some(kr) = key_box_root {
        SmallValue::from_boxed_double(scope.get_ptr(kr))
    } else {
        // Re-pack from rooted key in case val_sv boxing triggered a moving GC!
        SmallValue::try_pack_inline(scope.get(h_key)).unwrap()
    };
    let col_live = scope.get_ptr(h_col);
    let vm = scope.vm();
    let e_ptr = unsafe { (*(vm.heap.ptr_to_raw(col_live) as *const CollectionCell)).entries };
    let new_entry_idx = unsafe {
        let raw = vm.heap.ptr_to_raw(e_ptr);
        let ea = raw as *mut SmallValueArrayCell;
        let idx = (*ea).len as usize;
        let slots = raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
        *slots.add(idx) = key_sv;
        *slots.add(idx + 1) = val_sv;
        (*ea).len = (idx + 2) as u32;
        let c = vm.heap.ptr_to_raw(col_live) as *mut CollectionCell;
        (*c).header.extra += 1;
        idx
    };
    vm.heap.write_barrier_sv(e_ptr, key_sv);
    vm.heap.write_barrier_sv(e_ptr, val_sv);
    if is_weak {
        vm.heap.write_barrier_sv(col_live, key_sv);
        vm.heap.write_barrier_sv(col_live, val_sv);
    }
    let (kv_live, col_now) = (scope.get(h_key), scope.get_ptr(h_col));
    crate::collection_hash::hash_insert_after_append(scope.vm(), col_now, kv_live, new_entry_idx, 2)?;
    Ok(())
}

pub fn map_delete(vm: &mut Vm, col_ptr: HeapPtr32, key: Value) -> bool {
    if let Some(deleted) = crate::collection_hash::try_hashed_delete(vm, col_ptr, key, 2) {
        return deleted;
    }
    let entries = unsafe { (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell)).entries };
    if entries.is_null() {
        return false;
    }
    let raw = vm.heap.ptr_to_raw(entries);
    let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
    let slots = unsafe {
        core::slice::from_raw_parts_mut(
            raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            len,
        )
    };
    let mut i = 0;
    while i + 2 <= len {
        if slots[i] != SmallValue::EMPTY {
            let k = vm.unpack_small_value(slots[i]);
            if same_value_zero(vm, k, key) {
                slots[i] = SmallValue::EMPTY;
                slots[i + 1] = SmallValue::EMPTY;
                unsafe {
                    let c = vm.heap.ptr_to_raw(col_ptr) as *mut CollectionCell;
                    (*c).header.extra = (*c).header.extra.saturating_sub(1);
                }
                return true;
            }
        }
        i += 2;
    }
    false
}

pub fn set_has(vm: &Vm, col_ptr: HeapPtr32, key: Value) -> bool {
    if let Some(probe) = crate::collection_hash::hash_probe(vm, col_ptr, key) {
        return probe.is_ok();
    }
    let entries = unsafe { (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell)).entries };
    if entries.is_null() {
        return false;
    }
    let raw = vm.heap.ptr_to_raw(entries);
    let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
    let slots = unsafe {
        core::slice::from_raw_parts(
            raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
            len,
        )
    };
    for &s in slots {
        if s != SmallValue::EMPTY && same_value_zero(vm, vm.unpack_small_value(s), key) {
            return true;
        }
    }
    false
}

pub fn set_add(
    vm: &mut Vm,
    col_ptr: HeapPtr32,
    key: Value,
    is_weak: bool,
) -> Result<(), OutOfMemory> {
    // ES2024 §24.2.3.1 step 5: normalize -0 to +0 for Set values.
    let key = if key.as_f64().is_some_and(|n| n == 0.0) {
        Value::from_f64(0.0)
    } else {
        key
    };
    if set_has(vm, col_ptr, key) {
        return Ok(());
    }
    let mut scope = vm.root_scope();
    let h_col = scope.root(Value::from_object(col_ptr));
    let h_key = scope.root(key);
    let entries =
        unsafe { (*(scope.vm_ref().heap.ptr_to_raw(col_ptr) as *const CollectionCell)).entries };
    let cur_len = if entries.is_null() {
        0u32
    } else {
        unsafe { (*(scope.vm_ref().heap.ptr_to_raw(entries) as *const SmallValueArrayCell)).len }
    };
    let _ = ensure_entries_cap(scope.vm(), col_ptr, cur_len + 1)?;
    let kv = scope.get(h_key);
    let key_sv = scope.vm().pack_small_value(kv)?;
    let col_live = scope.get_ptr(h_col);
    let vm = scope.vm();
    let e_ptr = unsafe { (*(vm.heap.ptr_to_raw(col_live) as *const CollectionCell)).entries };
    let new_entry_idx = unsafe {
        let raw = vm.heap.ptr_to_raw(e_ptr);
        let ea = raw as *mut SmallValueArrayCell;
        let idx = (*ea).len as usize;
        let slots = raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
        *slots.add(idx) = key_sv;
        (*ea).len = (idx + 1) as u32;
        let c = vm.heap.ptr_to_raw(col_live) as *mut CollectionCell;
        (*c).header.extra += 1;
        idx
    };
    vm.heap.write_barrier_sv(e_ptr, key_sv);
    if is_weak {
        vm.heap.write_barrier_sv(col_live, key_sv);
    }
    let (kv_live, col_now) = (scope.get(h_key), scope.get_ptr(h_col));
    crate::collection_hash::hash_insert_after_append(scope.vm(), col_now, kv_live, new_entry_idx, 1)?;
    Ok(())
}

pub fn set_delete(vm: &mut Vm, col_ptr: HeapPtr32, key: Value) -> bool {
    if let Some(deleted) = crate::collection_hash::try_hashed_delete(vm, col_ptr, key, 1) {
        return deleted;
    }
    let entries = unsafe { (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell)).entries };
    if entries.is_null() {
        return false;
    }
    let raw = vm.heap.ptr_to_raw(entries);
    let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
    let slots = unsafe {
        core::slice::from_raw_parts_mut(
            raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            len,
        )
    };
    for s in slots.iter_mut() {
        if *s != SmallValue::EMPTY && same_value_zero(vm, vm.unpack_small_value(*s), key) {
            *s = SmallValue::EMPTY;
            unsafe {
                let c = vm.heap.ptr_to_raw(col_ptr) as *mut CollectionCell;
                (*c).header.extra = (*c).header.extra.saturating_sub(1);
            }
            return true;
        }
    }
    false
}

pub fn collection_clear(vm: &mut Vm, col_ptr: HeapPtr32) {
    unsafe {
        let c = vm.heap.ptr_to_raw(col_ptr) as *mut CollectionCell;
        let kind = (*c).header.kind().unwrap();
        let flags = (*c).header.flags();
        (*c).header = CellHeader::new(kind, flags, 0, 0);
        (*c).clear_epoch = (*c).clear_epoch.wrapping_add(1);
        (*c).hash_table = HeapPtr32::NULL;
        (*c).pad = 0;
        let entries = (*c).entries;
        if !entries.is_null() {
            let raw = vm.heap.ptr_to_raw(entries);
            let ea = raw as *mut SmallValueArrayCell;
            let old_len = (*ea).len as usize;
            if old_len > 0 {
                let slots = core::slice::from_raw_parts_mut(
                    raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                    old_len,
                );
                slots.fill(SmallValue::EMPTY);
            }
            (*ea).len = 0;
        }
    }
}

pub use crate::iter_ops::{make_iter_result_obj, make_iterator_obj};

/// Legacy step for snapshot-restored `BoundCallback::IteratorNext` iterators.
pub fn step_iterator(vm: &mut Vm, cb_id: u32) -> Result<Value, Value> {
    let (kind, target, mut idx, mut iter_epoch, exhausted) =
        match vm.roots.bound_callbacks[cb_id as usize] {
            BoundCallback::IteratorNext {
                kind,
                target,
                index,
                clear_epoch,
                exhausted,
            } => (kind, target, index, clear_epoch, exhausted),
            _ => return Err(vm.make_type_error("Invalid iterator")),
        };
    if exhausted {
        return make_iter_result_obj(vm, Value::UNDEFINED, true);
    }
    let saved = vm.push_root(target);
    let (val, done, next_idx, next_epoch) = match kind {
        IterKind::ArrayValues | IterKind::ArrayKeys | IterKind::ArrayEntries => {
            let len = match crate::array_generic::to_length(vm, target) {
                Ok(n) => n,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            if (idx as u64) >= len {
                (Value::UNDEFINED, true, idx, iter_epoch)
            } else {
                // Advance cursor BEFORE any pair/result allocation (safe across major-GC compaction!).
                if let BoundCallback::IteratorNext { index, .. } =
                    &mut vm.roots.bound_callbacks[cb_id as usize]
                {
                    *index = idx + 1;
                }
                let v = match kind {
                    IterKind::ArrayValues => {
                        let t = vm.root_at(saved);
                        match crate::array_generic::elem_get(vm, t, idx as u64) {
                            Ok(el) => el,
                            Err(e) => {
                                vm.pop_roots(saved);
                                return Err(e);
                            }
                        }
                    }
                    IterKind::ArrayKeys => Value::from_f64(idx as f64),
                    IterKind::ArrayEntries => {
                        let pair = alloc_array(vm, 2, ElementsKind::PackedValues)
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        let pr = vm.push_root(Value::from_object(pair));
                        let t = vm.root_at(saved);
                        let elem = match crate::array_generic::elem_get(vm, t, idx as u64) {
                            Ok(el) => el,
                            Err(e) => {
                                vm.pop_roots(saved);
                                return Err(e);
                            }
                        };
                        array_push(
                            vm,
                            vm.root_at(pr).as_ptr().unwrap(),
                            Value::from_f64(idx as f64),
                        )
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                        array_push(vm, vm.root_at(pr).as_ptr().unwrap(), elem)
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        let res = vm.root_at(pr);
                        vm.pop_roots(pr);
                        res
                    }
                    _ => Value::UNDEFINED,
                };
                let out = make_iter_result_obj(vm, v, false);
                vm.pop_roots(saved);
                return out;
            }
        }
        IterKind::StringChars => {
            let s = unsafe { heap_string_to_rust(&vm.heap, target.as_ptr().unwrap()) };
            if let Some(ch) = s.chars().nth(idx as usize) {
                if let BoundCallback::IteratorNext { index, .. } =
                    &mut vm.roots.bound_callbacks[cb_id as usize]
                {
                    *index = idx + 1;
                }
                let mut buf = [0u8; 4];
                let p = vm
                    .alloc_str(ch.encode_utf8(&mut buf))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                let out = make_iter_result_obj(vm, Value::from_string(p), false);
                vm.pop_roots(saved);
                return out;
            } else {
                (Value::UNDEFINED, true, idx, iter_epoch)
            }
        }
        IterKind::MapKeys | IterKind::MapValues | IterKind::MapEntries => {
            let col = target.as_ptr().unwrap();
            let (entries, cur_epoch) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(col) as *const CollectionCell);
                (c.entries, c.clear_epoch)
            };
            if cur_epoch != iter_epoch {
                idx = 0;
                iter_epoch = cur_epoch;
            }
            let mut i = (idx as usize) * 2;
            let mut found = None;
            if !entries.is_null() {
                let raw = vm.heap.ptr_to_raw(entries);
                let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                        len,
                    )
                };
                while i + 2 <= len {
                    if slots[i] != SmallValue::EMPTY {
                        found = Some((
                            vm.unpack_small_value(slots[i]),
                            vm.unpack_small_value(slots[i + 1]),
                            (i / 2 + 1) as u32,
                        ));
                        break;
                    }
                    i += 2;
                }
            }
            match found {
                None => (Value::UNDEFINED, true, idx, iter_epoch),
                Some((k, v, ni)) => {
                    if let BoundCallback::IteratorNext {
                        index, clear_epoch, ..
                    } = &mut vm.roots.bound_callbacks[cb_id as usize]
                    {
                        *index = ni;
                        *clear_epoch = iter_epoch;
                    }
                    let out_v = match kind {
                        IterKind::MapKeys => k,
                        IterKind::MapValues => v,
                        IterKind::MapEntries => {
                            let kr = vm.push_root(k);
                            let vr = vm.push_root(v);
                            let pair = alloc_array(vm, 2, ElementsKind::PackedValues)
                                .map_err(|_| vm.make_range_error("Out of memory"))?;
                            let pr = vm.push_root(Value::from_object(pair));
                            array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(kr))
                                .map_err(|_| vm.make_range_error("Out of memory"))?;
                            array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(vr))
                                .map_err(|_| vm.make_range_error("Out of memory"))?;
                            let res = vm.root_at(pr);
                            vm.pop_roots(kr);
                            res
                        }
                        _ => Value::UNDEFINED,
                    };
                    let out = make_iter_result_obj(vm, out_v, false);
                    vm.pop_roots(saved);
                    return out;
                }
            }
        }
        IterKind::SetValues | IterKind::SetEntries => {
            let col = target.as_ptr().unwrap();
            let (entries, cur_epoch) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(col) as *const CollectionCell);
                (c.entries, c.clear_epoch)
            };
            if cur_epoch != iter_epoch {
                idx = 0;
                iter_epoch = cur_epoch;
            }
            let mut i = idx as usize;
            let mut found = None;
            if !entries.is_null() {
                let raw = vm.heap.ptr_to_raw(entries);
                let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                        len,
                    )
                };
                while i < len {
                    if slots[i] != SmallValue::EMPTY {
                        found = Some((vm.unpack_small_value(slots[i]), (i + 1) as u32));
                        break;
                    }
                    i += 1;
                }
            }
            match found {
                None => (Value::UNDEFINED, true, idx, iter_epoch),
                Some((v, ni)) => {
                    if let BoundCallback::IteratorNext {
                        index, clear_epoch, ..
                    } = &mut vm.roots.bound_callbacks[cb_id as usize]
                    {
                        *index = ni;
                        *clear_epoch = iter_epoch;
                    }
                    let out_v = if kind == IterKind::SetEntries {
                        let vr = vm.push_root(v);
                        let pair = alloc_array(vm, 2, ElementsKind::PackedValues)
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        let pr = vm.push_root(Value::from_object(pair));
                        array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(vr))
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(vr))
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        let res = vm.root_at(pr);
                        vm.pop_roots(vr);
                        res
                    } else {
                        v
                    };
                    let out = make_iter_result_obj(vm, out_v, false);
                    vm.pop_roots(saved);
                    return out;
                }
            }
        }
    };

    if let BoundCallback::IteratorNext {
        target: slot_target,
        index,
        clear_epoch,
        exhausted: slot_done,
        ..
    } = &mut vm.roots.bound_callbacks[cb_id as usize]
    {
        *index = next_idx;
        *clear_epoch = next_epoch;
        if done {
            *slot_done = true;
            *slot_target = Value::UNDEFINED;
        }
    }
    let out = make_iter_result_obj(vm, val, done);
    vm.pop_roots(saved);
    out
}


#[path = "collections_builtins.rs"]
pub(crate) mod collections_builtins;
pub use collections_builtins::{
    builtin_map_ctor, builtin_map_method, builtin_set_ctor, builtin_set_method,
    builtin_weakmap_ctor, builtin_weakmap_method, builtin_weakset_ctor, builtin_weakset_method,
    collect_iterable, collect_iterable_with_method,
};
pub use crate::proxy::*;
