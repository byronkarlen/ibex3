//! ES2024 `Map`, `Set`, `WeakMap`, `WeakSet`, `Symbol`, `Proxy`, `Reflect`, and Iterators.
//!
//! @ref LLP 0003#1-gc-cell-extensions-ibex-heap--ibex-vm — Collections, Symbol, Proxy & Reflect

use crate::bigint::bigint_eq;
use crate::builtins::BuiltinId;
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_get, array_len, array_push,
    get_prop_result, put_own_prop_unchecked, typed_array_get,
};
use crate::string::{heap_string_to_rust, heap_strings_equal, value_to_bool};
use crate::vm::{BoundCallback, IterKind, Vm};
use ibex_heap::{
    CellHeader, CellKind, CollectionCell, ElementsKind, FLAG_WEAK_ENTRIES, OutOfMemory,
    SmallValueArrayCell, TypedArrayCell, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, SymbolId, Value};
use std::collections::{HashMap, HashSet};

// Well-known Symbol IDs (fixed across all realms & snapshots!)
pub const SYM_ITERATOR: SymbolId = SymbolId(1);
pub const SYM_ASYNC_ITERATOR: SymbolId = SymbolId(2);
pub const SYM_TO_STRING_TAG: SymbolId = SymbolId(3);
pub const SYM_TO_PRIMITIVE: SymbolId = SymbolId(4);
pub const SYM_HAS_INSTANCE: SymbolId = SymbolId(5);
pub const SYM_SPECIES: SymbolId = SymbolId(6);
pub const SYM_IS_CONCAT_SPREADABLE: SymbolId = SymbolId(7);
pub const SYM_MATCH: SymbolId = SymbolId(8);
pub const SYM_REPLACE: SymbolId = SymbolId(9);
pub const SYM_SEARCH: SymbolId = SymbolId(10);
pub const SYM_SPLIT: SymbolId = SymbolId(11);

/// Internal atom key prefix for Symbol-keyed properties (filtered out of string property listings).
pub const SYMBOL_KEY_PREFIX: &str = "\0@sym:";
/// Internal atom key prefix for private `#field` slots (filtered out of ALL reflection APIs).
pub const PRIVATE_KEY_PREFIX: &str = "\0#priv_";

#[inline]
pub fn is_hidden_prop_key(name: &str) -> bool {
    name.starts_with('\0')
}

#[inline]
pub fn symbol_to_prop_key(sym: SymbolId) -> String {
    format!("{SYMBOL_KEY_PREFIX}{}", sym.0)
}

#[inline]
pub fn parse_symbol_prop_key(name: &str) -> Option<SymbolId> {
    name.strip_prefix(SYMBOL_KEY_PREFIX)
        .and_then(|s| s.parse::<u32>().ok())
        .map(SymbolId)
}

/// Realm symbol registry (unique symbols, `Symbol.for` global map, and well-known symbols).
#[derive(Clone, Debug)]
pub struct SymbolTable {
    pub descriptions: Vec<Option<String>>, // index 0 unused; SymbolId(i) -> descriptions[i]
    pub global_for: HashMap<String, SymbolId>,
    pub registered: HashSet<u32>,
}

impl Default for SymbolTable {
    fn default() -> Self {
        let mut st = Self {
            descriptions: vec![None],
            global_for: HashMap::new(),
            registered: HashSet::new(),
        };
        for desc in [
            "Symbol.iterator",
            "Symbol.asyncIterator",
            "Symbol.toStringTag",
            "Symbol.toPrimitive",
            "Symbol.hasInstance",
            "Symbol.species",
            "Symbol.isConcatSpreadable",
            "Symbol.match",
            "Symbol.replace",
            "Symbol.search",
            "Symbol.split",
        ] {
            st.descriptions.push(Some(desc.to_string()));
        }
        st
    }
}

impl SymbolTable {
    pub fn create(&mut self, desc: Option<String>) -> SymbolId {
        let id = self.descriptions.len() as u32;
        self.descriptions.push(desc);
        SymbolId(id)
    }

    pub fn symbol_for(&mut self, key: &str) -> SymbolId {
        if let Some(&id) = self.global_for.get(key) {
            return id;
        }
        let id = self.create(Some(key.to_string()));
        self.global_for.insert(key.to_string(), id);
        self.registered.insert(id.0);
        id
    }

    pub fn key_for(&self, sym: SymbolId) -> Option<&str> {
        if !self.registered.contains(&sym.0) {
            return None;
        }
        self.descriptions.get(sym.0 as usize)?.as_deref()
    }

    pub fn is_registered(&self, sym: SymbolId) -> bool {
        self.registered.contains(&sym.0)
    }

    pub fn description(&self, sym: SymbolId) -> Option<&str> {
        self.descriptions.get(sym.0 as usize)?.as_deref()
    }

    pub fn format_symbol(&self, sym: SymbolId) -> String {
        match self.description(sym) {
            Some(d) => format!("Symbol({d})"),
            None => "Symbol()".to_string(),
        }
    }
}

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
            heap_strings_equal(vm.heap.cage_base(), a.as_ptr().unwrap(), b.as_ptr().unwrap())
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
pub fn alloc_collection(vm: &mut Vm, kind: CellKind, proto: HeapPtr32) -> Result<HeapPtr32, OutOfMemory> {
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
        let ea = scope.vm_ref().heap.ptr_to_raw(entries) as *mut SmallValueArrayCell;
        (*ea).header = CellHeader::new(CellKind::SmallValueArray, flags, 0, cap);
        (*ea).len = 0;
        (*ea).pad = 0;
    }
    let h_entries = scope.root(Value::from_cell(entries));
    let ptr = scope.vm().alloc_gc(core::mem::size_of::<CollectionCell>())?;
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
    }
    Ok(ptr)
}

fn ensure_entries_cap(vm: &mut Vm, col_ptr: HeapPtr32, need: u32) -> Result<HeapPtr32, OutOfMemory> {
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
    let new_cap = (cap * 2).max(8).max(need);
    let new_entries = scope.vm().alloc_gc(sv_array_size(new_cap))?;
    let col_live = scope.get_ptr(h_col);
    let vm = scope.vm();
    let old_entries = unsafe { (*(vm.heap.ptr_to_raw(col_live) as *const CollectionCell)).entries };
    let flags = if is_weak { FLAG_WEAK_ENTRIES } else { 0 };
    unsafe {
        let dst = vm.heap.ptr_to_raw(new_entries) as *mut SmallValueArrayCell;
        (*dst).header = CellHeader::new(CellKind::SmallValueArray, flags, 0, new_cap);
        (*dst).len = len;
        (*dst).pad = 0;
        if !old_entries.is_null() && len > 0 {
            let src = vm.heap.ptr_to_raw(old_entries);
            core::ptr::copy_nonoverlapping(
                src.add(core::mem::size_of::<SmallValueArrayCell>()),
                (dst as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>()),
                (len as usize) * 4,
            );
        }
        let c = vm.heap.ptr_to_raw(col_live) as *mut CollectionCell;
        (*c).entries = new_entries;
    }
    vm.heap.write_barrier_ptr(col_live, new_entries);
    Ok(new_entries)
}

fn check_collection_kind(vm: &Vm, val: Value, expected: CellKind) -> Option<HeapPtr32> {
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
    unsafe { (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell)).header.extra }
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

pub fn map_set(vm: &mut Vm, col_ptr: HeapPtr32, key: Value, val: Value, is_weak: bool) -> Result<(), OutOfMemory> {
    let mut scope = vm.root_scope();
    let h_col = scope.root(Value::from_object(col_ptr));
    let h_key = scope.root(key);
    let h_val = scope.root(val);

    let col_live = scope.get_ptr(h_col);
    let entries = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(col_live) as *const CollectionCell)).entries };
    if !entries.is_null() {
        let found_idx: Option<usize> = match crate::collection_hash::hash_probe(scope.vm_ref(), col_live, key) {
            Some(Ok(idx)) => Some(idx),
            Some(Err(_)) => None,
            None => {
                let len = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(entries) as *const SmallValueArrayCell)).len as usize };
                let mut hit: Option<usize> = None;
                let mut i = 0;
                while i + 2 <= len {
                    let sv_k = unsafe {
                        *((scope.vm_ref().heap.ptr_to_raw(entries).add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue).add(i))
                    };
                    if sv_k != SmallValue::EMPTY
                        && same_value_zero(scope.vm_ref(), scope.vm_ref().unpack_small_value(sv_k), key)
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
            let v = scope.get(h_val);
            let val_sv = scope.vm().pack_small_value(v)?;
            let col_now = scope.get_ptr(h_col);
            let vm = scope.vm();
            let ent_now = unsafe { (*(vm.heap.ptr_to_raw(col_now) as *const CollectionCell)).entries };
            unsafe {
                let slots = vm.heap.ptr_to_raw(ent_now).add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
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
    } else {
        let kv_live = scope.get(h_key);
        let col_now = scope.get_ptr(h_col);
        crate::collection_hash::hash_insert_after_append(scope.vm(), col_now, kv_live, new_entry_idx, 2)?;
    }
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

pub fn set_add(vm: &mut Vm, col_ptr: HeapPtr32, key: Value, is_weak: bool) -> Result<(), OutOfMemory> {
    if set_has(vm, col_ptr, key) {
        return Ok(());
    }
    let mut scope = vm.root_scope();
    let h_col = scope.root(Value::from_object(col_ptr));
    let h_key = scope.root(key);
    let entries = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(col_ptr) as *const CollectionCell)).entries };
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
    } else {
        let kv_live = scope.get(h_key);
        let col_now = scope.get_ptr(h_col);
        crate::collection_hash::hash_insert_after_append(scope.vm(), col_now, kv_live, new_entry_idx, 1)?;
    }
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
        let entries = (*c).entries;
        if !entries.is_null() {
            let ea = vm.heap.ptr_to_raw(entries) as *mut SmallValueArrayCell;
            (*ea).len = 0;
        }
    }
}

/// Create a JS iterator object `{ next(), [Symbol.iterator]() { return this; } }`.
pub fn make_iterator_obj(vm: &mut Vm, kind: IterKind, target: Value) -> Result<Value, OutOfMemory> {
    let saved = vm.push_root(target);
    let op = vm.roots.intrinsics.object_proto;
    let obj = alloc_object_with_proto(vm, op, 4)?;
    let o_root = vm.push_root(Value::from_object(obj));

    let next_fn = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "next", u32::MAX)?;
    let t_live = vm.root_at(saved);
    let clear_epoch = if matches!(
        kind,
        IterKind::MapKeys
            | IterKind::MapValues
            | IterKind::MapEntries
            | IterKind::SetValues
            | IterKind::SetEntries
    ) && t_live.is_object()
    {
        unsafe { (*(vm.heap.ptr_to_raw(t_live.as_ptr().unwrap()) as *const CollectionCell)).clear_epoch }
    } else {
        0
    };
    vm.attach_bound_callback(
        next_fn,
        BoundCallback::IteratorNext {
            kind,
            target: t_live,
            index: 0,
            clear_epoch,
            exhausted: false,
        },
    );
    let a_next = vm.roots.atoms.intern("next");
    put_own_prop_unchecked(vm, vm.root_at(o_root).as_ptr().unwrap(), a_next, Value::from_object(next_fn))?;

    let self_fn = alloc_native_fn(vm, BuiltinId::ReturnThis as u32, "[Symbol.iterator]", 0)?;
    let a_iter = vm.roots.atoms.intern(&symbol_to_prop_key(SYM_ITERATOR));
    put_own_prop_unchecked(vm, vm.root_at(o_root).as_ptr().unwrap(), a_iter, Value::from_object(self_fn))?;

    let out = vm.root_at(o_root);
    vm.pop_roots(saved);
    Ok(out)
}

/// Step a built-in iterator (`Array`, `String`, `Map`, `Set`) and return `{ value, done }`.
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
            let arr = target.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(arr) as *const CellHeader) };
            let is_ta = hdr.kind() == Some(CellKind::TypedArray);
            let len = if is_ta { hdr.extra as usize } else { array_len(vm, arr) };
            if (idx as usize) >= len {
                (Value::UNDEFINED, true, idx, iter_epoch)
            } else {
                // Advance cursor BEFORE any pair/result allocation (safe across major-GC compaction!).
                if let BoundCallback::IteratorNext { index, .. } =
                    &mut vm.roots.bound_callbacks[cb_id as usize]
                {
                    *index = idx + 1;
                }
                let get_elem = |vm: &mut Vm, p: HeapPtr32, i: usize| -> Value {
                    if is_ta { typed_array_get(vm, p, i) } else { array_get(vm, p, i) }
                };
                let v = match kind {
                    IterKind::ArrayValues => get_elem(vm, arr, idx as usize),
                    IterKind::ArrayKeys => Value::from_f64(idx as f64),
                    IterKind::ArrayEntries => {
                        let pair = alloc_array(vm, 2, ElementsKind::PackedValues)
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        let pr = vm.push_root(Value::from_object(pair));
                        let elem = get_elem(vm, vm.root_at(saved).as_ptr().unwrap(), idx as usize);
                        array_push(vm, vm.root_at(pr).as_ptr().unwrap(), Value::from_f64(idx as f64))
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
            let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), target.as_ptr().unwrap()) };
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

fn make_iter_result_obj(vm: &mut Vm, val: Value, done: bool) -> Result<Value, Value> {
    let val_root = vm.push_root(val);
    let op = vm.roots.intrinsics.object_proto;
    let res_obj = alloc_object_with_proto(vm, op, 2).map_err(|_| vm.make_range_error("Out of memory"))?;
    let r_root = vm.push_root(Value::from_object(res_obj));
    let a_val = vm.roots.atoms.intern("value");
    let a_done = vm.roots.atoms.intern("done");
    put_own_prop_unchecked(vm, vm.root_at(r_root).as_ptr().unwrap(), a_val, vm.root_at(val_root))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(r_root).as_ptr().unwrap(), a_done, Value::from_bool(done))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let out = vm.root_at(r_root);
    vm.pop_roots(val_root);
    Ok(out)
}

#[inline]
fn is_intrinsic_native(vm: &Vm, val: Value, expected: BuiltinId) -> bool {
    if let Some(p) = val.as_ptr()
        && val.is_object()
    {
        let nf = unsafe { &*(vm.heap.ptr_to_raw(p) as *const ibex_heap::NativeFnCell) };
        return nf.header.kind() == Some(CellKind::NativeFn)
            && nf.header.extra == expected as u32
            && nf.bound_cap == 0;
    }
    false
}

/// Collect all values from any JS iterable after consulting `[Symbol.iterator]` (own or inherited),
/// only taking direct storage fast paths when the resolved iterator method is the unmodified intrinsic.
pub fn collect_iterable(vm: &mut Vm, iterable: Value) -> Result<Vec<Value>, Value> {
    if iterable.is_null() || iterable.is_undefined() {
        return Err(vm.make_type_error("Value is not iterable"));
    }
    let saved = vm.push_root(iterable);
    let a_iter = vm.roots.atoms.intern(&symbol_to_prop_key(SYM_ITERATOR));
    let iter_fn = match get_prop_result(vm, vm.root_at(saved), a_iter, None) {
        Ok(f) => f,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let res = collect_iterable_with_method(vm, vm.root_at(saved), iter_fn);
    vm.pop_roots(saved);
    res
}

/// Collect values given an already-resolved `[Symbol.iterator]` property `iter_fn`.
pub fn collect_iterable_with_method(
    vm: &mut Vm,
    iterable: Value,
    iter_fn: Value,
) -> Result<Vec<Value>, Value> {
    if !crate::proxy::is_callable(vm, iter_fn) {
        return Err(vm.make_type_error("Value is not iterable"));
    }
    let saved = vm.push_root(iterable);
    let fn_root = vm.push_root(iter_fn);
    let live = vm.root_at(saved);

    if live.is_string() && is_intrinsic_native(vm, iter_fn, BuiltinId::StringIterator) {
        let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), live.as_ptr().unwrap()) };
        let out_base = vm.roots.handles.len();
        let mut count = 0usize;
        for ch in s.chars() {
            let mut buf = [0u8; 4];
            let p = vm
                .alloc_str(ch.encode_utf8(&mut buf))
                .map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
            vm.push_root(Value::from_string(p));
            count += 1;
        }
        let res: Vec<Value> = (0..count).map(|i| vm.root_at(out_base + i)).collect();
        vm.pop_roots(saved);
        return Ok(res);
    }

    if live.is_object() {
        let ptr = live.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Array)
                if is_intrinsic_native(vm, iter_fn, BuiltinId::ArrayValues) =>
            {
                let len = array_len(vm, ptr);
                let mut res = Vec::with_capacity(len);
                for i in 0..len {
                    res.push(array_get(vm, ptr, i));
                }
                vm.pop_roots(saved);
                return Ok(res);
            }
            Some(CellKind::TypedArray)
                if is_intrinsic_native(vm, iter_fn, BuiltinId::ArrayValues) =>
            {
                let len = unsafe {
                    (*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell)).header.extra as usize
                };
                let mut res = Vec::with_capacity(len);
                for i in 0..len {
                    res.push(typed_array_get(vm, ptr, i));
                }
                vm.pop_roots(saved);
                return Ok(res);
            }
            Some(CellKind::Set)
                if is_intrinsic_native(vm, iter_fn, BuiltinId::SetValues) =>
            {
                let entries =
                    unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell)).entries };
                let mut res = Vec::new();
                if !entries.is_null() {
                    let raw = vm.heap.ptr_to_raw(entries);
                    let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
                    let slots = unsafe {
                        core::slice::from_raw_parts(
                            raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                            len,
                        )
                    };
                    for &s in slots {
                        if s != SmallValue::EMPTY {
                            res.push(vm.unpack_small_value(s));
                        }
                    }
                }
                vm.pop_roots(saved);
                return Ok(res);
            }
            Some(CellKind::Map)
                if is_intrinsic_native(vm, iter_fn, BuiltinId::MapEntries) =>
            {
                let entries =
                    unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell)).entries };
                let mut pairs = Vec::new();
                if !entries.is_null() {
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
                            pairs.push((
                                vm.unpack_small_value(slots[i]),
                                vm.unpack_small_value(slots[i + 1]),
                            ));
                        }
                        i += 2;
                    }
                }
                let base_r = vm.roots.handles.len();
                for &(k, v) in &pairs {
                    vm.push_root(k);
                    vm.push_root(v);
                }
                let out_base = vm.roots.handles.len();
                for idx in 0..pairs.len() {
                    let pair = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| {
                        vm.pop_roots(saved);
                        vm.make_range_error("Out of memory")
                    })?;
                    let pr = vm.push_root(Value::from_object(pair));
                    if array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(base_r + idx * 2))
                        .is_err()
                        || array_push(
                            vm,
                            vm.root_at(pr).as_ptr().unwrap(),
                            vm.root_at(base_r + idx * 2 + 1),
                        )
                        .is_err()
                    {
                        vm.pop_roots(saved);
                        return Err(vm.make_range_error("Out of memory"));
                    }
                }
                let res: Vec<Value> = (0..pairs.len()).map(|i| vm.root_at(out_base + i)).collect();
                vm.pop_roots(saved);
                return Ok(res);
            }
            _ => {}
        }
    }

    // Generic protocol: invoke `[Symbol.iterator]()` then `.next()` loop!
    let iter_obj = match vm.call_value(vm.root_at(fn_root), vm.root_at(saved), &[]) {
        Ok(o) => o,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    if !iter_obj.is_object() {
        vm.pop_roots(saved);
        return Err(vm.make_type_error("Iterator result is not an object"));
    }
    let iter_root = vm.push_root(iter_obj);
    let a_next = vm.roots.atoms.intern("next");
    let a_done = vm.roots.atoms.intern("done");
    let a_val = vm.roots.atoms.intern("value");
    let out_base = vm.roots.handles.len();
    let mut count = 0usize;
    for _ in 0..1_000_000 {
        let cur_iter = vm.root_at(iter_root);
        let next_fn = match get_prop_result(vm, cur_iter, a_next, None) {
            Ok(f) => f,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let step = match vm.call_value(next_fn, vm.root_at(iter_root), &[]) {
            Ok(s) => s,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        if !step.is_object() {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("Iterator result is not an object"));
        }
        let sr = vm.push_root(step);
        let done_v = match get_prop_result(vm, vm.root_at(sr), a_done, None) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let is_done = unsafe { value_to_bool(vm.heap.cage_base(), done_v) };
        if is_done {
            vm.pop_roots(sr);
            break;
        }
        let val = match get_prop_result(vm, vm.root_at(sr), a_val, None) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        vm.pop_roots(sr);
        vm.push_root(val);
        count += 1;
    }
    let res: Vec<Value> = (0..count).map(|i| vm.root_at(out_base + i)).collect();
    vm.pop_roots(saved);
    Ok(res)
}

// =============================================================================
// Map / Set / WeakMap / WeakSet / Symbol Builtins
// =============================================================================

pub fn builtin_map_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let init_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(init_arg);
    let mp = vm.roots.intrinsics.map_proto;
    let m = alloc_collection(vm, CellKind::Map, mp).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let m_root = vm.push_root(Value::from_object(m));
    let init = vm.root_at(saved);
    if !init.is_undefined() && !init.is_null() {
        let items = match collect_iterable(vm, init) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let base = vm.roots.handles.len();
        for &it in &items {
            vm.push_root(it);
        }
        for i in 0..items.len() {
            let entry = vm.root_at(base + i);
            if !entry.is_object() {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Iterator value is not an entry object"));
            }
            let (k, v) = {
                let p = entry.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Array) {
                    (array_get(vm, p, 0), array_get(vm, p, 1))
                } else {
                    let a0 = vm.roots.atoms.intern("0");
                    let a1 = vm.roots.atoms.intern("1");
                    let k0 = get_prop_result(vm, entry, a0, None).inspect_err(|_| {
                        vm.pop_roots(saved);
                    })?;
                    let kr = vm.push_root(k0);
                    let v0 = get_prop_result(vm, vm.root_at(base + i), a1, None).inspect_err(|_| {
                        vm.pop_roots(saved);
                    })?;
                    let k_live = vm.root_at(kr);
                    vm.pop_roots(kr);
                    (k_live, v0)
                }
            };
            let m_live = vm.root_at(m_root).as_ptr().unwrap();
            map_set(vm, m_live, k, v, false).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
        }
    }
    let out = vm.root_at(m_root);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_set_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let init_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(init_arg);
    let sp = vm.roots.intrinsics.set_proto;
    let s = alloc_collection(vm, CellKind::Set, sp).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let s_root = vm.push_root(Value::from_object(s));
    let init = vm.root_at(saved);
    if !init.is_undefined() && !init.is_null() {
        let items = match collect_iterable(vm, init) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let base = vm.roots.handles.len();
        for &it in &items {
            vm.push_root(it);
        }
        for i in 0..items.len() {
            let item = vm.root_at(base + i);
            let s_live = vm.root_at(s_root).as_ptr().unwrap();
            set_add(vm, s_live, item, false).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
        }
    }
    let out = vm.root_at(s_root);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_weakmap_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let init_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(init_arg);
    let wp = vm.roots.intrinsics.weakmap_proto;
    let wm = alloc_collection(vm, CellKind::WeakMap, wp).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let wm_root = vm.push_root(Value::from_object(wm));
    let init = vm.root_at(saved);
    if !init.is_undefined() && !init.is_null() {
        let items = match collect_iterable(vm, init) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let base = vm.roots.handles.len();
        for &it in &items {
            vm.push_root(it);
        }
        for i in 0..items.len() {
            let entry = vm.root_at(base + i);
            if !entry.is_object() {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Iterator value is not an entry object"));
            }
            let (k, v) = {
                let p = entry.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Array) {
                    (array_get(vm, p, 0), array_get(vm, p, 1))
                } else {
                    let a0 = vm.roots.atoms.intern("0");
                    let a1 = vm.roots.atoms.intern("1");
                    let k0 = get_prop_result(vm, entry, a0, None).inspect_err(|_| {
                        vm.pop_roots(saved);
                    })?;
                    let kr = vm.push_root(k0);
                    let v0 = get_prop_result(vm, vm.root_at(base + i), a1, None).inspect_err(|_| {
                        vm.pop_roots(saved);
                    })?;
                    let k_live = vm.root_at(kr);
                    vm.pop_roots(kr);
                    (k_live, v0)
                }
            };
            if !can_be_held_weakly(vm, k) {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Invalid value used as weak map key"));
            }
            let wm_live = vm.root_at(wm_root).as_ptr().unwrap();
            map_set(vm, wm_live, k, v, true).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
        }
    }
    let out = vm.root_at(wm_root);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_weakset_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let init_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(init_arg);
    let wp = vm.roots.intrinsics.weakset_proto;
    let ws = alloc_collection(vm, CellKind::WeakSet, wp).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let ws_root = vm.push_root(Value::from_object(ws));
    let init = vm.root_at(saved);
    if !init.is_undefined() && !init.is_null() {
        let items = match collect_iterable(vm, init) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let base = vm.roots.handles.len();
        for &it in &items {
            vm.push_root(it);
        }
        for i in 0..items.len() {
            let item = vm.root_at(base + i);
            if !can_be_held_weakly(vm, item) {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Invalid value used in weak set"));
            }
            let ws_live = vm.root_at(ws_root).as_ptr().unwrap();
            set_add(vm, ws_live, item, true).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
        }
    }
    let out = vm.root_at(ws_root);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_map_method(vm: &mut Vm, this: Value, args: &[Value], op: u8) -> Result<Value, Value> {
    let Some(ptr) = check_collection_kind(vm, this, CellKind::Map) else {
        return Err(vm.make_type_error("Map method called on non-Map"));
    };
    let k = args.first().copied().unwrap_or(Value::UNDEFINED);
    let v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match op {
        0 => Ok(map_get(vm, ptr, k).unwrap_or(Value::UNDEFINED)),
        1 => {
            let saved = vm.push_root(this);
            map_set(vm, ptr, k, v, false).map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        2 => Ok(Value::from_bool(map_get(vm, ptr, k).is_some())),
        3 => Ok(Value::from_bool(map_delete(vm, ptr, k))),
        4 => {
            collection_clear(vm, ptr);
            Ok(Value::UNDEFINED)
        }
        5 => {
            // forEach(cb, thisArg)
            let cb = k;
            let this_arg = v;
            let saved = vm.push_root(this);
            vm.push_root(cb);
            vm.push_root(this_arg);
            let mut idx = 0usize;
            let mut last_epoch = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell)).clear_epoch };
            loop {
                let col = vm.root_at(saved).as_ptr().unwrap();
                let (entries, cur_epoch) = unsafe {
                    let c = &*(vm.heap.ptr_to_raw(col) as *const CollectionCell);
                    (c.entries, c.clear_epoch)
                };
                if cur_epoch != last_epoch {
                    idx = 0;
                    last_epoch = cur_epoch;
                }
                if entries.is_null() {
                    break;
                }
                let raw = vm.heap.ptr_to_raw(entries);
                let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
                if idx + 2 > len {
                    break;
                }
                let (sk, sv) = unsafe {
                    let s = raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue;
                    (*s.add(idx), *s.add(idx + 1))
                };
                idx += 2;
                if sk != SmallValue::EMPTY {
                    let kv = vm.unpack_small_value(sk);
                    let vv = vm.unpack_small_value(sv);
                    vm.call_value(vm.root_at(saved + 1), vm.root_at(saved + 2), &[vv, kv, vm.root_at(saved)])?;
                }
            }
            vm.pop_roots(saved);
            Ok(Value::UNDEFINED)
        }
        6 => make_iterator_obj(vm, IterKind::MapKeys, this).map_err(|_| vm.make_range_error("Out of memory")),
        7 => make_iterator_obj(vm, IterKind::MapValues, this).map_err(|_| vm.make_range_error("Out of memory")),
        8 => make_iterator_obj(vm, IterKind::MapEntries, this).map_err(|_| vm.make_range_error("Out of memory")),
        _ => Ok(Value::UNDEFINED),
    }
}

pub fn builtin_set_method(vm: &mut Vm, this: Value, args: &[Value], op: u8) -> Result<Value, Value> {
    let Some(ptr) = check_collection_kind(vm, this, CellKind::Set) else {
        return Err(vm.make_type_error("Set method called on non-Set"));
    };
    let k = args.first().copied().unwrap_or(Value::UNDEFINED);
    let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match op {
        0 => {
            let saved = vm.push_root(this);
            set_add(vm, ptr, k, false).map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        1 => Ok(Value::from_bool(set_has(vm, ptr, k))),
        2 => Ok(Value::from_bool(set_delete(vm, ptr, k))),
        3 => {
            collection_clear(vm, ptr);
            Ok(Value::UNDEFINED)
        }
        4 => {
            // forEach(cb, thisArg)
            let saved = vm.push_root(this);
            vm.push_root(k);
            vm.push_root(this_arg);
            let mut idx = 0usize;
            let mut last_epoch = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell)).clear_epoch };
            loop {
                let col = vm.root_at(saved).as_ptr().unwrap();
                let (entries, cur_epoch) = unsafe {
                    let c = &*(vm.heap.ptr_to_raw(col) as *const CollectionCell);
                    (c.entries, c.clear_epoch)
                };
                if cur_epoch != last_epoch {
                    idx = 0;
                    last_epoch = cur_epoch;
                }
                if entries.is_null() {
                    break;
                }
                let raw = vm.heap.ptr_to_raw(entries);
                let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
                if idx >= len {
                    break;
                }
                let sv = unsafe {
                    *(raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue).add(idx)
                };
                idx += 1;
                if sv != SmallValue::EMPTY {
                    let vv = vm.unpack_small_value(sv);
                    vm.call_value(vm.root_at(saved + 1), vm.root_at(saved + 2), &[vv, vv, vm.root_at(saved)])?;
                }
            }
            vm.pop_roots(saved);
            Ok(Value::UNDEFINED)
        }
        5 => make_iterator_obj(vm, IterKind::SetValues, this).map_err(|_| vm.make_range_error("Out of memory")),
        6 => make_iterator_obj(vm, IterKind::SetEntries, this).map_err(|_| vm.make_range_error("Out of memory")),
        _ => Ok(Value::UNDEFINED),
    }
}

pub fn builtin_weakmap_method(vm: &mut Vm, this: Value, args: &[Value], op: u8) -> Result<Value, Value> {
    let Some(ptr) = check_collection_kind(vm, this, CellKind::WeakMap) else {
        return Err(vm.make_type_error("WeakMap method called on non-WeakMap"));
    };
    let k = args.first().copied().unwrap_or(Value::UNDEFINED);
    let v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match op {
        0 => Ok(if can_be_held_weakly(vm, k) {
            map_get(vm, ptr, k).unwrap_or(Value::UNDEFINED)
        } else {
            Value::UNDEFINED
        }),
        1 => {
            if !can_be_held_weakly(vm, k) {
                return Err(vm.make_type_error("Invalid value used as weak map key"));
            }
            let saved = vm.push_root(this);
            map_set(vm, ptr, k, v, true).map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        2 => Ok(Value::from_bool(can_be_held_weakly(vm, k) && map_get(vm, ptr, k).is_some())),
        3 => Ok(Value::from_bool(can_be_held_weakly(vm, k) && map_delete(vm, ptr, k))),
        _ => Ok(Value::UNDEFINED),
    }
}

pub fn builtin_weakset_method(vm: &mut Vm, this: Value, args: &[Value], op: u8) -> Result<Value, Value> {
    let Some(ptr) = check_collection_kind(vm, this, CellKind::WeakSet) else {
        return Err(vm.make_type_error("WeakSet method called on non-WeakSet"));
    };
    let k = args.first().copied().unwrap_or(Value::UNDEFINED);
    match op {
        0 => {
            if !can_be_held_weakly(vm, k) {
                return Err(vm.make_type_error("Invalid value used in weak set"));
            }
            let saved = vm.push_root(this);
            set_add(vm, ptr, k, true).map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        1 => Ok(Value::from_bool(can_be_held_weakly(vm, k) && set_has(vm, ptr, k))),
        2 => Ok(Value::from_bool(can_be_held_weakly(vm, k) && set_delete(vm, ptr, k))),
        _ => Ok(Value::UNDEFINED),
    }
}

pub fn builtin_symbol_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let desc = match args.first().copied() {
        None => None,
        Some(v) if v.is_undefined() => None,
        Some(v) => Some(vm.format_value(v)),
    };
    let id = vm.symbols.create(desc);
    Ok(Value::from_symbol(id))
}

pub fn builtin_symbol_for(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let key = vm.format_value(args.first().copied().unwrap_or(Value::UNDEFINED));
    Ok(Value::from_symbol(vm.symbols.symbol_for(&key)))
}

pub fn builtin_symbol_key_for(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let Some(sym) = v.as_symbol() else {
        return Err(vm.make_type_error("Symbol.keyFor requires a symbol"));
    };
    match vm.symbols.key_for(sym).map(|s| s.to_string()) {
        Some(k) => {
            let p = vm.alloc_str(&k).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        None => Ok(Value::UNDEFINED),
    }
}

pub use crate::proxy::*;
