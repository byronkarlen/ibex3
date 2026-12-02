//! ES2024 `Map`, `Set`, `WeakMap`, `WeakSet`, `Symbol`, `Proxy`, `Reflect`, and Iterators.
//!
//! @ref LLP 0003#1-gc-cell-extensions-ibex-heap--ibex-vm — Collections, Symbol, Proxy & Reflect

use crate::bigint::bigint_eq;
use crate::builtins::BuiltinId;
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_get, array_len, array_push,
    delete_prop_by_atom, get_prop_by_atom, has_prop_by_atom, is_object_frozen, prototype_of,
    put_own_prop_unchecked, put_prop_with_ic, read_own_slot, typed_array_get,
};
use crate::string::{heap_string_to_rust, heap_strings_equal, value_to_bool};
use crate::vm::{BoundCallback, IterKind, Vm};
use ibex_heap::{
    CellHeader, CellKind, CollectionCell, ElementsKind, FLAG_WEAK_ENTRIES, OutOfMemory, ProxyCell,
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

pub fn alloc_collection(vm: &mut Vm, kind: CellKind, proto: HeapPtr32) -> Result<HeapPtr32, OutOfMemory> {
    let saved = vm.push_root(Value::from_object(proto));
    let flags = if matches!(kind, CellKind::WeakMap | CellKind::WeakSet) {
        FLAG_WEAK_ENTRIES
    } else {
        0
    };
    let cap = 8u32;
    let entries = vm.alloc_gc(sv_array_size(cap))?;
    unsafe {
        let ea = vm.heap.ptr_to_raw(entries) as *mut SmallValueArrayCell;
        (*ea).header = CellHeader::new(CellKind::SmallValueArray, flags, 0, cap);
        (*ea).len = 0;
        (*ea).pad = 0;
    }
    let e_root = vm.push_root(Value::from_cell(entries));
    let ptr = vm.alloc_gc(core::mem::size_of::<CollectionCell>())?;
    let proto_live = vm.root_at(saved).as_ptr().unwrap();
    let entries_live = vm.root_at(e_root).as_ptr().unwrap();
    vm.pop_roots(saved);

    unsafe {
        let c = vm.heap.ptr_to_raw(ptr) as *mut CollectionCell;
        (*c).header = CellHeader::new(kind, 0, 0, 0);
        (*c).proto = proto_live;
        (*c).entries = entries_live;
        (*c).props = HeapPtr32::NULL;
        (*c).pad = 0;
    }
    Ok(ptr)
}

fn ensure_entries_cap(vm: &mut Vm, col_ptr: HeapPtr32, need: u32) -> Result<HeapPtr32, OutOfMemory> {
    let saved = vm.push_root(Value::from_object(col_ptr));
    let (entries, is_weak) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        let w = matches!(c.header.kind(), Some(CellKind::WeakMap | CellKind::WeakSet));
        (c.entries, w)
    };
    let (len, cap) = if entries.is_null() {
        (0u32, 0u32)
    } else {
        unsafe {
            let ea = &*(vm.heap.ptr_to_raw(entries) as *const SmallValueArrayCell);
            (ea.len, ea.header.extra)
        }
    };
    if need <= cap {
        vm.pop_roots(saved);
        return Ok(entries);
    }
    let new_cap = (cap * 2).max(8).max(need);
    let new_entries = vm.alloc_gc(sv_array_size(new_cap))?;
    let col_live = vm.root_at(saved).as_ptr().unwrap();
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
    vm.pop_roots(saved);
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
    let saved = vm.push_root(Value::from_object(col_ptr));
    vm.push_root(key);
    vm.push_root(val);

    let key_sv = vm.pack_small_value(key)?;
    let val_sv = vm.pack_small_value(vm.root_at(saved + 2))?;
    let col_live = vm.root_at(saved).as_ptr().unwrap();
    let key_live = vm.root_at(saved + 1);

    let entries = unsafe { (*(vm.heap.ptr_to_raw(col_live) as *const CollectionCell)).entries };
    if !entries.is_null() {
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
                if same_value_zero(vm, k, key_live) {
                    slots[i + 1] = val_sv;
                    vm.heap.write_barrier_sv(entries, val_sv);
                    if is_weak {
                        vm.heap.write_barrier_sv(col_live, val_sv);
                    }
                    vm.pop_roots(saved);
                    return Ok(());
                }
            }
            i += 2;
        }
    }

    let cur_len = if entries.is_null() {
        0u32
    } else {
        unsafe { (*(vm.heap.ptr_to_raw(entries) as *const SmallValueArrayCell)).len }
    };
    let e_ptr = ensure_entries_cap(vm, col_live, cur_len + 2)?;
    let col_live = vm.root_at(saved).as_ptr().unwrap();
    unsafe {
        let raw = vm.heap.ptr_to_raw(e_ptr);
        let ea = raw as *mut SmallValueArrayCell;
        let idx = (*ea).len as usize;
        let slots = raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
        *slots.add(idx) = key_sv;
        *slots.add(idx + 1) = val_sv;
        (*ea).len = (idx + 2) as u32;
        let c = vm.heap.ptr_to_raw(col_live) as *mut CollectionCell;
        (*c).header.extra += 1;
    }
    vm.heap.write_barrier_sv(e_ptr, key_sv);
    vm.heap.write_barrier_sv(e_ptr, val_sv);
    if is_weak {
        vm.heap.write_barrier_sv(col_live, key_sv);
        vm.heap.write_barrier_sv(col_live, val_sv);
    }
    vm.pop_roots(saved);
    Ok(())
}

pub fn map_delete(vm: &mut Vm, col_ptr: HeapPtr32, key: Value) -> bool {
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
    let saved = vm.push_root(Value::from_object(col_ptr));
    vm.push_root(key);
    let key_sv = vm.pack_small_value(key)?;
    let col_live = vm.root_at(saved).as_ptr().unwrap();
    let entries = unsafe { (*(vm.heap.ptr_to_raw(col_live) as *const CollectionCell)).entries };
    let cur_len = if entries.is_null() {
        0u32
    } else {
        unsafe { (*(vm.heap.ptr_to_raw(entries) as *const SmallValueArrayCell)).len }
    };
    let e_ptr = ensure_entries_cap(vm, col_live, cur_len + 1)?;
    let col_live = vm.root_at(saved).as_ptr().unwrap();
    unsafe {
        let raw = vm.heap.ptr_to_raw(e_ptr);
        let ea = raw as *mut SmallValueArrayCell;
        let idx = (*ea).len as usize;
        let slots = raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
        *slots.add(idx) = key_sv;
        (*ea).len = (idx + 1) as u32;
        let c = vm.heap.ptr_to_raw(col_live) as *mut CollectionCell;
        (*c).header.extra += 1;
    }
    vm.heap.write_barrier_sv(e_ptr, key_sv);
    if is_weak {
        vm.heap.write_barrier_sv(col_live, key_sv);
    }
    vm.pop_roots(saved);
    Ok(())
}

pub fn set_delete(vm: &mut Vm, col_ptr: HeapPtr32, key: Value) -> bool {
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
        (*c).header.extra = 0;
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

    let t_live = vm.root_at(saved);
    let cb_id = vm.register_bound_callback(BoundCallback::IteratorNext {
        kind,
        target: t_live,
        index: 0,
    });
    let next_fn = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "next", cb_id)?;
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
    let (kind, target, idx) = match vm.roots.bound_callbacks[cb_id as usize] {
        BoundCallback::IteratorNext { kind, target, index } => (kind, target, index),
        _ => return Err(vm.make_type_error("Invalid iterator")),
    };
    let saved = vm.push_root(target);
    let (val, done, next_idx) = match kind {
        IterKind::ArrayValues | IterKind::ArrayKeys | IterKind::ArrayEntries => {
            let arr = target.as_ptr().unwrap();
            let len = array_len(vm, arr);
            if (idx as usize) >= len {
                (Value::UNDEFINED, true, idx)
            } else {
                let v = match kind {
                    IterKind::ArrayValues => array_get(vm, arr, idx as usize),
                    IterKind::ArrayKeys => Value::from_f64(idx as f64),
                    IterKind::ArrayEntries => {
                        let pair = alloc_array(vm, 2, ElementsKind::PackedValues)
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        let pr = vm.push_root(Value::from_object(pair));
                        let elem = array_get(vm, vm.root_at(saved).as_ptr().unwrap(), idx as usize);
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
                (v, false, idx + 1)
            }
        }
        IterKind::StringChars => {
            let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), target.as_ptr().unwrap()) };
            if let Some(ch) = s.chars().nth(idx as usize) {
                let mut buf = [0u8; 4];
                let p = vm
                    .alloc_str(ch.encode_utf8(&mut buf))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                (Value::from_string(p), false, idx + 1)
            } else {
                (Value::UNDEFINED, true, idx)
            }
        }
        IterKind::MapKeys | IterKind::MapValues | IterKind::MapEntries => {
            let col = target.as_ptr().unwrap();
            let entries = unsafe { (*(vm.heap.ptr_to_raw(col) as *const CollectionCell)).entries };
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
                None => (Value::UNDEFINED, true, idx),
                Some((k, v, ni)) => {
                    let out = match kind {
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
                    (out, false, ni)
                }
            }
        }
        IterKind::SetValues | IterKind::SetEntries => {
            let col = target.as_ptr().unwrap();
            let entries = unsafe { (*(vm.heap.ptr_to_raw(col) as *const CollectionCell)).entries };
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
                None => (Value::UNDEFINED, true, idx),
                Some((v, ni)) => {
                    let out = if kind == IterKind::SetEntries {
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
                    (out, false, ni)
                }
            }
        }
    };

    if let BoundCallback::IteratorNext { index, .. } = &mut vm.roots.bound_callbacks[cb_id as usize] {
        *index = next_idx;
    }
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
    vm.pop_roots(saved);
    Ok(out)
}

/// Collect all values from any JS iterable (Array, String, TypedArray, Map, Set, or `[Symbol.iterator]`).
pub fn collect_iterable(vm: &mut Vm, iterable: Value) -> Result<Vec<Value>, Value> {
    if iterable.is_null() || iterable.is_undefined() {
        return Err(vm.make_type_error("Value is not iterable"));
    }
    let saved = vm.push_root(iterable);
    if iterable.is_string() {
        let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), iterable.as_ptr().unwrap()) };
        let mut out = Vec::new();
        for ch in s.chars() {
            let mut buf = [0u8; 4];
            let p = vm
                .alloc_str(ch.encode_utf8(&mut buf))
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let v = Value::from_string(p);
            vm.push_root(v);
            out.push(v);
        }
        let res: Vec<Value> = (0..out.len()).map(|i| vm.root_at(saved + 1 + i)).collect();
        vm.pop_roots(saved);
        return Ok(res);
    }
    if iterable.is_object() {
        let ptr = iterable.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Array) => {
                let len = array_len(vm, ptr);
                let mut res = Vec::with_capacity(len);
                for i in 0..len {
                    res.push(array_get(vm, ptr, i));
                }
                vm.pop_roots(saved);
                return Ok(res);
            }
            Some(CellKind::TypedArray) => {
                let len = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell)).header.extra as usize };
                let mut res = Vec::with_capacity(len);
                for i in 0..len {
                    res.push(typed_array_get(vm, ptr, i));
                }
                vm.pop_roots(saved);
                return Ok(res);
            }
            Some(CellKind::Set) => {
                let entries = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell)).entries };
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
            Some(CellKind::Map) => {
                let entries = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell)).entries };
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
                            pairs.push((vm.unpack_small_value(slots[i]), vm.unpack_small_value(slots[i + 1])));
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
                    let pair = alloc_array(vm, 2, ElementsKind::PackedValues)
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                    let pr = vm.push_root(Value::from_object(pair));
                    array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(base_r + idx * 2))
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                    array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(base_r + idx * 2 + 1))
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                }
                let res: Vec<Value> = (0..pairs.len()).map(|i| vm.root_at(out_base + i)).collect();
                vm.pop_roots(saved);
                return Ok(res);
            }
            _ => {}
        }
    }

    // Generic protocol: invoke `[Symbol.iterator]()` then `.next()` loop!
    let a_iter = vm.roots.atoms.intern(&symbol_to_prop_key(SYM_ITERATOR));
    let iter_fn = get_prop_by_atom(vm, vm.root_at(saved), a_iter);
    if !iter_fn.is_object() {
        vm.pop_roots(saved);
        return Err(vm.make_type_error("Value is not iterable"));
    }
    let iter_obj = vm.call_value(iter_fn, vm.root_at(saved), &[])?;
    let iter_root = vm.push_root(iter_obj);
    let a_next = vm.roots.atoms.intern("next");
    let a_done = vm.roots.atoms.intern("done");
    let a_val = vm.roots.atoms.intern("value");
    let out_base = vm.roots.handles.len();
    let mut count = 0usize;
    for _ in 0..1_000_000 {
        let cur_iter = vm.root_at(iter_root);
        let next_fn = get_prop_by_atom(vm, cur_iter, a_next);
        let step = vm.call_value(next_fn, cur_iter, &[])?;
        let sr = vm.push_root(step);
        let done_v = get_prop_by_atom(vm, vm.root_at(sr), a_done);
        let is_done = unsafe { value_to_bool(vm.heap.cage_base(), done_v) };
        if is_done {
            vm.pop_roots(sr);
            break;
        }
        let val = get_prop_by_atom(vm, vm.root_at(sr), a_val);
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
    let mp = vm.roots.intrinsics.map_proto;
    let m = alloc_collection(vm, CellKind::Map, mp).map_err(|_| vm.make_range_error("Out of memory"))?;
    let saved = vm.push_root(Value::from_object(m));
    if let Some(&init) = args.first()
        && !init.is_undefined()
        && !init.is_null()
    {
        let items = collect_iterable(vm, init)?;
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
                    (get_prop_by_atom(vm, entry, a0), get_prop_by_atom(vm, entry, a1))
                }
            };
            let m_live = vm.root_at(saved).as_ptr().unwrap();
            map_set(vm, m_live, k, v, false).map_err(|_| vm.make_range_error("Out of memory"))?;
        }
    }
    let out = vm.root_at(saved);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_set_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let sp = vm.roots.intrinsics.set_proto;
    let s = alloc_collection(vm, CellKind::Set, sp).map_err(|_| vm.make_range_error("Out of memory"))?;
    let saved = vm.push_root(Value::from_object(s));
    if let Some(&init) = args.first()
        && !init.is_undefined()
        && !init.is_null()
    {
        let items = collect_iterable(vm, init)?;
        let base = vm.roots.handles.len();
        for &it in &items {
            vm.push_root(it);
        }
        for i in 0..items.len() {
            let item = vm.root_at(base + i);
            let s_live = vm.root_at(saved).as_ptr().unwrap();
            set_add(vm, s_live, item, false).map_err(|_| vm.make_range_error("Out of memory"))?;
        }
    }
    let out = vm.root_at(saved);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_weakmap_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let wp = vm.roots.intrinsics.weakmap_proto;
    let wm = alloc_collection(vm, CellKind::WeakMap, wp).map_err(|_| vm.make_range_error("Out of memory"))?;
    let saved = vm.push_root(Value::from_object(wm));
    if let Some(&init) = args.first()
        && !init.is_undefined()
        && !init.is_null()
    {
        let items = collect_iterable(vm, init)?;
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
                    (get_prop_by_atom(vm, entry, a0), get_prop_by_atom(vm, entry, a1))
                }
            };
            if !can_be_held_weakly(vm, k) {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Invalid value used as weak map key"));
            }
            let wm_live = vm.root_at(saved).as_ptr().unwrap();
            map_set(vm, wm_live, k, v, true).map_err(|_| vm.make_range_error("Out of memory"))?;
        }
    }
    let out = vm.root_at(saved);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_weakset_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let wp = vm.roots.intrinsics.weakset_proto;
    let ws = alloc_collection(vm, CellKind::WeakSet, wp).map_err(|_| vm.make_range_error("Out of memory"))?;
    let saved = vm.push_root(Value::from_object(ws));
    if let Some(&init) = args.first()
        && !init.is_undefined()
        && !init.is_null()
    {
        let items = collect_iterable(vm, init)?;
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
            let ws_live = vm.root_at(saved).as_ptr().unwrap();
            set_add(vm, ws_live, item, true).map_err(|_| vm.make_range_error("Out of memory"))?;
        }
    }
    let out = vm.root_at(saved);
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
            loop {
                let col = vm.root_at(saved).as_ptr().unwrap();
                let entries = unsafe { (*(vm.heap.ptr_to_raw(col) as *const CollectionCell)).entries };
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
            loop {
                let col = vm.root_at(saved).as_ptr().unwrap();
                let entries = unsafe { (*(vm.heap.ptr_to_raw(col) as *const CollectionCell)).entries };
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

// =============================================================================
// Proxy & Reflect (checked exclusively on slow paths; 0% overhead on normal PICs)
// =============================================================================

#[inline]
pub fn is_proxy(vm: &Vm, val: Value) -> bool {
    if let Some(p) = val.as_ptr()
        && val.is_object()
    {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
        return hdr.kind() == Some(CellKind::Proxy);
    }
    false
}

pub fn alloc_proxy(vm: &mut Vm, target: Value, handler: Value) -> Result<HeapPtr32, Value> {
    if !target.is_object() || !handler.is_object() {
        return Err(vm.make_type_error("Cannot create proxy with a non-object as target or handler"));
    }
    let saved = vm.push_root(target);
    vm.push_root(handler);
    let ptr = vm
        .alloc_gc(core::mem::size_of::<ProxyCell>())
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let t_live = vm.root_at(saved).as_ptr().unwrap();
    let h_live = vm.root_at(saved + 1).as_ptr().unwrap();
    vm.pop_roots(saved);
    unsafe {
        let cell = vm.heap.ptr_to_raw(ptr) as *mut ProxyCell;
        (*cell).header = CellHeader::new(CellKind::Proxy, 0, 0, 0);
        (*cell).target = t_live;
        (*cell).handler = h_live;
    }
    Ok(ptr)
}

fn proxy_parts(vm: &mut Vm, proxy_ptr: HeapPtr32) -> Result<(HeapPtr32, HeapPtr32), Value> {
    let (revoked, target, handler) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(proxy_ptr) as *const ProxyCell);
        (c.header.extra, c.target, c.handler)
    };
    if revoked != 0 || target.is_null() || handler.is_null() {
        return Err(vm.make_type_error("Cannot perform operation on a proxy that has been revoked"));
    }
    Ok((target, handler))
}

fn key_val_from_atom(vm: &mut Vm, atom: u32) -> Result<Value, Value> {
    let name = vm.roots.atoms.get_str(atom).to_string();
    if let Some(sym) = parse_symbol_prop_key(&name) {
        return Ok(Value::from_symbol(sym));
    }
    let p = vm.alloc_str(&name).map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_string(p))
}

pub fn proxy_get(vm: &mut Vm, proxy_ptr: HeapPtr32, atom: u32, receiver: Value) -> Result<Value, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let saved = vm.push_root(Value::from_object(target));
    vm.push_root(Value::from_object(handler));
    vm.push_root(receiver);
    let a_get = vm.roots.atoms.intern("get");
    let trap = get_prop_by_atom(vm, vm.root_at(saved + 1), a_get);
    if trap.is_undefined() || trap.is_null() {
        let t = vm.root_at(saved);
        vm.pop_roots(saved);
        return Ok(get_prop_by_atom(vm, t, atom));
    }
    let tr = vm.push_root(trap);
    let key_v = key_val_from_atom(vm, atom)?;
    let res = vm.call_value(
        vm.root_at(tr),
        vm.root_at(saved + 1),
        &[vm.root_at(saved), key_v, vm.root_at(saved + 2)],
    )?;
    vm.pop_roots(saved);
    Ok(res)
}

pub fn proxy_set(
    vm: &mut Vm,
    proxy_ptr: HeapPtr32,
    atom: u32,
    val: Value,
    receiver: Value,
) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let saved = vm.push_root(Value::from_object(target));
    vm.push_root(Value::from_object(handler));
    vm.push_root(val);
    vm.push_root(receiver);
    let a_set = vm.roots.atoms.intern("set");
    let trap = get_prop_by_atom(vm, vm.root_at(saved + 1), a_set);
    if trap.is_undefined() || trap.is_null() {
        let t = vm.root_at(saved);
        let v = vm.root_at(saved + 2);
        vm.pop_roots(saved);
        return match put_prop_with_ic(vm, t, atom, v, None) {
            Ok(()) => Ok(true),
            Err(e) => Err(e),
        };
    }
    let tr = vm.push_root(trap);
    let key_v = key_val_from_atom(vm, atom)?;
    let res = vm.call_value(
        vm.root_at(tr),
        vm.root_at(saved + 1),
        &[vm.root_at(saved), key_v, vm.root_at(saved + 2), vm.root_at(saved + 3)],
    )?;
    let ok = unsafe { value_to_bool(vm.heap.cage_base(), res) };
    // Enforce frozen invariant on target!
    let t_ptr = vm.root_at(saved).as_ptr().unwrap();
    if ok && is_object_frozen(vm, t_ptr) {
        let existing = get_prop_by_atom(vm, vm.root_at(saved), atom);
        if !same_value(vm, existing, vm.root_at(saved + 2)) {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("'set' on proxy: trap returned truish for non-writable frozen property"));
        }
    }
    vm.pop_roots(saved);
    Ok(ok)
}

pub fn proxy_has(vm: &mut Vm, proxy_ptr: HeapPtr32, atom: u32) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let saved = vm.push_root(Value::from_object(target));
    vm.push_root(Value::from_object(handler));
    let a_has = vm.roots.atoms.intern("has");
    let trap = get_prop_by_atom(vm, vm.root_at(saved + 1), a_has);
    if trap.is_undefined() || trap.is_null() {
        let t = vm.root_at(saved);
        vm.pop_roots(saved);
        return Ok(has_prop_by_atom(vm, t, atom));
    }
    let tr = vm.push_root(trap);
    let key_v = key_val_from_atom(vm, atom)?;
    let res = vm.call_value(vm.root_at(tr), vm.root_at(saved + 1), &[vm.root_at(saved), key_v])?;
    let ok = unsafe { value_to_bool(vm.heap.cage_base(), res) };
    vm.pop_roots(saved);
    Ok(ok)
}

pub fn proxy_delete(vm: &mut Vm, proxy_ptr: HeapPtr32, atom: u32) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let saved = vm.push_root(Value::from_object(target));
    vm.push_root(Value::from_object(handler));
    let a_del = vm.roots.atoms.intern("deleteProperty");
    let trap = get_prop_by_atom(vm, vm.root_at(saved + 1), a_del);
    if trap.is_undefined() || trap.is_null() {
        let t = vm.root_at(saved);
        vm.pop_roots(saved);
        return Ok(delete_prop_by_atom(vm, t, atom));
    }
    let tr = vm.push_root(trap);
    let key_v = key_val_from_atom(vm, atom)?;
    let res = vm.call_value(vm.root_at(tr), vm.root_at(saved + 1), &[vm.root_at(saved), key_v])?;
    let ok = unsafe { value_to_bool(vm.heap.cage_base(), res) };
    vm.pop_roots(saved);
    Ok(ok)
}

pub fn proxy_apply(vm: &mut Vm, proxy_ptr: HeapPtr32, this_arg: Value, args: &[Value]) -> Result<Value, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let saved = vm.push_root(Value::from_object(target));
    vm.push_root(Value::from_object(handler));
    vm.push_root(this_arg);
    let args_base = vm.roots.handles.len();
    for &a in args {
        vm.push_root(a);
    }
    let a_apply = vm.roots.atoms.intern("apply");
    let trap = get_prop_by_atom(vm, vm.root_at(saved + 1), a_apply);
    if trap.is_undefined() || trap.is_null() {
        let t = vm.root_at(saved);
        let th = vm.root_at(saved + 2);
        let live_args: Vec<Value> = (0..args.len()).map(|i| vm.root_at(args_base + i)).collect();
        vm.pop_roots(saved);
        return vm.call_value(t, th, &live_args);
    }
    let tr = vm.push_root(trap);
    let arr = alloc_array(vm, args.len(), ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let ar = vm.push_root(Value::from_object(arr));
    for i in 0..args.len() {
        array_push(vm, vm.root_at(ar).as_ptr().unwrap(), vm.root_at(args_base + i))
            .map_err(|_| vm.make_range_error("Out of memory"))?;
    }
    let res = vm.call_value(
        vm.root_at(tr),
        vm.root_at(saved + 1),
        &[vm.root_at(saved), vm.root_at(saved + 2), vm.root_at(ar)],
    )?;
    vm.pop_roots(saved);
    Ok(res)
}

pub fn builtin_proxy_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let t = args.first().copied().unwrap_or(Value::UNDEFINED);
    let h = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let p = alloc_proxy(vm, t, h)?;
    Ok(Value::from_object(p))
}

pub fn builtin_proxy_revocable(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let t = args.first().copied().unwrap_or(Value::UNDEFINED);
    let h = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let p = alloc_proxy(vm, t, h)?;
    let saved = vm.push_root(Value::from_object(p));
    let cb_id = vm.register_bound_callback(BoundCallback::ProxyRevoke { proxy: p });
    let rev_fn = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "revoke", cb_id)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let rr = vm.push_root(Value::from_object(rev_fn));
    let op = vm.roots.intrinsics.object_proto;
    let obj = alloc_object_with_proto(vm, op, 2).map_err(|_| vm.make_range_error("Out of memory"))?;
    let or = vm.push_root(Value::from_object(obj));
    let a_p = vm.roots.atoms.intern("proxy");
    let a_r = vm.roots.atoms.intern("revoke");
    put_own_prop_unchecked(vm, vm.root_at(or).as_ptr().unwrap(), a_p, vm.root_at(saved))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(or).as_ptr().unwrap(), a_r, vm.root_at(rr))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let out = vm.root_at(or);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn prop_key_to_atom(vm: &mut Vm, key: Value) -> u32 {
    if let Some(sym) = key.as_symbol() {
        return vm.roots.atoms.intern(&symbol_to_prop_key(sym));
    }
    if key.is_string() {
        let (raw, is_two_byte, _, _) =
            unsafe { crate::string::string_parts(vm.heap.cage_base(), key.as_ptr().unwrap()) };
        if !is_two_byte && crate::string::is_all_ascii(raw) {
            let s = unsafe { core::str::from_utf8_unchecked(raw) };
            return vm.roots.atoms.intern(s);
        }
    }
    let s = vm.format_value(key);
    vm.roots.atoms.intern(&s)
}

/// Builtin `Reflect.*` dispatch.
pub fn builtin_reflect(vm: &mut Vm, op: u8, args: &[Value]) -> Result<Value, Value> {
    let target = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !target.is_object() {
        return Err(vm.make_type_error("Reflect target must be an object"));
    }
    let key = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match op {
        0 => {
            // Reflect.get(target, prop, receiver?)
            let atom = prop_key_to_atom(vm, key);
            if is_proxy(vm, target) {
                let recv = args.get(2).copied().unwrap_or(target);
                return proxy_get(vm, target.as_ptr().unwrap(), atom, recv);
            }
            Ok(get_prop_by_atom(vm, target, atom))
        }
        1 => {
            // Reflect.set(target, prop, value, receiver?)
            let val = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            let atom = prop_key_to_atom(vm, key);
            if is_proxy(vm, target) {
                let recv = args.get(3).copied().unwrap_or(target);
                return Ok(Value::from_bool(proxy_set(vm, target.as_ptr().unwrap(), atom, val, recv)?));
            }
            Ok(Value::from_bool(put_prop_with_ic(vm, target, atom, val, None).is_ok()))
        }
        2 => {
            // Reflect.has(target, prop)
            let atom = prop_key_to_atom(vm, key);
            if is_proxy(vm, target) {
                return Ok(Value::from_bool(proxy_has(vm, target.as_ptr().unwrap(), atom)?));
            }
            Ok(Value::from_bool(has_prop_by_atom(vm, target, atom)))
        }
        3 => {
            // Reflect.deleteProperty(target, prop)
            let atom = prop_key_to_atom(vm, key);
            if is_proxy(vm, target) {
                return Ok(Value::from_bool(proxy_delete(vm, target.as_ptr().unwrap(), atom)?));
            }
            Ok(Value::from_bool(delete_prop_by_atom(vm, target, atom)))
        }
        4 => {
            // Reflect.apply(target, thisArg, argList)
            let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let list = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            let call_args = if list.is_undefined() || list.is_null() {
                Vec::new()
            } else {
                collect_iterable(vm, list)?
            };
            vm.call_value(target, this_arg, &call_args)
        }
        5 => {
            // Reflect.getPrototypeOf(target)
            let p = prototype_of(vm, target);
            Ok(if p.is_null() {
                Value::NULL
            } else {
                Value::from_object(p)
            })
        }
        6 => {
            // Reflect.ownKeys(target) — own string keys + own symbol keys (NEVER private `\0#priv_`!)
            let saved = vm.push_root(target);
            let ptr = target.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            let arr = alloc_array(vm, 4, ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let ar = vm.push_root(Value::from_object(arr));
            if hdr.kind() == Some(CellKind::Object) {
                let props = vm.shapes.own_keys_in_order(hdr.extra);
                for (atom, _) in props {
                    let name = vm.roots.atoms.get_str(atom).to_string();
                    if name.starts_with(PRIVATE_KEY_PREFIX) {
                        continue;
                    }
                    let kv = if let Some(sym) = parse_symbol_prop_key(&name) {
                        Value::from_symbol(sym)
                    } else {
                        let sp = vm.alloc_str(&name).map_err(|_| vm.make_range_error("Out of memory"))?;
                        Value::from_string(sp)
                    };
                    array_push(vm, vm.root_at(ar).as_ptr().unwrap(), kv)
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                }
            }
            let _ = read_own_slot;
            let out = vm.root_at(ar);
            vm.pop_roots(saved);
            Ok(out)
        }
        _ => Ok(Value::UNDEFINED),
    }
}
