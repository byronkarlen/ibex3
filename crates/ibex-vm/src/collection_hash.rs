//! Open-addressed SMI hash index for `Map` and `Set` (`CollectionCell::hash_table`).
//!
//! Preserves exact ES2024 insertion order in `CollectionCell::entries` while accelerating
//! `get` / `set` / `has` / `add` / `delete` from O(N) linear scan to O(1) for all
//! primitive keys (strings, numbers, booleans, symbols, null, undefined, BigInts).

use crate::bigint::read_bigint;
use crate::collections::same_value_zero;
use crate::string::{fnv1a_bytes, string_parts};
use crate::vm::Vm;
use ibex_heap::{
    CellHeader, CellKind, CollectionCell, OutOfMemory, SmallValueArrayCell, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

const BUCKET_EMPTY: SmallValue = SmallValue::EMPTY;
const BUCKET_TOMBSTONE: SmallValue = SmallValue((((-1i32) as u32) << 3) | 4); // SmallValue::from_smi(-1)
const HASH_ENABLE_THRESHOLD: u32 = 4;

#[inline(always)]
fn mix32(mut x: u32) -> u32 {
    x ^= x >> 16;
    x = x.wrapping_mul(0x7feb_352d);
    x ^= x >> 15;
    x = x.wrapping_mul(0x846c_a68b);
    x ^= x >> 16;
    x
}

/// Deterministic content hash consistent with `SameValueZero` across 1-byte/2-byte strings,
/// `-0.0`/`+0.0`/`NaN`, and `PTAG_OBJECT` addresses (guarded by `CollectionCell::pad == proto_epoch`).
///
/// @ref LLP 0007.016#22-epoch-stamped-object-key-hashing-for-mapsetweakmap-collection_hashrs-collectionsrs-dispatch_fast_extrac-jsonrs — epoch-stamped object-key hashing
#[inline]
pub fn hash_collection_key(vm: &Vm, key: Value) -> Option<u32> {
    if key.is_string() {
        let ptr = key.as_ptr().unwrap();
        let (raw, is_two_byte, _, cached_hash) = unsafe { string_parts(&vm.heap, ptr) };
        if !is_two_byte {
            let h = if cached_hash != 0 {
                cached_hash
            } else {
                fnv1a_bytes(raw)
            };
            return Some(h);
        }
        // Per-UTF-16-code-unit FNV-1a: identical to 1-byte fnv1a_bytes for all Latin-1 strings!
        let mut h: u32 = 0x811c_9dc5;
        for chunk in raw.as_chunks::<2>().0 {
            let u = u16::from_le_bytes(*chunk);
            h ^= u as u32;
            h = h.wrapping_mul(0x0100_0193);
        }
        return Some(h);
    }
    if let Some(n) = key.as_f64() {
        let bits = if n == 0.0 {
            0u64
        } else if n.is_nan() {
            0x7ff8_0000_0000_0000
        } else {
            n.to_bits()
        };
        return Some(mix32((bits ^ (bits >> 32)) as u32));
    }
    if key.is_object() {
        return Some(mix32(key.as_ptr().unwrap().raw() >> 3));
    }
    if key.is_bigint() {
        let bi = read_bigint(vm, key.as_ptr().unwrap());
        let mut h: u32 = if bi.neg { 0x9e37_79b9 } else { 0x811c_9dc5 };
        for &limb in &bi.limbs {
            h ^= limb;
            h = h.wrapping_mul(0x0100_0193);
        }
        return Some(h);
    }
    let raw = key.raw();
    Some(mix32((raw ^ (raw >> 32)) as u32))
}

/// Probe `CollectionCell::hash_table` for `key`.
/// Returns `Some(Ok(entry_idx))` if found, `Some(Err(bucket_idx))` if absent (with the
/// insertion bucket), or `None` if no hash table is active (or key is an object).
#[inline]
pub fn hash_probe(
    vm: &Vm,
    col_ptr: HeapPtr32,
    key: Value,
) -> Option<Result<usize, usize>> {
    let (entries, ht, aux, pad) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        (c.entries, c.hash_table, c.header.aux(), c.pad)
    };
    if aux != 0 || ht.is_null() || entries.is_null() || (pad != 0 && pad != vm.shapes.proto_epoch) {
        return None;
    }
    let hash = hash_collection_key(vm, key)?;
    let ht_raw = vm.heap.ptr_to_raw(ht);
    let cap = unsafe { (*(ht_raw as *const SmallValueArrayCell)).len as usize };
    if cap == 0 {
        return None;
    }
    let mask = cap - 1;
    let buckets = unsafe {
        core::slice::from_raw_parts(
            ht_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
            cap,
        )
    };
    let ent_raw = vm.heap.ptr_to_raw(entries);
    let ent_len = unsafe { (*(ent_raw as *const SmallValueArrayCell)).len as usize };
    let ent_slots = unsafe {
        core::slice::from_raw_parts(
            ent_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
            ent_len,
        )
    };

    let mut pos = (hash as usize) & mask;
    let mut first_tombstone: Option<usize> = None;
    for _ in 0..cap {
        let b = buckets[pos];
        if b == BUCKET_EMPTY {
            return Some(Err(first_tombstone.unwrap_or(pos)));
        }
        if b == BUCKET_TOMBSTONE {
            if first_tombstone.is_none() {
                first_tombstone = Some(pos);
            }
        } else {
            let stride = unsafe {
                if matches!(
                    (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell))
                        .header
                        .kind(),
                    Some(ibex_heap::CellKind::Map | ibex_heap::CellKind::WeakMap)
                ) {
                    2usize
                } else {
                    1usize
                }
            };
            let idx = (b.0 as i32 >> 3) as usize;
            if idx + stride <= ent_len && (stride == 1 || (idx & 1) == 0) {
                let sv_k = ent_slots[idx];
                if sv_k != SmallValue::EMPTY
                    && same_value_zero(vm, vm.unpack_small_value(sv_k), key)
                {
                    return Some(Ok(idx));
                }
            }
        }
        pos = (pos + 1) & mask;
    }
    Some(Err(first_tombstone.unwrap_or(0)))
}

/// Mark a collection as containing an object key and disable its hash table.
#[inline]
pub fn disable_hash_table(vm: &mut Vm, col_ptr: HeapPtr32) {
    unsafe {
        let c = vm.heap.ptr_to_raw(col_ptr) as *mut CollectionCell;
        let kind = (*c).header.kind().unwrap();
        let flags = (*c).header.flags();
        let extra = (*c).header.extra;
        (*c).header = CellHeader::new(kind, flags, 1, extra);
        (*c).hash_table = HeapPtr32::NULL;
    }
}

/// Delete a bucket in `hash_table` by marking it as a tombstone (`BUCKET_TOMBSTONE`).
#[inline]
pub fn hash_delete_key(vm: &mut Vm, col_ptr: HeapPtr32, key: Value) -> Option<usize> {
    let (entries, ht, aux, pad) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        (c.entries, c.hash_table, c.header.aux(), c.pad)
    };
    if aux != 0 || ht.is_null() || entries.is_null() || (pad != 0 && pad != vm.shapes.proto_epoch) {
        return None;
    }
    let hash = hash_collection_key(vm, key)?;
    let ht_raw = vm.heap.ptr_to_raw(ht);
    let cap = unsafe { (*(ht_raw as *const SmallValueArrayCell)).len as usize };
    if cap == 0 {
        return None;
    }
    let mask = cap - 1;
    let buckets = unsafe {
        core::slice::from_raw_parts_mut(
            ht_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            cap,
        )
    };
    let ent_raw = vm.heap.ptr_to_raw(entries);
    let ent_len = unsafe { (*(ent_raw as *const SmallValueArrayCell)).len as usize };
    let ent_slots = unsafe {
        core::slice::from_raw_parts(
            ent_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
            ent_len,
        )
    };

    let mut pos = (hash as usize) & mask;
    for _ in 0..cap {
        let b = buckets[pos];
        if b == BUCKET_EMPTY {
            return None;
        }
        if b != BUCKET_TOMBSTONE {
            let stride = unsafe {
                if matches!(
                    (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell))
                        .header
                        .kind(),
                    Some(ibex_heap::CellKind::Map | ibex_heap::CellKind::WeakMap)
                ) {
                    2usize
                } else {
                    1usize
                }
            };
            let idx = (b.0 as i32 >> 3) as usize;
            if idx + stride <= ent_len && (stride == 1 || (idx & 1) == 0) {
                let sv_k = ent_slots[idx];
                if sv_k != SmallValue::EMPTY
                    && same_value_zero(vm, vm.unpack_small_value(sv_k), key)
                {
                    buckets[pos] = BUCKET_TOMBSTONE;
                    return Some(idx);
                }
            }
        }
        pos = (pos + 1) & mask;
    }
    None
}

/// O(1) hashed `Map.prototype.get` fast path; returns `Some(val_opt)` if hash table handled it.
#[inline]
pub fn try_hashed_map_get(vm: &Vm, col_ptr: HeapPtr32, key: Value) -> Option<Option<Value>> {
    match hash_probe(vm, col_ptr, key)? {
        Ok(idx) => {
            let entries = unsafe { (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell)).entries };
            let sv_v = unsafe {
                *(vm.heap.ptr_to_raw(entries).add(core::mem::size_of::<SmallValueArrayCell>())
                    as *const SmallValue)
                    .add(idx + 1)
            };
            Some(Some(vm.unpack_small_value(sv_v)))
        }
        Err(_) => Some(None),
    }
}

/// Try O(1) hashed delete on a `Map` (`stride = 2`) or `Set` (`stride = 1`).
/// Returns `Some(deleted)` if handled by the hash table, or `None` to fall back to linear scan.
pub fn try_hashed_delete(vm: &mut Vm, col_ptr: HeapPtr32, key: Value, stride: usize) -> Option<bool> {
    let (ht_active, stale) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        let active = c.header.aux() == 0 && !c.hash_table.is_null();
        let st = c.pad != 0 && c.pad != vm.shapes.proto_epoch;
        (active, st)
    };
    if stale {
        unsafe {
            let c = vm.heap.ptr_to_raw(col_ptr) as *mut CollectionCell;
            (*c).hash_table = HeapPtr32::NULL;
            (*c).pad = 0;
        }
        return None;
    }
    if !ht_active {
        return None;
    }
    let Some(idx) = hash_delete_key(vm, col_ptr, key) else {
        return Some(false);
    };
    let entries = unsafe { (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell)).entries };
    unsafe {
        let slots = vm
            .heap
            .ptr_to_raw(entries)
            .add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
        *slots.add(idx) = SmallValue::EMPTY;
        if stride == 2 {
            *slots.add(idx + 1) = SmallValue::EMPTY;
        }
        let c = vm.heap.ptr_to_raw(col_ptr) as *mut CollectionCell;
        (*c).header.extra = (*c).header.extra.saturating_sub(1);
    }
    Some(true)
}

/// Insert `entry_idx` for `key` into `col_ptr`'s hash table, lazily building or growing
/// the table when `live_count >= HASH_ENABLE_THRESHOLD`.
pub fn hash_insert_after_append(
    vm: &mut Vm,
    col_ptr: HeapPtr32,
    key: Value,
    entry_idx: usize,
    stride: usize,
) -> Result<(), OutOfMemory> {
    let (aux, live_count, ht, pad) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        (c.header.aux(), c.header.extra, c.hash_table, c.pad)
    };
    if aux != 0 {
        return Ok(());
    }
    if pad != 0 && pad != vm.shapes.proto_epoch {
        unsafe {
            let c = vm.heap.ptr_to_raw(col_ptr) as *mut CollectionCell;
            (*c).hash_table = HeapPtr32::NULL;
            (*c).pad = 0;
        }
        if live_count < HASH_ENABLE_THRESHOLD {
            return Ok(());
        }
        let target_cap = ((live_count as usize) * 2).next_power_of_two().max(16) as u32;
        return rebuild_hash_table(vm, col_ptr, target_cap, stride);
    }
    let Some(hash) = hash_collection_key(vm, key) else {
        disable_hash_table(vm, col_ptr);
        return Ok(());
    };
    if ht.is_null() {
        if live_count < HASH_ENABLE_THRESHOLD {
            return Ok(());
        }
        let target_cap = ((live_count as usize) * 2).next_power_of_two().max(16) as u32;
        return rebuild_hash_table(vm, col_ptr, target_cap, stride);
    }

    let (cap, used) = unsafe {
        let hta = &*(vm.heap.ptr_to_raw(ht) as *const SmallValueArrayCell);
        (hta.len, hta.pad)
    };
    if (used as usize + 1) * 4 >= (cap as usize) * 3 {
        let target_cap = ((live_count as usize) * 2).next_power_of_two().max(cap as usize * 2).max(16) as u32;
        return rebuild_hash_table(vm, col_ptr, target_cap, stride);
    }

    // Fast in-place insert into existing table (no allocation!).
    let mask = (cap as usize) - 1;
    let ht_raw = vm.heap.ptr_to_raw(ht);
    let buckets = unsafe {
        core::slice::from_raw_parts_mut(
            ht_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            cap as usize,
        )
    };
    let mut pos = (hash as usize) & mask;
    for _ in 0..(cap as usize) {
        let b = buckets[pos];
        if b == BUCKET_EMPTY || b == BUCKET_TOMBSTONE {
            buckets[pos] = SmallValue::from_smi(entry_idx as i32).unwrap();
            if b == BUCKET_EMPTY {
                unsafe {
                    (*(ht_raw as *mut SmallValueArrayCell)).pad = used + 1;
                }
            }
            if key.is_object() {
                if let Some(p) = key.as_ptr()
                    && vm.heap.is_nursery(p)
                {
                    vm.has_nursery_pic_holders.set(true);
                }
                unsafe {
                    (*(vm.heap.ptr_to_raw(col_ptr) as *mut CollectionCell)).pad =
                        vm.shapes.proto_epoch;
                }
            }
            return Ok(());
        }
        pos = (pos + 1) & mask;
    }
    let target_cap = (cap * 2).max(16);
    rebuild_hash_table(vm, col_ptr, target_cap, stride)
}

/// Rebuild a stale post-GC object-key hash table on demand before `Map`/`WeakMap` `get`/`has`.
#[inline]
pub fn map_get_refresh(vm: &mut Vm, col_ptr: HeapPtr32, key: Value) -> Option<Value> {
    let (live_count, pad, ht_null) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        (c.header.extra, c.pad, c.hash_table.is_null())
    };
    if (pad != 0 && pad != vm.shapes.proto_epoch) || (ht_null && live_count >= HASH_ENABLE_THRESHOLD)
    {
        let (col_live, key_live) = refresh_table_rooted(vm, col_ptr, key, 2);
        return crate::collections::map_get(vm, col_live, key_live);
    }
    crate::collections::map_get(vm, col_ptr, key)
}

/// Rebuild a stale post-GC object-key hash table on demand before `Set` `has`.
#[inline]
pub fn set_has_refresh(vm: &mut Vm, col_ptr: HeapPtr32, key: Value) -> bool {
    let (live_count, pad, ht_null) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        (c.header.extra, c.pad, c.hash_table.is_null())
    };
    if (pad != 0 && pad != vm.shapes.proto_epoch) || (ht_null && live_count >= HASH_ENABLE_THRESHOLD)
    {
        let (col_live, key_live) = refresh_table_rooted(vm, col_ptr, key, 1);
        return crate::collections::set_has(vm, col_live, key_live);
    }
    crate::collections::set_has(vm, col_ptr, key)
}

#[cold]
fn refresh_table_rooted(
    vm: &mut Vm,
    col_ptr: HeapPtr32,
    key: Value,
    stride: usize,
) -> (HeapPtr32, Value) {
    let live_count = unsafe {
        let c = vm.heap.ptr_to_raw(col_ptr) as *mut CollectionCell;
        if (*c).pad != 0 && (*c).pad != vm.shapes.proto_epoch {
            (*c).hash_table = HeapPtr32::NULL;
            (*c).pad = 0;
        }
        if (*c).header.aux() != 0 || (*c).entries.is_null() {
            return (col_ptr, key);
        }
        (*c).header.extra
    };
    if live_count < HASH_ENABLE_THRESHOLD {
        return (col_ptr, key);
    }
    let mut scope = vm.root_scope();
    let h_col = scope.root(Value::from_object(col_ptr));
    let h_key = scope.root(key);
    let target_cap = ((live_count as usize) * 2).next_power_of_two().max(16) as u32;
    let _ = rebuild_hash_table(scope.vm(), col_ptr, target_cap, stride);
    (scope.get_ptr(h_col), scope.get(h_key))
}

fn rebuild_hash_table(
    vm: &mut Vm,
    col_ptr: HeapPtr32,
    cap: u32,
    stride: usize,
) -> Result<(), OutOfMemory> {
    debug_assert!(cap.is_power_of_two());
    let mut scope = vm.root_scope();
    let h_col = scope.root(Value::from_object(col_ptr));
    let new_ht = scope.vm().alloc_gc(sv_array_size(cap))?;
    let col_live = scope.get_ptr(h_col);
    let vm = scope.vm();

    let entries = unsafe { (*(vm.heap.ptr_to_raw(col_live) as *const CollectionCell)).entries };
    let ent_raw = vm.heap.ptr_to_raw(entries);
    let ent_len = unsafe { (*(ent_raw as *const SmallValueArrayCell)).len as usize };

    let ht_raw = vm.heap.ptr_to_raw(new_ht);
    unsafe {
        let hta = ht_raw as *mut SmallValueArrayCell;
        (*hta).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, cap);
        (*hta).len = cap;
        (*hta).pad = 0;
        let buckets = core::slice::from_raw_parts_mut(
            ht_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            cap as usize,
        );
        buckets.fill(BUCKET_EMPTY);
    }

    let mask = (cap as usize) - 1;
    let mut used = 0u32;
    let mut has_obj_key = false;
    let mut i = 0usize;
    while i + stride <= ent_len {
        let sv_k = unsafe {
            *(ent_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue).add(i)
        };
        if sv_k != SmallValue::EMPTY {
            let k = vm.unpack_small_value(sv_k);
            if k.is_object() {
                has_obj_key = true;
                if let Some(p) = k.as_ptr()
                    && vm.heap.is_nursery(p)
                {
                    vm.has_nursery_pic_holders.set(true);
                }
            }
            let Some(h) = hash_collection_key(vm, k) else {
                disable_hash_table(vm, col_live);
                return Ok(());
            };
            let buckets = unsafe {
                core::slice::from_raw_parts_mut(
                    ht_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                    cap as usize,
                )
            };
            let mut pos = (h as usize) & mask;
            while buckets[pos] != BUCKET_EMPTY {
                pos = (pos + 1) & mask;
            }
            buckets[pos] = SmallValue::from_smi(i as i32).unwrap();
            used += 1;
        }
        i += stride;
    }

    let stamp = if has_obj_key { vm.shapes.proto_epoch } else { 0 };
    unsafe {
        (*(ht_raw as *mut SmallValueArrayCell)).pad = used;
        let c = vm.heap.ptr_to_raw(col_live) as *mut CollectionCell;
        (*c).hash_table = new_ht;
        (*c).pad = stamp;
    }
    vm.heap.write_barrier_ptr(col_live, new_ht);
    Ok(())
}

#[cfg(test)]
mod wave14_tests {
    use crate::{Vm, VmConfig};
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_value::Value;

    fn eval(src: &str, gc_stress: bool) -> Value {
        let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
        let cfg = VmConfig { lockdown: false, ..VmConfig::default() };
        let mut vm = Vm::new(cfg).expect("vm");
        if gc_stress {
            vm.heap.gc_stress = true;
            vm.state.gc_stress = 1;
        }
        vm.run_module(ibc).expect("eval");
        let a = vm.roots.atoms.intern("__out");
        let g = Value::from_object(vm.roots.intrinsics.global_obj);
        crate::object::get_prop_by_atom(&mut vm, g, a)
    }

    #[test]
    fn wave14_object_key_collections_survive_minor_and_major_gc() {
        let src = r#"
            const m = new Map();
            const s = new Set();
            const wm = new WeakMap();
            const keys = [];
            for (let i = 0; i < 40; i++) {
                const k = { id: i };
                keys.push(k);
                m.set(k, i * 10);
                s.add(k);
                wm.set(k, i * 100);
            }
            m.set("str", 999);
            // Force allocations to trigger minor/major GCs while reading & mutating.
            let junk = [];
            for (let i = 0; i < 400; i++) junk.push({ a: i, b: "x" + i });
            let sum = 0;
            for (let i = 0; i < keys.length; i++) {
                if (!m.has(keys[i]) || !s.has(keys[i]) || !wm.has(keys[i])) throw new Error("missing " + i);
                sum += m.get(keys[i]) + wm.get(keys[i]);
            }
            if (m.get("str") !== 999) throw new Error("str key lost");
            if (!m.delete(keys[5]) || m.has(keys[5])) throw new Error("map delete failed");
            if (!s.delete(keys[5]) || s.has(keys[5])) throw new Error("set delete failed");
            // Update existing WeakMap key after GC
            wm.set(keys[0], 777);
            if (wm.get(keys[0]) !== 777) throw new Error("wm update failed");
            globalThis.__out = sum + wm.get(keys[0]);
        "#;
        let expected = (0..40).map(|i| i * 110).sum::<i32>() + 777;
        assert_eq!(eval(src, false).as_f64(), Some(expected as f64));
        assert_eq!(eval(src, true).as_f64(), Some(expected as f64));
    }

    #[test]
    fn wave14_object_assign_slice_shift_dict_byval_and_reflect_get_soundness() {
        let src = r#"
            // 1. Destructuring .length
            const arrLen = [1, 2, 3, 4, 5];
            const { length: dl } = arrLen;
            if (dl !== 5) throw new Error("destr length");

            // 2. Object.assign empty, non-empty, self, and frozen
            let total = 0;
            for (let i = 0; i < 20; i++) {
                const dst = { a: 1, b: 2 };
                const src = { b: i, c: i + 1 };
                Object.assign(dst, src);
                Object.assign(dst, dst);
                Object.assign(dst, {});
                total += dst.a + dst.b + dst.c;
            }
            let threwFrozen = false;
            try { Object.assign(Object.freeze({ a: 1 }), { a: 2 }); } catch (e) { threwFrozen = true; }
            if (!threwFrozen) throw new Error("frozen assign must throw");

            // 3. Array.prototype.slice & shift (small <=64, large >64, species/constructor mutation, holes)
            const a1 = [10, 20, 30, 40];
            const sl1 = a1.slice(1, -1);
            if (sl1.length !== 2 || sl1[0] !== 20 || sl1[1] !== 30) throw new Error("slice small");
            if (a1.shift() !== 10 || a1.length !== 3 || a1[0] !== 20) throw new Error("shift small");
            const big = [];
            for (let i = 0; i < 100; i++) big.push(i);
            const bigSl = big.slice(10, 90);
            if (bigSl.length !== 80 || bigSl[0] !== 10 || bigSl[79] !== 89) throw new Error("slice big");
            if (big.shift() !== 0 || big.length !== 99 || big[0] !== 1) throw new Error("shift big");
            // Species mutation invalidation
            class Sub extends Array {}
            const origCtor = Array.prototype.constructor;
            Array.prototype.constructor = Sub;
            const subSl = [1, 2, 3].slice(0, 2);
            Array.prototype.constructor = origCtor;
            if (!(subSl instanceof Sub)) throw new Error("slice constructor species");

            // 4. Dict-shape by_val_get/put + defineProperty read-only invalidation + Reflect.get
            const dict = {};
            for (let i = 0; i < 40; i++) dict["k" + i] = i;
            for (let i = 0; i < 40; i++) dict["k" + i] = dict["k" + i] + 1;
            if (dict["k0"] !== 1 || dict["k39"] !== 40) throw new Error("dict rw");
            Object.defineProperty(dict, "k5", { writable: false });
            let threwRo = false;
            try { "use strict"; dict["k5"] = 999; } catch (e) { threwRo = true; }
            if (!threwRo || dict["k5"] !== 6) throw new Error("dict ro must throw");
            delete dict["k7"];
            if (dict["k7"] !== undefined) throw new Error("dict delete");

            const proto = { p: 42, get g() { return this.x + 1; } };
            const obj = Object.create(proto);
            obj.x = 10;
            const recv = { x: 99 };
            if (Reflect.get(obj, "x", recv) !== 10) throw new Error("reflect own");
            if (Reflect.get(obj, "p", recv) !== 42) throw new Error("reflect proto");
            if (Reflect.get(obj, "g", recv) !== 100) throw new Error("reflect getter recv");
            if (Reflect.get(obj, "missing", recv) !== undefined) throw new Error("reflect absent");
            globalThis.__out = total;
        "#;
        let expected = (0..20).map(|i| 1 + i + (i + 1)).sum::<i32>();
        assert_eq!(eval(src, false).as_f64(), Some(expected as f64));
        assert_eq!(eval(src, true).as_f64(), Some(expected as f64));
    }
}
