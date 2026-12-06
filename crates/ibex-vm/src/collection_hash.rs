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

/// Deterministic content hash consistent with `SameValueZero` across 1-byte/2-byte strings
/// and `-0.0`/`+0.0`/`NaN`. Returns `None` for object keys (which move across compacting GCs).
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
        return None;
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
    let (entries, ht, aux) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        (c.entries, c.hash_table, c.header.aux())
    };
    if aux != 0 || ht.is_null() || entries.is_null() {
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
                if (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell)).header.kind()
                    == Some(ibex_heap::CellKind::Map)
                {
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
    let (entries, ht, aux) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        (c.entries, c.hash_table, c.header.aux())
    };
    if aux != 0 || ht.is_null() || entries.is_null() {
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
                if (*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell)).header.kind()
                    == Some(ibex_heap::CellKind::Map)
                {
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
    let ht_active = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        c.header.aux() == 0 && !c.hash_table.is_null()
    };
    if !ht_active || key.is_object() {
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
    let (aux, live_count, ht) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(col_ptr) as *const CollectionCell);
        (c.header.aux(), c.header.extra, c.hash_table)
    };
    if aux != 0 {
        return Ok(());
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
            return Ok(());
        }
        pos = (pos + 1) & mask;
    }
    let target_cap = (cap * 2).max(16);
    rebuild_hash_table(vm, col_ptr, target_cap, stride)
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
    let mut i = 0usize;
    while i + stride <= ent_len {
        let sv_k = unsafe {
            *(ent_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue).add(i)
        };
        if sv_k != SmallValue::EMPTY {
            let k = vm.unpack_small_value(sv_k);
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

    unsafe {
        (*(ht_raw as *mut SmallValueArrayCell)).pad = used;
        (*(vm.heap.ptr_to_raw(col_live) as *mut CollectionCell)).hash_table = new_ht;
    }
    vm.heap.write_barrier_ptr(col_live, new_ht);
    Ok(())
}
