//! Unified GC-resilient property, keyed-access, and `.length` caches (`LLP 0020.000`).
//!
//! Kept in a dedicated feature module to keep `vm.rs`, `slow.rs`, and `object.rs` well under
//! the 1,500-line cap while keeping all cache indexing in lockstep with `dispatch_ic.c`.
//!
//! @ref LLP 0020.000#2-settled-design-post-5-seat-panel — unified 2-way IC caches & minor-GC survival

use crate::abi::{
    AssignTransEntry, ByValEntry, DISPATCH_OOM, InstanceOfEntry, MegaGetEntry, ObjLenEntry,
    PIC_ABSENT, PIC_ADD_INLINE, PIC_ADD_OVERFLOW, PIC_DATAVIEW_BYTE_LEN, PIC_DICT_ABSENT,
    PIC_DICT_INLINE, PIC_DICT_OVERFLOW, PIC_FN_NAME, PIC_OWN_GETTER, PIC_OWN_INLINE,
    PIC_OWN_OVERFLOW, PIC_PROTO_GETTER, PIC_PROTO_INLINE, PIC_PROTO_OVERFLOW, Pic4, PicEntry,
    ShapeAssignEntry, ShapeKeysEntry, SymValEntry, VmState,
};
use crate::shape::{PROP_ACCESSOR, PROP_DEFAULT, PROP_WRITABLE};
use crate::string::{fnv1a_bytes, string_parts};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ObjectCell, TEMPLATE_END};
use ibex_value::{HeapPtr32, Value};

pub const BY_VAL_GET_SETS: usize = 1024;
pub const BY_VAL_GET_LEN: usize = BY_VAL_GET_SETS * 2;
pub const BY_VAL_PUT_SETS: usize = 512;
pub const BY_VAL_PUT_LEN: usize = BY_VAL_PUT_SETS * 2;
pub const SYM_VAL_GET_SETS: usize = 512;
pub const SYM_VAL_GET_LEN: usize = SYM_VAL_GET_SETS * 2;
pub const SYM_VAL_PUT_SETS: usize = 256;
pub const SYM_VAL_PUT_LEN: usize = SYM_VAL_PUT_SETS * 2;
pub const SHAPE_KEYS_CACHE_LEN: usize = 256;
pub const SHAPE_ASSIGN_CACHE_LEN: usize = 256;
pub const OBJ_REST_CACHE_LEN: usize = 64;
pub const ASSIGN_TRANS_CACHE_LEN: usize = 64;
pub const INSTANCEOF_CACHE_LEN: usize = 16;
pub const MEGA_GET_SETS: usize = 2048;
pub const MEGA_GET_LEN: usize = MEGA_GET_SETS * 2;
pub const MEGA_PUT_SETS: usize = 1024;
pub const MEGA_PUT_LEN: usize = MEGA_PUT_SETS * 2;
pub const OBJ_LEN_CACHE_LEN: usize = 256;

/// Shape-transition cache entry for `BuiltinId::ObjectRest` (`LLP 0021.002`).
#[derive(Copy, Clone, Debug, Default)]
pub struct ObjRestCacheEntry {
    pub src_shape: u32,
    pub dst_shape: u32,
    pub excl_len: u8,
    pub kept_len: u8,
    pub max_kept_slot: u16,
    pub excl_atoms: [u32; 4],
    pub kept_slots: [u16; 24],
}

/// Consolidated Wave 4 (`LLP 0021`) heap-pointer-free ephemeral cache bank owned by `Vm`.
pub struct Wave4Caches {
    pub sym_val_get: [SymValEntry; SYM_VAL_GET_LEN],
    pub sym_val_put: [SymValEntry; SYM_VAL_PUT_LEN],
    pub shape_keys_cache: [ShapeKeysEntry; SHAPE_KEYS_CACHE_LEN],
    pub shape_assign_cache: [ShapeAssignEntry; SHAPE_ASSIGN_CACHE_LEN],
    pub assign_trans_cache: [AssignTransEntry; ASSIGN_TRANS_CACHE_LEN],
    pub instanceof_cache: [InstanceOfEntry; INSTANCEOF_CACHE_LEN],
    pub object_rest_cache: [ObjRestCacheEntry; OBJ_REST_CACHE_LEN],
}

impl Default for Wave4Caches {
    fn default() -> Self {
        Self {
            sym_val_get: [SymValEntry::default(); SYM_VAL_GET_LEN],
            sym_val_put: [SymValEntry::default(); SYM_VAL_PUT_LEN],
            shape_keys_cache: [ShapeKeysEntry::default(); SHAPE_KEYS_CACHE_LEN],
            shape_assign_cache: [ShapeAssignEntry::default(); SHAPE_ASSIGN_CACHE_LEN],
            assign_trans_cache: [AssignTransEntry::default(); ASSIGN_TRANS_CACHE_LEN],
            instanceof_cache: [InstanceOfEntry::default(); INSTANCEOF_CACHE_LEN],
            object_rest_cache: [ObjRestCacheEntry::default(); OBJ_REST_CACHE_LEN],
        }
    }
}

impl Wave4Caches {
    /// Clear epoch-sensitive caches (keeps pure shape-ID `shape_keys_cache` & `object_rest_cache`).
    pub fn clear_ephemeral(&mut self) {
        self.sym_val_get.fill(SymValEntry::default());
        self.sym_val_put.fill(SymValEntry::default());
        self.shape_assign_cache.fill(ShapeAssignEntry::default());
        self.assign_trans_cache.fill(AssignTransEntry::default());
        self.instanceof_cache.fill(InstanceOfEntry::default());
    }

    /// Clear ALL Wave 4 caches including shape-ID-keyed caches (required on `RealmTemplate` reset!).
    pub fn clear_all(&mut self) {
        self.clear_ephemeral();
        self.shape_keys_cache.fill(ShapeKeysEntry::default());
        self.object_rest_cache.fill(ObjRestCacheEntry::default());
    }
}

#[inline(always)]
fn mix_pair(a: u32, b: u32) -> u32 {
    let mut h = a.wrapping_mul(2654435761) ^ b.wrapping_mul(40503);
    h ^= h >> 16;
    h
}

/// Compute exact FNV-1a hash matching `collection_hash.rs` and `dispatch_ic.c`.
/// Writes back to `StringCell.hash` ONLY for 1-byte strings outside `[0, TEMPLATE_END)`.
/// Returns the non-zero local cache key hash (`h | 1`).
#[inline]
pub(crate) fn string_by_val_hash(vm: &mut Vm, ptr: HeapPtr32) -> u32 {
    let (raw, is_two_byte, _, cached_hash) = unsafe { string_parts(&vm.heap, ptr) };
    if !is_two_byte {
        let h = if cached_hash != 0 {
            cached_hash
        } else {
            let computed = fnv1a_bytes(raw);
            if computed != 0 && ptr.raw() >= TEMPLATE_END {
                unsafe {
                    let cell_raw = vm.heap.ptr_to_raw(ptr);
                    core::ptr::copy_nonoverlapping(
                        computed.to_le_bytes().as_ptr(),
                        cell_raw.add(8),
                        4,
                    );
                }
            }
            computed
        };
        return h | 1;
    }
    let mut h: u32 = 0x811c_9dc5;
    for chunk in raw.as_chunks::<2>().0 {
        let u = u16::from_le_bytes(*chunk);
        h ^= u as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    h | 1
}

impl Vm {
    /// Handle post-allocation GC cache invalidation across all 7 allocation entry points.
    ///
    /// - Major GC: advances `gc_reloc_epoch`, clears `has_nursery_proto_pic`, bumps `proto_epoch`
    ///   (which clears all ephemeral caches via `sync_epoch_and_caches`).
    /// - Minor GC: advances `gc_reloc_epoch`, clears pointer-keyed `by_val_*`, and ONLY bumps
    ///   `proto_epoch` if a nursery prototype holder was cached since the last GC!
    ///
    /// @ref LLP 0020.000#2-settled-design-post-5-seat-panel — has_nursery_proto_pic minor-GC survival
    #[inline]
    pub(crate) fn on_gc_after_alloc(&mut self, prev_minor: u64, prev_major: u64) {
        if self.heap.major_gcs != prev_major {
            self.gc_reloc_epoch = self.gc_reloc_epoch.wrapping_add(1);
            self.has_nursery_proto_pic = false;
            self.shapes.bump_proto_epoch();
        } else if self.heap.minor_gcs != prev_minor {
            self.gc_reloc_epoch = self.gc_reloc_epoch.wrapping_add(1);
            self.by_val_get.fill(ByValEntry::default());
            self.by_val_put.fill(ByValEntry::default());
            if self.has_nursery_proto_pic {
                self.has_nursery_proto_pic = false;
                self.shapes.bump_proto_epoch();
            }
        }
    }

    /// Clear all ephemeral IC/by-val/mega/length caches (used on epoch bump, lockdown, template reset).
    #[inline]
    pub(crate) fn clear_all_ephemeral_caches(&mut self) {
        self.by_val_get.fill(ByValEntry::default());
        self.by_val_put.fill(ByValEntry::default());
        self.mega_get.fill(MegaGetEntry::default());
        self.mega_put.fill(MegaGetEntry::default());
        self.obj_len_cache.fill(ObjLenEntry::default());
        self.priv_brand_cache.fill(crate::abi::PrivBrandEntry::default());
        self.ext_caches.clear_ephemeral();
    }

    /// Sync `VmState::dict_epoch` after in-place dictionary shape mutations (`LLP 0021.000`).
    #[inline]
    pub(crate) fn sync_dict_epoch(&mut self) {
        self.state.dict_epoch = self.shapes.dict_epoch;
        self.state.dict_absent_epoch = self.shapes.dict_absent_epoch;
    }

    /// Record a resolved `GetById` entry into the 2-way 4,096-entry `mega_get` cache.
    #[inline]
    pub(crate) fn record_mega_get_2way(&mut self, mod_str_id: u32, e: PicEntry) {
        if e.shape_id == 0 {
            return;
        }
        let kind = e.kind_epoch & 0xff;
        if !matches!(
            kind,
            PIC_OWN_INLINE
                | PIC_OWN_OVERFLOW
                | PIC_PROTO_INLINE
                | PIC_PROTO_OVERFLOW
                | PIC_ABSENT
                | PIC_OWN_GETTER
                | PIC_PROTO_GETTER
                | PIC_DATAVIEW_BYTE_LEN
                | PIC_FN_NAME
        ) {
            return;
        }
        let mkey = (self.state.cur_module_id << 16) | mod_str_id;
        let base = ((mix_pair(e.shape_id, mkey) as usize) & (MEGA_GET_SETS - 1)) * 2;
        let entry = MegaGetEntry {
            shape_id: e.shape_id,
            mod_key: mkey,
            aux_u32: e.aux_u32,
            slot: e.slot,
            kind_epoch: e.kind_epoch,
            pad: 0,
        };
        let w0 = &self.mega_get[base];
        if (w0.shape_id == e.shape_id && w0.mod_key == mkey) || w0.shape_id == 0 {
            self.mega_get[base] = entry;
            return;
        }
        let w1 = &self.mega_get[base + 1];
        if (w1.shape_id == e.shape_id && w1.mod_key == mkey) || w1.shape_id == 0 {
            self.mega_get[base + 1] = entry;
            return;
        }
        // Demote way 0 -> way 1 and install new hottest entry in way 0 (V8 StubCache displacement).
        self.mega_get[base + 1] = self.mega_get[base];
        self.mega_get[base] = entry;
    }

    /// Record a resolved `PutById` entry into the 2-way 2,048-entry `mega_put` cache.
    /// Global no-prototype-put-cache rule (`LLP 0021.000`): never caches `SHAPE_FLAG_IS_PROTO`.
    #[inline]
    pub(crate) fn record_mega_put_2way(&mut self, mod_str_id: u32, e: PicEntry) {
        if e.shape_id == 0 || e.shape_id >= 0xffff_ff00 || self.shapes.is_proto(e.shape_id) {
            return;
        }
        let kind = e.kind_epoch & 0xff;
        if !matches!(
            kind,
            PIC_OWN_INLINE | PIC_OWN_OVERFLOW | PIC_ADD_INLINE | PIC_ADD_OVERFLOW
        ) {
            return;
        }
        let mkey = (self.state.cur_module_id << 16) | mod_str_id;
        let base = ((mix_pair(e.shape_id, mkey) as usize) & (MEGA_PUT_SETS - 1)) * 2;
        let entry = MegaGetEntry {
            shape_id: e.shape_id,
            mod_key: mkey,
            aux_u32: e.aux_u32,
            slot: e.slot,
            kind_epoch: e.kind_epoch,
            pad: 0,
        };
        let w0 = &self.mega_put[base];
        if (w0.shape_id == e.shape_id && w0.mod_key == mkey) || w0.shape_id == 0 {
            self.mega_put[base] = entry;
            return;
        }
        let w1 = &self.mega_put[base + 1];
        if (w1.shape_id == e.shape_id && w1.mod_key == mkey) || w1.shape_id == 0 {
            self.mega_put[base + 1] = entry;
            return;
        }
        self.mega_put[base + 1] = self.mega_put[base];
        self.mega_put[base] = entry;
    }

    /// Record a `GetByVal` string-key hit into the 2-way 2,048-entry `by_val_get` cache.
    #[inline]
    pub(crate) fn record_by_val_get_2way(
        &mut self,
        sh: u32,
        key_ptr: HeapPtr32,
        key_hash: u32,
        e: PicEntry,
    ) {
        let kind = e.kind_epoch & 0xff;
        if e.shape_id != sh
            || !matches!(
                kind,
                PIC_OWN_INLINE
                    | PIC_OWN_OVERFLOW
                    | PIC_PROTO_INLINE
                    | PIC_PROTO_OVERFLOW
                    | PIC_ABSENT
                    | PIC_DICT_INLINE
                    | PIC_DICT_OVERFLOW
                    | PIC_DICT_ABSENT
            )
        {
            return;
        }
        if self.shapes.is_dict(sh)
            && !matches!(kind, PIC_DICT_INLINE | PIC_DICT_OVERFLOW | PIC_DICT_ABSENT)
        {
            return;
        }
        let base = ((mix_pair(sh, key_hash) as usize) & (BY_VAL_GET_SETS - 1)) * 2;
        let entry = ByValEntry {
            shape_id: sh,
            key_hash,
            key_str: key_ptr.raw(),
            aux_u32: e.aux_u32,
            slot: e.slot,
            kind_epoch: e.kind_epoch,
        };
        let w0 = &self.by_val_get[base];
        if w0.shape_id == 0 || (w0.shape_id == sh && w0.key_hash == key_hash && w0.key_str == key_ptr.raw()) {
            self.by_val_get[base] = entry;
            return;
        }
        let w1 = &self.by_val_get[base + 1];
        if w1.shape_id == 0 || (w1.shape_id == sh && w1.key_hash == key_hash && w1.key_str == key_ptr.raw()) {
            self.by_val_get[base + 1] = entry;
            return;
        }
        self.by_val_get[base + 1] = self.by_val_get[base];
        self.by_val_get[base] = entry;
    }

    /// Record a `PutByVal` string-key hit into the 2-way 1,024-entry `by_val_put` cache.
    /// Global no-prototype-put-cache rule (`LLP 0021.000`): never caches `SHAPE_FLAG_IS_PROTO`.
    #[inline]
    pub(crate) fn record_by_val_put_2way(
        &mut self,
        sh: u32,
        key_ptr: HeapPtr32,
        key_hash: u32,
        e: PicEntry,
    ) {
        if sh == 0 || sh >= 0xffff_ff00 || self.shapes.is_proto(sh) {
            return;
        }
        let kind = e.kind_epoch & 0xff;
        if e.shape_id != sh
            || !matches!(
                kind,
                PIC_OWN_INLINE
                    | PIC_OWN_OVERFLOW
                    | PIC_ADD_INLINE
                    | PIC_ADD_OVERFLOW
                    | PIC_DICT_INLINE
                    | PIC_DICT_OVERFLOW
            )
        {
            return;
        }
        if self.shapes.is_dict(sh) && !matches!(kind, PIC_DICT_INLINE | PIC_DICT_OVERFLOW) {
            return;
        }
        let base = ((mix_pair(sh, key_hash) as usize) & (BY_VAL_PUT_SETS - 1)) * 2;
        let entry = ByValEntry {
            shape_id: sh,
            key_hash,
            key_str: key_ptr.raw(),
            aux_u32: e.aux_u32,
            slot: e.slot,
            kind_epoch: e.kind_epoch,
        };
        let w0 = &self.by_val_put[base];
        if w0.shape_id == 0 || (w0.shape_id == sh && w0.key_hash == key_hash && w0.key_str == key_ptr.raw()) {
            self.by_val_put[base] = entry;
            return;
        }
        let w1 = &self.by_val_put[base + 1];
        if w1.shape_id == 0 || (w1.shape_id == sh && w1.key_hash == key_hash && w1.key_str == key_ptr.raw()) {
            self.by_val_put[base + 1] = entry;
            return;
        }
        self.by_val_put[base + 1] = self.by_val_put[base];
        self.by_val_put[base] = entry;
    }

    /// Record a Symbol or integer-keyed `GetByVal` hit into 2-way `sym_val_get` (`LLP 0021.000`).
    #[inline]
    pub(crate) fn record_sym_val_get_2way(&mut self, sh: u32, key_id: u32, e: PicEntry) {
        if sh == 0 || sh >= 0xffff_ff00 || e.shape_id != sh {
            return;
        }
        let kind = e.kind_epoch & 0xff;
        if !matches!(
            kind,
            PIC_OWN_INLINE
                | PIC_OWN_OVERFLOW
                | PIC_PROTO_INLINE
                | PIC_PROTO_OVERFLOW
                | PIC_ABSENT
                | PIC_DICT_INLINE
                | PIC_DICT_OVERFLOW
                | PIC_DICT_ABSENT
        ) {
            return;
        }
        if self.shapes.is_dict(sh)
            && !matches!(kind, PIC_DICT_INLINE | PIC_DICT_OVERFLOW | PIC_DICT_ABSENT)
        {
            return;
        }
        let base = ((mix_pair(sh, key_id) as usize) & (SYM_VAL_GET_SETS - 1)) * 2;
        let entry = SymValEntry {
            shape_id: sh,
            key_id,
            aux_u32: e.aux_u32,
            slot: e.slot,
            kind_epoch: e.kind_epoch,
            pad: 0,
        };
        let tbl = &mut self.ext_caches.sym_val_get;
        if tbl[base].shape_id == 0 || (tbl[base].shape_id == sh && tbl[base].key_id == key_id) {
            tbl[base] = entry;
            return;
        }
        if tbl[base + 1].shape_id == 0
            || (tbl[base + 1].shape_id == sh && tbl[base + 1].key_id == key_id)
        {
            tbl[base + 1] = entry;
            return;
        }
        tbl[base + 1] = tbl[base];
        tbl[base] = entry;
    }

    /// Record a Symbol or integer-keyed `PutByVal` hit into 2-way `sym_val_put` (`LLP 0021.000`).
    /// Global no-prototype-put-cache rule: never caches `SHAPE_FLAG_IS_PROTO`.
    #[inline]
    pub(crate) fn record_sym_val_put_2way(&mut self, sh: u32, key_id: u32, e: PicEntry) {
        if sh == 0 || sh >= 0xffff_ff00 || e.shape_id != sh || self.shapes.is_proto(sh) {
            return;
        }
        let kind = e.kind_epoch & 0xff;
        if !matches!(
            kind,
            PIC_OWN_INLINE
                | PIC_OWN_OVERFLOW
                | PIC_ADD_INLINE
                | PIC_ADD_OVERFLOW
                | PIC_DICT_INLINE
                | PIC_DICT_OVERFLOW
        ) {
            return;
        }
        if self.shapes.is_dict(sh) && !matches!(kind, PIC_DICT_INLINE | PIC_DICT_OVERFLOW) {
            return;
        }
        let base = ((mix_pair(sh, key_id) as usize) & (SYM_VAL_PUT_SETS - 1)) * 2;
        let entry = SymValEntry {
            shape_id: sh,
            key_id,
            aux_u32: e.aux_u32,
            slot: e.slot,
            kind_epoch: e.kind_epoch,
            pad: 0,
        };
        let tbl = &mut self.ext_caches.sym_val_put;
        if tbl[base].shape_id == 0 || (tbl[base].shape_id == sh && tbl[base].key_id == key_id) {
            tbl[base] = entry;
            return;
        }
        if tbl[base + 1].shape_id == 0
            || (tbl[base + 1].shape_id == sh && tbl[base + 1].key_id == key_id)
        {
            tbl[base + 1] = entry;
            return;
        }
        tbl[base + 1] = tbl[base];
        tbl[base] = entry;
    }

    /// Refresh `vm.state.array_proto_clean_epoch` when `Array.prototype` & `Object.prototype`
    /// have no indexed properties and no accessors (enabling OOB `undefined` and `idx == len` append).
    pub(crate) fn refresh_array_proto_clean_epoch(&mut self) -> bool {
        let ep = self.shapes.proto_epoch;
        if self.state.array_proto_clean_epoch == ep {
            return true;
        }
        let ap = self.roots.intrinsics.array_proto;
        let op = self.roots.intrinsics.object_proto;
        if ap.is_null() || op.is_null() {
            return false;
        }
        let (ap_sh, ap_proto, op_sh, op_proto) = unsafe {
            let ac = &*(self.heap.ptr_to_raw(ap) as *const ObjectCell);
            let oc = &*(self.heap.ptr_to_raw(op) as *const ObjectCell);
            (ac.header.extra, ac.proto, oc.header.extra, oc.proto)
        };
        if ap_proto != op || !op_proto.is_null() {
            return false;
        }
        if self.shapes.has_accessor(ap_sh) || self.shapes.has_accessor(op_sh) {
            return false;
        }
        // Check neither prototype defines any array-index property.
        for sh in [ap_sh, op_sh] {
            for (atom, _) in self.shapes.own_keys_in_order(sh) {
                let s = self.roots.atoms.get_str(atom);
                if s.as_bytes().first().is_some_and(u8::is_ascii_digit)
                    && crate::descriptor::parse_array_index_str(s).is_some()
                {
                    return false;
                }
            }
        }
        self.state.array_proto_clean_epoch = ep;
        true
    }
}

/// Populate the 256-entry evicting `obj_len_cache` for `ObjectCell.length`
/// (inline, overflow, own/proto JS getter, proto data, or absent; `LLP 0021.000`).
pub(crate) fn cache_obj_len_entry(vm: &mut Vm, obj: Value) {
    if !obj.is_object() {
        return;
    }
    let ptr = obj.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return;
    }
    let sh = hdr.extra;
    if sh == 0 || vm.shapes.is_dict(sh) {
        return;
    }
    let idx = (sh.wrapping_mul(2654435761) as usize) & (OBJ_LEN_CACHE_LEN - 1);
    if let Some(desc) = vm.shapes.lookup(sh, vm.wk.length) {
        if (desc.attrs & PROP_ACCESSOR) != 0 {
            let sv = crate::object::read_own_slot(vm, ptr, desc.slot);
            if sv.is_cell() {
                let (getter, _) = crate::descriptor::read_accessor_pair(vm, sv);
                let ok_getter = getter.is_undefined()
                    || (getter.is_object()
                        && unsafe {
                            (*(vm.heap.ptr_to_raw(getter.as_ptr().unwrap()) as *const CellHeader))
                                .kind()
                                == Some(CellKind::Closure)
                        });
                if ok_getter {
                    vm.obj_len_cache[idx] = ObjLenEntry {
                        shape_id: sh,
                        aux_u32: 0,
                        slot: desc.slot,
                        kind_epoch: PicEntry::pack_kind_epoch(PIC_OWN_GETTER, 0),
                    };
                }
            }
            return;
        }
        let icap = hdr.aux() as u32;
        let (kind, slot, aux_u32) = if desc.slot < icap {
            (PIC_OWN_INLINE, desc.slot, 0)
        } else {
            (PIC_OWN_OVERFLOW, desc.slot - icap, icap)
        };
        vm.obj_len_cache[idx] = ObjLenEntry {
            shape_id: sh,
            aux_u32,
            slot,
            kind_epoch: PicEntry::pack_kind_epoch(kind, 0),
        };
        return;
    }
    // Boxed String objects have exotic `.length`; never cache PIC_ABSENT/proto for them.
    if crate::es2024_ops::boxed_string_indices(vm, obj).is_some() {
        return;
    }
    let mut cur = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).proto };
    let mut hops = 0u32;
    while !cur.is_null() {
        hops += 1;
        if hops > 16 {
            return;
        }
        let raw = vm.heap.ptr_to_raw(cur);
        let ch = unsafe { *(raw as *const CellHeader) };
        if ch.kind() != Some(CellKind::Object) {
            return;
        }
        if let Some(desc) = vm.shapes.lookup(ch.extra, vm.wk.length) {
            if (desc.attrs & PROP_ACCESSOR) != 0 {
                let sv = crate::object::read_own_slot(vm, cur, desc.slot);
                if sv.is_cell() {
                    let (getter, _) = crate::descriptor::read_accessor_pair(vm, sv);
                    let ok_getter = getter.is_undefined()
                        || (getter.is_object()
                            && unsafe {
                                (*(vm.heap.ptr_to_raw(getter.as_ptr().unwrap()) as *const CellHeader))
                                    .kind()
                                    == Some(CellKind::Closure)
                            });
                    if ok_getter {
                        if vm.heap.is_nursery(cur) {
                            vm.has_nursery_proto_pic = true;
                        }
                        vm.obj_len_cache[idx] = ObjLenEntry {
                            shape_id: sh,
                            aux_u32: cur.raw(),
                            slot: desc.slot,
                            kind_epoch: PicEntry::pack_kind_epoch(
                                PIC_PROTO_GETTER,
                                vm.shapes.proto_epoch,
                            ),
                        };
                    }
                }
                return;
            }
            let icap = ch.aux() as u32;
            let (kind, slot) = if desc.slot < icap {
                (PIC_PROTO_INLINE, desc.slot)
            } else {
                (PIC_PROTO_OVERFLOW, desc.slot - icap)
            };
            if vm.heap.is_nursery(cur) {
                vm.has_nursery_proto_pic = true;
            }
            vm.obj_len_cache[idx] = ObjLenEntry {
                shape_id: sh,
                aux_u32: cur.raw(),
                slot,
                kind_epoch: PicEntry::pack_kind_epoch(kind, vm.shapes.proto_epoch),
            };
            return;
        }
        cur = unsafe { (*(raw as *const ObjectCell)).proto };
    }
    vm.obj_len_cache[idx] = ObjLenEntry {
        shape_id: sh,
        aux_u32: 0,
        slot: 0,
        kind_epoch: PicEntry::pack_kind_epoch(PIC_ABSENT, vm.shapes.proto_epoch),
    };
}

/// Populate the GC-immune 256-entry `shape_keys_cache` (pure `u32` atom IDs; `LLP 0021.001`).
pub(crate) fn record_shape_keys_cache(vm: &mut Vm, sh: u32, str_keys: &[(u32, u32)]) {
    if sh == 0 || str_keys.len() > 16 || vm.shapes.is_dict(sh) {
        return;
    }
    let mut atoms = [0u32; 16];
    for (i, &(atom, _)) in str_keys.iter().enumerate() {
        if vm.get_atom_str_cell(atom).is_err() {
            return;
        }
        atoms[i] = atom;
    }
    vm.state.atom_cells = vm.roots.atoms.cells.as_ptr();
    vm.state.atom_cells_len = vm.roots.atoms.cells.len() as u32;
    let idx = (sh.wrapping_mul(2654435761) as usize) & (SHAPE_KEYS_CACHE_LEN - 1);
    vm.ext_caches.shape_keys_cache[idx] = ShapeKeysEntry {
        shape_id: sh,
        count: str_keys.len() as u16,
        pad: 0,
        atoms,
    };
}

/// Populate the lockdown-safe 256-entry `shape_assign_cache` (`LLP 0021.001`, Grok #2 check).
/// Only records shapes whose keys are NOT non-writable or accessors on `Object.prototype`.
pub(crate) fn record_shape_assign_cache(vm: &mut Vm, sh: u32, slot_count: usize, str_keys: &[(u32, u32)]) {
    if sh == 0 || slot_count > 24 || vm.shapes.is_dict(sh) {
        return;
    }
    if !crate::object_fast::is_obj_proto_assign_clean(vm) {
        return;
    }
    let op = vm.roots.intrinsics.object_proto;
    if op.is_null() {
        return;
    }
    let op_sh = unsafe { (*(vm.heap.ptr_to_raw(op) as *const ObjectCell)).header.extra };
    for &(atom, _) in str_keys {
        if let Some(d) = vm.shapes.lookup(op_sh, atom)
            && ((d.attrs & PROP_ACCESSOR) != 0 || (d.attrs & PROP_WRITABLE) == 0)
        {
            return;
        }
    }
    vm.state.obj_proto_assign_clean_epoch = vm.shapes.proto_epoch;
    let idx = (sh.wrapping_mul(2654435761) as usize) & (SHAPE_ASSIGN_CACHE_LEN - 1);
    let prev = vm.ext_caches.shape_assign_cache[idx];
    let keep_to_str = if prev.shape_id == sh { prev.flags & 2 } else { 0 };
    vm.ext_caches.shape_assign_cache[idx] = ShapeAssignEntry {
        shape_id: sh,
        slot_count: slot_count as u16,
        flags: 1 | keep_to_str,
    };
}

/// Record a lockdown-safe 2-shape non-empty `Object.assign` transition (`LLP 0022`).
pub(crate) fn record_assign_trans_cache(
    vm: &mut Vm,
    orig_tgt_sh: u32,
    src_sh: u32,
    dst_sh: u32,
    str_keys: &[(u32, u32)],
) {
    if orig_tgt_sh == 0
        || src_sh == 0
        || dst_sh == 0
        || str_keys.is_empty()
        || str_keys.len() > 12
        || vm.shapes.is_dict(orig_tgt_sh)
        || vm.shapes.is_dict(src_sh)
        || vm.shapes.is_dict(dst_sh)
        || vm.shapes.is_proto(orig_tgt_sh)
        || vm.shapes.is_proto(dst_sh)
        || vm.shapes.is_frozen(orig_tgt_sh)
        || vm.shapes.is_non_extensible(orig_tgt_sh)
        || vm.shapes.is_immutable_proto(orig_tgt_sh)
    {
        return;
    }
    if !crate::object_fast::is_obj_proto_assign_clean(vm) {
        return;
    }
    let op = vm.roots.intrinsics.object_proto;
    if op.is_null() {
        return;
    }
    let op_sh = unsafe { (*(vm.heap.ptr_to_raw(op) as *const ObjectCell)).header.extra };
    let mut src_slots = [0u8; 12];
    let mut tgt_slots = [0u8; 12];
    let mut max_src = 0u8;
    let mut max_tgt = 0u8;
    for (i, &(atom, src_slot)) in str_keys.iter().enumerate() {
        if src_slot > 250 {
            return;
        }
        if let Some(orig_d) = vm.shapes.lookup(orig_tgt_sh, atom) {
            if (orig_d.attrs & PROP_ACCESSOR) != 0 || (orig_d.attrs & PROP_WRITABLE) == 0 {
                return;
            }
        } else if let Some(op_d) = vm.shapes.lookup(op_sh, atom)
            && ((op_d.attrs & PROP_ACCESSOR) != 0 || (op_d.attrs & PROP_WRITABLE) == 0)
        {
            return;
        }
        let Some(dst_d) = vm.shapes.lookup(dst_sh, atom) else {
            return;
        };
        if (dst_d.attrs & PROP_ACCESSOR) != 0 || dst_d.slot > 250 {
            return;
        }
        src_slots[i] = src_slot as u8;
        tgt_slots[i] = dst_d.slot as u8;
        if (src_slot as u8) > max_src {
            max_src = src_slot as u8;
        }
        if (dst_d.slot as u8) > max_tgt {
            max_tgt = dst_d.slot as u8;
        }
    }
    vm.state.obj_proto_assign_clean_epoch = vm.shapes.proto_epoch;
    let idx = (mix_pair(orig_tgt_sh, src_sh) as usize) & (ASSIGN_TRANS_CACHE_LEN - 1);
    vm.ext_caches.assign_trans_cache[idx] = AssignTransEntry {
        tgt_sh: orig_tgt_sh,
        src_sh,
        dst_sh,
        count: str_keys.len() as u16,
        max_tgt_slot: max_tgt,
        max_src_slot: max_src,
        src_slots,
        tgt_slots,
    };
}

/// Populate the 16-entry shape-keyed `instanceof` cache when `rhs` inherits standard
/// `Function.prototype[Symbol.hasInstance]`, is not a bound function, has no own
/// `Symbol.hasInstance`, and stores `prototype` as an own inline data slot (`LLP 0022`).
pub(crate) fn record_instanceof_cache(
    vm: &mut Vm,
    rhs: Value,
    inst_handler: Value,
    a_has_inst: u32,
) {
    let Some(hptr) = inst_handler.as_ptr() else {
        return;
    };
    let hhdr = unsafe { *(vm.heap.ptr_to_raw(hptr) as *const CellHeader) };
    if hhdr.kind() != Some(CellKind::NativeFn)
        || hhdr.extra != crate::builtin_ids::BuiltinId::FunctionHasInstance as u32
    {
        return;
    }
    let Some(rptr) = rhs.as_ptr() else {
        return;
    };
    let rraw = vm.heap.ptr_to_raw(rptr);
    let rhdr = unsafe { *(rraw as *const CellHeader) };
    let (rproto, rprops) = match rhdr.kind() {
        Some(CellKind::Closure) => unsafe {
            let c = &*(rraw as *const ibex_heap::ClosureCell);
            (c.proto, c.props)
        },
        Some(CellKind::NativeFn)
            if rhdr.extra != crate::builtin_ids::BuiltinId::BoundCallback as u32 =>
        unsafe {
            let n = &*(rraw as *const ibex_heap::NativeFnCell);
            (n.proto, n.props)
        },
        _ => return,
    };
    if rproto != vm.roots.intrinsics.function_proto || rprops.is_null() {
        return;
    }
    let praw = vm.heap.ptr_to_raw(rprops);
    let phdr = unsafe { *(praw as *const CellHeader) };
    if phdr.kind() != Some(CellKind::Object) {
        return;
    }
    let psh = phdr.extra;
    if psh == 0 || vm.shapes.is_dict(psh) {
        return;
    }
    if vm.shapes.lookup(psh, a_has_inst).is_some() {
        return;
    }
    let Some(pdesc) = vm.shapes.lookup(psh, vm.wk.prototype) else {
        return;
    };
    let icap = phdr.aux() as usize;
    if (pdesc.attrs & PROP_ACCESSOR) != 0 || (pdesc.slot as usize) >= icap {
        return;
    }
    let idx = (psh.wrapping_mul(2654435761) as usize) & (INSTANCEOF_CACHE_LEN - 1);
    vm.ext_caches.instanceof_cache[idx] = InstanceOfEntry {
        rhs_props_shape: psh,
        proto_epoch: vm.shapes.proto_epoch,
        proto_slot: pdesc.slot as u16,
        flags: 1,
        pad: 0,
    };
}

/// Mark a plain non-dict `ObjectCell` shape (no special tag, no own `Symbol.toStringTag`)
/// for C `Object.prototype.toString` (`"[object Object]"`) fast path (`LLP 0021.001`).
pub(crate) fn record_plain_object_to_string_shape(vm: &mut Vm, sh: u32) {
    if sh == 0 || vm.shapes.is_dict(sh) {
        return;
    }
    let idx = (sh.wrapping_mul(2654435761) as usize) & (SHAPE_ASSIGN_CACHE_LEN - 1);
    let prev = vm.ext_caches.shape_assign_cache[idx];
    if prev.shape_id == sh {
        vm.ext_caches.shape_assign_cache[idx].flags = prev.flags | 2;
    } else {
        vm.ext_caches.shape_assign_cache[idx] = ShapeAssignEntry {
            shape_id: sh,
            slot_count: 0,
            flags: 2,
        };
    }
}

/// Refresh `vm.state.array_species_clean_epoch` when `Array.prototype.constructor === Array`
/// and `Array[Symbol.species]` is unmodified (checked live; `LLP 0021.001`).
#[inline]
pub(crate) fn refresh_array_species_clean_epoch(vm: &mut Vm) -> bool {
    let ep = vm.shapes.proto_epoch;
    if vm.state.array_species_clean_epoch == ep {
        return true;
    }
    if is_array_species_clean(vm) {
        vm.state.array_species_clean_epoch = ep;
        true
    } else {
        false
    }
}

/// Live check: `Promise.prototype.constructor === %Promise%` (ES2024 `Await`).
/// Reads the slot directly so even in-place overwrites under `--no-lockdown` are observed immediately.
///
/// @ref LLP 0020.004#2-settled-design-post-5-seat-panel — is_promise_ctor_clean guard
#[inline]
pub(crate) fn is_promise_ctor_clean(vm: &Vm) -> bool {
    let pp = vm.roots.intrinsics.promise_proto;
    let pctor = vm.roots.intrinsics.promise_ctor;
    if pp.is_null() || pctor.is_null() {
        return false;
    }
    let psh = unsafe { (*(vm.heap.ptr_to_raw(pp) as *const ObjectCell)).header.extra };
    if let Some(d) = vm.shapes.lookup(psh, vm.wk.constructor)
        && (d.attrs & PROP_ACCESSOR) == 0
    {
        return crate::object::read_own_slot(vm, pp, d.slot) == Value::from_object(pctor);
    }
    false
}

/// Live check: `Array.prototype.constructor === %Array%` and `Array[Symbol.species]` is the
/// unmodified `%Array%` species getter (for packed `Array.prototype.map`).
#[inline]
pub(crate) fn is_array_species_clean(vm: &mut Vm) -> bool {
    let ap = vm.roots.intrinsics.array_proto;
    let actor = vm.roots.intrinsics.array_ctor;
    if ap.is_null() || actor.is_null() {
        return false;
    }
    let ap_sh = unsafe { (*(vm.heap.ptr_to_raw(ap) as *const ObjectCell)).header.extra };
    let Some(d) = vm.shapes.lookup(ap_sh, vm.wk.constructor) else {
        return false;
    };
    if (d.attrs & PROP_ACCESSOR) != 0
        || crate::object::read_own_slot(vm, ap, d.slot) != Value::from_object(actor)
    {
        return false;
    }
    let ctor_props = unsafe { (*(vm.heap.ptr_to_raw(actor) as *const ibex_heap::NativeFnCell)).props };
    if ctor_props.is_null() {
        return true;
    }
    let Some(a_spec) = vm.roots.atoms.by_symbol.get(&crate::collections::SYM_SPECIES).copied() else {
        return true;
    };
    let cpsh = unsafe { (*(vm.heap.ptr_to_raw(ctor_props) as *const ObjectCell)).header.extra };
    let Some(sd) = vm.shapes.lookup(cpsh, a_spec) else {
        return true;
    };
    if (sd.attrs & PROP_ACCESSOR) == 0 {
        return false;
    }
    let sv = crate::object::read_own_slot(vm, ctor_props, sd.slot);
    let (getter, _) = crate::descriptor::read_accessor_pair(vm, sv);
    if !getter.is_object() {
        return false;
    }
    let gh = unsafe { *(vm.heap.ptr_to_raw(getter.as_ptr().unwrap()) as *const CellHeader) };
    gh.kind() == Some(CellKind::NativeFn)
        && gh.extra == crate::builtins::BuiltinId::ReturnThisSpecies as u32
}

/// Fast stack-buffered `u32` decimal atom interning (zero heap allocation on miss).
#[inline]
fn intern_u32_atom(vm: &mut Vm, mut n: u32) -> u32 {
    let mut buf = [0u8; 10];
    let mut pos = buf.len();
    if n == 0 {
        pos -= 1;
        buf[pos] = b'0';
    } else {
        while n != 0 {
            pos -= 1;
            buf[pos] = b'0' + (n % 10) as u8;
            n /= 10;
        }
    }
    let s = unsafe { core::str::from_utf8_unchecked(&buf[pos..]) };
    vm.roots.atoms.intern(s)
}

/// Slow-path handler for `CellKind::Object` indexed by a `Symbol` or non-negative `i32` (`LLP 0021.000`).
pub(crate) fn slow_obj_sym_or_int_get(vm: &mut Vm, obj: Value, sh: u32, key: Value) -> Option<u64> {
    let (enc_key, atom) = if let Some(sym) = key.as_symbol() {
        (sym.0, vm.roots.atoms.intern_symbol(sym))
    } else {
        let f = key.as_f64()?;
        let i = f as i32;
        if i >= 0 && (i as f64) == f {
            ((i as u32) | 0x8000_0000, intern_u32_atom(vm, i as u32))
        } else {
            return None;
        }
    };
    let reloc_before = vm.gc_reloc_epoch;
    let epoch_before = vm.shapes.proto_epoch;
    let dict_before = vm.shapes.dict_epoch;
    let mut tmp = Pic4::default();
    let res = crate::object::get_prop_with_ic(vm, obj, atom, Some(&mut tmp));
    if vm.gc_reloc_epoch == reloc_before
        && vm.shapes.proto_epoch == epoch_before
        && vm.shapes.dict_epoch == dict_before
        && vm.state.status == crate::abi::DISPATCH_OK
    {
        vm.record_sym_val_get_2way(sh, enc_key, tmp.entries[0]);
    }
    Some(res.raw())
}

/// Slow-path handler for `CellKind::Object[sym_or_i32] = val` (`LLP 0021.000`).
pub(crate) fn slow_obj_sym_or_int_put(
    vm: &mut Vm,
    obj: Value,
    sh: u32,
    key: Value,
    val: Value,
) -> Option<i32> {
    let (enc_key, atom) = if let Some(sym) = key.as_symbol() {
        (sym.0, vm.roots.atoms.intern_symbol(sym))
    } else {
        let f = key.as_f64()?;
        let i = f as i32;
        if i >= 0 && (i as f64) == f {
            ((i as u32) | 0x8000_0000, intern_u32_atom(vm, i as u32))
        } else {
            return None;
        }
    };
    let reloc_before = vm.gc_reloc_epoch;
    let epoch_before = vm.shapes.proto_epoch;
    let dict_before = vm.shapes.dict_epoch;
    let mut tmp = Pic4::default();
    match crate::object::put_prop_with_ic(vm, obj, atom, val, Some(&mut tmp)) {
        Ok(()) => {
            if vm.gc_reloc_epoch == reloc_before
                && vm.shapes.proto_epoch == epoch_before
                && vm.shapes.dict_epoch == dict_before
            {
                vm.record_sym_val_put_2way(sh, enc_key, tmp.entries[0]);
            }
            Some(0)
        }
        Err(exc) => {
            if vm.state.status != DISPATCH_OOM {
                vm.record_throw(exc);
            }
            Some(1)
        }
    }
}

/// Slow path for `Opcode::DefineOwnById` (`CreateDataPropertyOrThrow` semantics for class fields).
///
/// Soundness invariants (`LLP 0020.002`):
/// - NEVER writes to `mega_put` (`PutById` `[[Set]]` cache).
/// - ONLY caches `PIC_OWN_INLINE`/`PIC_OWN_OVERFLOW` when `desc.attrs == PROP_DEFAULT` so any
///   existing non-enumerable/non-writable/accessor property always runs full ES2024 descriptor
///   validation and flips attributes to `PROP_DEFAULT`.
/// - Ignores prototype setters completely (`[[DefineOwnProperty]]` never invokes prototype setters).
///
/// # Safety
/// `state` must be a valid non-null pointer to an active `VmState` whose `vm_ptr` points to the
/// owning `Vm`, and `pic` must be either null or a valid mutable pointer to a `Pic4` slot.
///
/// @ref LLP 0020.002#2-settled-design-post-5-seat-panel — IC-backed DefineOwnById
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slow_define_own_by_id(
    state: *mut VmState,
    obj_raw: u64,
    val_raw: u64,
    mod_str_id: u32,
    pic: *mut Pic4,
) -> i32 {
    let vm = unsafe { &mut *((*state).vm_ptr as *mut Vm) };
    let Some(atom) = vm.resolve_mod_atom(mod_str_id) else {
        vm.state.status = DISPATCH_OOM;
        return 1;
    };
    let obj = Value(obj_raw);
    let val = Value(val_raw);
    let pic_ref = if pic.is_null() { None } else { Some(unsafe { &mut *pic }) };

    if obj.is_object() {
        let ptr = obj.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object)
            && !hdr.is_frozen_cell()
            && !vm.shapes.is_frozen(hdr.extra)
            && !vm.shapes.is_immutable_proto(hdr.extra)
            && !vm.shapes.is_dict(hdr.extra)
            && crate::es2024_ops::boxed_string_atom(vm, obj, atom).is_none()
        {
            let shape_id = hdr.extra;
            let inline_cap = hdr.aux() as u32;
            let is_proto = vm.shapes.is_proto(shape_id);
            if let Some(desc) = vm.shapes.lookup(shape_id, atom) {
                if desc.attrs == PROP_DEFAULT {
                    if crate::object::write_own_slot(vm, ptr, desc.slot, val).is_err() {
                        vm.state.status = DISPATCH_OOM;
                        return 1;
                    }
                    if is_proto {
                        vm.shapes.bump_proto_epoch();
                        vm.sync_epoch_and_caches();
                    } else if atom != vm.wk.proto_key && let Some(p) = pic_ref {
                        let (kind, slot, aux_u32) = if desc.slot < inline_cap {
                            (PIC_OWN_INLINE, desc.slot, 0)
                        } else {
                            (PIC_OWN_OVERFLOW, desc.slot - inline_cap, inline_cap)
                        };
                        crate::object::insert_pic(
                            p,
                            PicEntry {
                                shape_id,
                                aux_u32,
                                slot,
                                kind_epoch: PicEntry::pack_kind_epoch(kind, 0),
                            },
                        );
                    }
                    return 0;
                }
            } else if !vm.shapes.is_non_extensible(shape_id)
                && let Some((new_shape, slot)) =
                    vm.shapes.transition_add(shape_id, atom, PROP_DEFAULT)
            {
                let saved = vm.push_root(obj);
                if crate::object::write_own_slot(vm, ptr, slot, val).is_err() {
                    vm.pop_roots(saved);
                    vm.state.status = DISPATCH_OOM;
                    return 1;
                }
                let obj_live = vm.root_at(saved).as_ptr().unwrap();
                vm.pop_roots(saved);
                unsafe {
                    (*(vm.heap.ptr_to_raw(obj_live) as *mut ObjectCell)).header.extra = new_shape;
                }
                if is_proto {
                    vm.shapes.bump_proto_epoch();
                    vm.sync_epoch_and_caches();
                } else if atom != vm.wk.proto_key && let Some(p) = pic_ref {
                    if slot < inline_cap {
                        crate::object::insert_pic(
                            p,
                            PicEntry {
                                shape_id,
                                aux_u32: new_shape,
                                slot,
                                kind_epoch: PicEntry::pack_kind_epoch(PIC_ADD_INLINE, 0),
                            },
                        );
                    } else if inline_cap <= 0xffff && (slot - inline_cap) <= 0xffff {
                        let packed = (inline_cap << 16) | (slot - inline_cap);
                        crate::object::insert_pic(
                            p,
                            PicEntry {
                                shape_id,
                                aux_u32: new_shape,
                                slot: packed,
                                kind_epoch: PicEntry::pack_kind_epoch(PIC_ADD_OVERFLOW, 0),
                            },
                        );
                    }
                }
                return 0;
            }
        }
    }

    // Full ES2024 CreateDataPropertyOrThrow fallback (non-default attrs, frozen/non-extensible,
    // Proxy traps, Array/Closure/TypedArray, primitives).
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let h_val = scope.root(val);
    let key_str = match scope.vm().get_atom_str_cell(atom) {
        Ok(s) => Value::from_string(s),
        Err(_) => {
            scope.vm().state.status = DISPATCH_OOM;
            return 1;
        }
    };
    let h_key = scope.root(key_str);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let desc_ptr = match crate::object::alloc_object_with_proto(scope.vm(), op, 4) {
        Ok(p) => p,
        Err(_) => {
            scope.vm().state.status = DISPATCH_OOM;
            return 1;
        }
    };
    let h_desc = scope.root(Value::from_object(desc_ptr));
    let a_val = scope.vm().roots.atoms.intern("value");
    let a_w = scope.vm().roots.atoms.intern("writable");
    let a_e = scope.vm().roots.atoms.intern("enumerable");
    let a_c = scope.vm().roots.atoms.intern("configurable");
    for (a, v) in [
        (a_val, scope.get(h_val)),
        (a_w, Value::TRUE),
        (a_e, Value::TRUE),
        (a_c, Value::TRUE),
    ] {
        let dp = scope.get_ptr(h_desc);
        if crate::object::put_own_prop_unchecked(scope.vm(), dp, a, v).is_err() {
            scope.vm().state.status = DISPATCH_OOM;
            return 1;
        }
    }
    let o_live = scope.get(h_obj);
    let k_live = scope.get(h_key);
    let d_live = scope.get(h_desc);
    match crate::descriptor::builtin_define_property(scope.vm(), o_live, k_live, d_live) {
        Ok(_) => 0,
        Err(exc) => {
            if scope.vm_ref().state.status != DISPATCH_OOM {
                scope.vm().record_throw(exc);
            }
            1
        }
    }
}

/// Record a `Reflect.get` plain-object data/absent lookup into `by_val_get` / `sym_val_get` (`LLP 0021.001`).
#[inline]
fn record_reflect_get_pic(vm: &mut Vm, sh: u32, key: Value, entry: PicEntry) {
    if key.is_string() {
        let kp = key.as_ptr().unwrap();
        let kh = string_by_val_hash(vm, kp);
        vm.record_by_val_get_2way(sh, kp, kh, entry);
    } else if let Some(sym) = key.as_symbol() {
        vm.record_sym_val_get_2way(sh, sym.0, entry);
    } else if let Some(f) = key.as_f64() {
        let i = f as i32;
        if i >= 0 && (i as f64) == f {
            vm.record_sym_val_get_2way(sh, (i as u32) | 0x8000_0000, entry);
        }
    }
}

/// Fast zero-allocation ES2024 `OrdinaryGet` for `Reflect.get(target, key[, receiver])` on plain
/// `ObjectCell` data/absent properties, populating `by_val_get`/`sym_val_get` so subsequent C calls
/// hit zero-FFI (`LLP 0021.001`). Falls back (`None`) on Proxies, accessors, or exotic prototypes.
pub(crate) fn try_reflect_get_ordinary(
    vm: &mut Vm,
    target: Value,
    key: Value,
    atom: u32,
) -> Option<Value> {
    if !target.is_object() || atom == vm.wk.proto_key {
        return None;
    }
    let ptr = target.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) || hdr.extra == 0 {
        return None;
    }
    let sh = hdr.extra;
    if crate::es2024_ops::boxed_string_key(vm, target, atom).is_some() {
        return None;
    }
    let is_dict = vm.shapes.is_dict(sh);
    if let Some(desc) = vm.shapes.lookup(sh, atom) {
        if (desc.attrs & PROP_ACCESSOR) != 0 {
            return None;
        }
        let val = crate::object::read_own_slot(vm, ptr, desc.slot);
        let icap = hdr.aux() as u32;
        let (kind, slot, aux_u32, ep) = if is_dict {
            let de = vm.shapes.dict_epoch & 0x00ff_ffff;
            if desc.slot < icap {
                (PIC_DICT_INLINE, desc.slot, 0, de)
            } else {
                (PIC_DICT_OVERFLOW, desc.slot - icap, icap, de)
            }
        } else if desc.slot < icap {
            (PIC_OWN_INLINE, desc.slot, 0, 0)
        } else {
            (PIC_OWN_OVERFLOW, desc.slot - icap, icap, 0)
        };
        record_reflect_get_pic(
            vm,
            sh,
            key,
            PicEntry {
                shape_id: sh,
                aux_u32,
                slot,
                kind_epoch: PicEntry::pack_kind_epoch(kind, ep),
            },
        );
        return Some(val);
    }
    let mut proto = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).proto };
    for _ in 0..64 {
        if proto.is_null() {
            let (kind, ep) = if is_dict {
                (PIC_DICT_ABSENT, vm.shapes.dict_absent_epoch & 0x00ff_ffff)
            } else {
                (PIC_ABSENT, vm.shapes.proto_epoch & 0x00ff_ffff)
            };
            record_reflect_get_pic(
                vm,
                sh,
                key,
                PicEntry {
                    shape_id: sh,
                    aux_u32: 0,
                    slot: 0,
                    kind_epoch: PicEntry::pack_kind_epoch(kind, ep),
                },
            );
            return Some(Value::UNDEFINED);
        }
        let phdr = unsafe { *(vm.heap.ptr_to_raw(proto) as *const CellHeader) };
        if phdr.kind() != Some(CellKind::Object) {
            return None;
        }
        if crate::es2024_ops::boxed_string_key(vm, Value::from_object(proto), atom).is_some() {
            return None;
        }
        let psh = phdr.extra;
        if let Some(pdesc) = vm.shapes.lookup(psh, atom) {
            if (pdesc.attrs & PROP_ACCESSOR) != 0 {
                return None;
            }
            let val = crate::object::read_own_slot(vm, proto, pdesc.slot);
            if !is_dict && !vm.shapes.is_dict(psh) {
                let picap = phdr.aux() as u32;
                let pe = vm.shapes.proto_epoch & 0x00ff_ffff;
                let (kind, slot) = if pdesc.slot < picap {
                    (PIC_PROTO_INLINE, pdesc.slot)
                } else {
                    (PIC_PROTO_OVERFLOW, pdesc.slot - picap)
                };
                if vm.heap.is_nursery(proto) {
                    vm.has_nursery_proto_pic = true;
                }
                record_reflect_get_pic(
                    vm,
                    sh,
                    key,
                    PicEntry {
                        shape_id: sh,
                        aux_u32: proto.raw(),
                        slot,
                        kind_epoch: PicEntry::pack_kind_epoch(kind, pe),
                    },
                );
            }
            return Some(val);
        }
        proto = unsafe { (*(vm.heap.ptr_to_raw(proto) as *const ObjectCell)).proto };
    }
    None
}
