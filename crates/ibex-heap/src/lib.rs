//! iOS-safe contiguous `cage_base + offset32` heap, STW generational GC, >16 KiB external
//! payloads, and `HostArena` copy-on-promotion.
//!
//! @ref LLP 0001#32-ios-safe-heap-cage-and-stop-the-world-generational-gc — cage & generational GC

pub mod cage;
pub mod cell;
pub mod ept;
pub mod ept_core;
pub mod external;
pub mod gc;
pub mod gc_telemetry;
#[cfg(feature = "shared-memory")]
pub mod shared_mem;

pub use cage::HARDENED_VA_RESERVATION_BYTES;
pub use ept::{
    EPT_ARENA_BIT, EPT_FLAG_BORROWED, EPT_GEN_MASK, EPT_GEN_SHIFT, EPT_INDEX_MASK,
    EPT_KIND_BIGINT, EPT_KIND_BUFFER, EPT_KIND_BUFFER_RO, EPT_KIND_BUFFER_SHARED, EPT_KIND_EMPTY,
    EPT_KIND_STRING, EptEntry, ExternalPointerTable,
};
pub use external::{ExternalBacking, ExternalPayload};
#[cfg(feature = "shared-memory")]
pub use shared_mem::{AtomicRmwOp, SharedBacking};

pub use cell::{
    ArrayBufferCell, ArrayCell, BigIntCell, BoxedDoubleCell, CellHeader, CellKind, ClosureCell,
    CollectionCell, DoubleArrayCell, ElementsKind, FLAG_AB_RESIZABLE, FLAG_AB_SHARED,
    FLAG_ARRAY_HAS_INDEX_PROPS, FLAG_CAP_DENIED, FLAG_CELL_IS_PROTO, FLAG_COW, FLAG_DATAVIEW,
    FLAG_EXTERNAL,
    FLAG_FN_LENGTH_DELETED, FLAG_FN_NAME_DELETED, FLAG_FORWARDED, FLAG_FROZEN, FLAG_HOST_ARENA,
    FLAG_IMMUTABLE_PROTO, FLAG_MARKED, FLAG_NON_EXTENSIBLE, FLAG_OBJ_NON_CONFIG,
    FLAG_PROMISE_UNHANDLED, FLAG_REMEMBERED, FLAG_TA_AUTO_LEN, FLAG_TA_CUSTOM_PROTO,
    FLAG_TWO_BYTE, FLAG_WEAK_ENTRIES, NativeFnCell, ObjectCell, PromiseCell, ProxyCell, RegExpCell,
    SmallValueArrayCell, StringExternalCell, StringInlineCell, StringSliceCell, TypedArrayCell,
    TypedArrayKind, UpvalCell, WeakRefCell, align8, cell_byte_size, closure_size,
    double_array_size, object_size, string_inline_size, sv_array_size,
};
pub use gc::{
    DEFAULT_MAX_HEAP_BYTES, DEFAULT_NURSERY_BYTES, Heap, HostArena, LARGE_PAYLOAD_THRESHOLD,
    OutOfMemory, RootVisitor, SlotVisitor, TEMPLATE_END,
};
pub use gc_telemetry::{GC_HIST_BUCKETS, HeapStats, pause_bucket_index, scan_cell_pointers};

#[cfg(test)]
mod tests {
    use super::*;
    use ibex_value::{HeapPtr32, SmallValue, Value};

    struct VecRoots(Vec<Value>);
    impl RootVisitor for VecRoots {
        fn visit_roots(&mut self, visitor: &mut dyn SlotVisitor) {
            for v in &mut self.0 {
                visitor.visit_value(v);
            }
        }
    }

    #[test]
    fn nursery_alloc_minor_and_major_gc_preserve_live_graph() {
        let mut heap = Heap::new(8 * 1024 * 1024).unwrap();
        let mut roots = VecRoots(Vec::new());

        // Allocate an object with 2 inline slots: slot0 = Smi(42), slot1 = BoxedDouble(3.5)
        let bd = heap.alloc_gc(16, &mut roots).unwrap();
        unsafe {
            let p = heap.ptr_to_raw(bd) as *mut BoxedDoubleCell;
            (*p).header = CellHeader::new(CellKind::BoxedDouble, 0, 0, 0);
            (*p).value = 3.5;
        }
        roots.0.push(Value::from_cell(bd));

        let obj = heap.alloc_gc(object_size(2), &mut roots).unwrap();
        let bd_now = roots.0.pop().unwrap().as_ptr().unwrap();
        unsafe {
            let p = heap.ptr_to_raw(obj) as *mut ObjectCell;
            (*p).header = CellHeader::new(CellKind::Object, 0, 2, 7);
            (*p).overflow = HeapPtr32::NULL;
            (*p).proto = HeapPtr32::NULL;
            let slots = (p as *mut u8).add(16) as *mut SmallValue;
            *slots.add(0) = SmallValue::from_smi(42).unwrap();
            *slots.add(1) = SmallValue::from_boxed_double(bd_now);
        }
        roots.0.push(Value::from_object(obj));

        // Trigger minor GC + major GC and verify object + boxed double survive intact!
        heap.collect_minor(&mut roots).unwrap();
        assert!(heap.minor_gcs >= 1);
        heap.collect_major(&mut roots).unwrap();
        assert!(heap.major_gcs >= 1);

        let moved = roots.0[0].as_ptr().unwrap();
        unsafe {
            let p = heap.ptr_to_raw(moved) as *const ObjectCell;
            assert_eq!((*p).header.extra, 7);
            let slots = (p as *const u8).add(16) as *const SmallValue;
            assert_eq!((*slots.add(0)).as_smi(), Some(42));
            let bd_ptr = (*slots.add(1)).as_ptr().unwrap();
            let bd_cell = &*(heap.ptr_to_raw(bd_ptr) as *const BoxedDoubleCell);
            assert_eq!(bd_cell.value, 3.5);
        }
    }

    #[test]
    fn host_arena_strings_copy_on_promote_and_release_cleanly() {
        let mut heap = Heap::new(8 * 1024 * 1024).unwrap();
        let (ept_handle, len) = heap
            .host_arena_push_bytes(b"caltrain_express".to_vec().into_boxed_slice())
            .unwrap();

        let mut roots = VecRoots(Vec::new());
        let s = heap
            .alloc_gc(core::mem::size_of::<StringExternalCell>(), &mut roots)
            .unwrap();
        unsafe {
            let cell = heap.ptr_to_raw(s) as *mut StringExternalCell;
            (*cell).header =
                CellHeader::new(CellKind::StringExternal, FLAG_HOST_ARENA, 0, len as u32);
            (*cell).hash = 0x1234;
            (*cell).ext_id = 0;
            (*cell).ept_handle = ept_handle;
            (*cell).ept_pad = 0;
            (*cell).byte_len = len as u32;
            (*cell).pad = 0;
        }
        roots.0.push(Value::from_string(s));

        // End turn -> copy-on-promotes surviving HostArena string into old-gen StringInline, then frees HostArena!
        heap.end_host_arena(&mut roots).unwrap();
        let promoted = roots.0[0].as_ptr().unwrap();
        unsafe {
            let cell = &*(heap.ptr_to_raw(promoted) as *const StringInlineCell);
            assert_eq!(cell.header.kind(), Some(CellKind::StringInline));
            assert_eq!(cell.byte_len as usize, len);
            let bytes = core::slice::from_raw_parts(
                heap.ptr_to_raw(promoted)
                    .add(core::mem::size_of::<StringInlineCell>()),
                len,
            );
            assert_eq!(bytes, b"caltrain_express");
        }
    }

    #[test]
    fn external_payload_swept_when_unreachable_and_cap_enforced() {
        let mut heap = Heap::new(4 * 1024 * 1024).unwrap();
        let mut roots = VecRoots(Vec::new());
        let (ext_id, _) = heap
            .alloc_external(vec![7u8; 2 * 1024 * 1024].into_boxed_slice(), EPT_KIND_BUFFER)
            .unwrap();
        assert!(heap.external_slice(ext_id).is_some());
        // Trying to exceed 4 MiB cap fails cleanly
        assert!(
            heap.alloc_external(vec![0u8; 3 * 1024 * 1024].into_boxed_slice(), EPT_KIND_BUFFER)
                .is_err()
        );
        // Major GC sweeps unrooted external payload, freeing space!
        heap.collect_major(&mut roots).unwrap();
        assert!(heap.external_slice(ext_id).is_none());
        assert!(
            heap.alloc_external(vec![1u8; 2 * 1024 * 1024].into_boxed_slice(), EPT_KIND_BUFFER)
                .is_ok()
        );
    }

    #[test]
    fn weakmap_ephemeron_fixpoint_retains_transitive_chain_and_clears_dead_key() {
        let mut heap = Heap::new(8 * 1024 * 1024).unwrap();
        let mut roots = VecRoots(Vec::new());

        let alloc_obj = |heap: &mut Heap, roots: &mut VecRoots, tag: u32| -> HeapPtr32 {
            let p = heap.alloc_gc(object_size(0), roots).unwrap();
            unsafe {
                let o = heap.ptr_to_raw(p) as *mut ObjectCell;
                (*o).header = CellHeader::new(CellKind::Object, 0, 0, tag);
                (*o).overflow = HeapPtr32::NULL;
                (*o).proto = HeapPtr32::NULL;
            }
            p
        };

        // k1 (rooted) -> k2 (only reachable via wm[k1]) -> val (only reachable via wm[k2])
        // k3 (unrooted) -> dead_val (unrooted)
        let k1 = alloc_obj(&mut heap, &mut roots, 101);
        roots.0.push(Value::from_object(k1));
        let k2 = alloc_obj(&mut heap, &mut roots, 102);
        roots.0.push(Value::from_object(k2));
        let val = alloc_obj(&mut heap, &mut roots, 103);
        roots.0.push(Value::from_object(val));
        let k3 = alloc_obj(&mut heap, &mut roots, 104);
        roots.0.push(Value::from_object(k3));
        let dead_val = alloc_obj(&mut heap, &mut roots, 105);
        roots.0.push(Value::from_object(dead_val));

        let entries = heap.alloc_gc(sv_array_size(6), &mut roots).unwrap();
        unsafe {
            let ea = heap.ptr_to_raw(entries) as *mut SmallValueArrayCell;
            (*ea).header = CellHeader::new(CellKind::SmallValueArray, FLAG_WEAK_ENTRIES, 0, 6);
            (*ea).len = 6;
            (*ea).pad = 0;
        }
        roots.0.push(Value::from_cell(entries));
        let wm = heap
            .alloc_gc(core::mem::size_of::<CollectionCell>(), &mut roots)
            .unwrap();

        let entries = roots.0.pop().unwrap().as_ptr().unwrap();
        let dead_val = roots.0.pop().unwrap().as_ptr().unwrap();
        let k3 = roots.0.pop().unwrap().as_ptr().unwrap();
        let val = roots.0.pop().unwrap().as_ptr().unwrap();
        let k2 = roots.0.pop().unwrap().as_ptr().unwrap();
        let k1 = roots.0[0].as_ptr().unwrap();
        // Keep ONLY k1 and wm rooted! k2, val, k3, dead_val are NOT directly rooted.
        roots.0.push(Value::from_object(wm));

        unsafe {
            let ea = heap.ptr_to_raw(entries) as *mut SmallValueArrayCell;
            let slots = (ea as *mut u8).add(16) as *mut SmallValue;
            // Put k2 -> val BEFORE k1 -> k2 to prove true multi-iteration fixpoint convergence!
            *slots.add(0) = SmallValue::from_object(k2);
            *slots.add(1) = SmallValue::from_object(val);
            *slots.add(2) = SmallValue::from_object(k1);
            *slots.add(3) = SmallValue::from_object(k2);
            *slots.add(4) = SmallValue::from_object(k3);
            *slots.add(5) = SmallValue::from_object(dead_val);

            let wc = heap.ptr_to_raw(wm) as *mut CollectionCell;
            (*wc).header = CellHeader::new(CellKind::WeakMap, 0, 0, 3);
            (*wc).proto = HeapPtr32::NULL;
            (*wc).entries = entries;
            (*wc).props = HeapPtr32::NULL;
            (*wc).clear_epoch = 0;
            (*wc).hash_table = HeapPtr32::NULL;
            (*wc).pad = 0;
        }

        // Run both minor and major GC!
        heap.collect_minor(&mut roots).unwrap();
        heap.collect_major(&mut roots).unwrap();

        let wm_now = roots.0[1].as_ptr().unwrap();
        unsafe {
            let wc = &*(heap.ptr_to_raw(wm_now) as *const CollectionCell);
            let ea = &*(heap.ptr_to_raw(wc.entries) as *const SmallValueArrayCell);
            let slots =
                (ea as *const SmallValueArrayCell as *const u8).add(16) as *const SmallValue;
            // Entry 0 (k2 -> val) and Entry 1 (k1 -> k2) MUST survive and point to valid cells!
            let k2_now = (*slots.add(0)).as_ptr().expect("k2 survives via k1");
            let val_now = (*slots.add(1)).as_ptr().expect("val survives via k2");
            let k1_now = (*slots.add(2)).as_ptr().expect("k1 rooted");
            assert_eq!(
                (*(heap.ptr_to_raw(k1_now) as *const ObjectCell))
                    .header
                    .extra,
                101
            );
            assert_eq!(
                (*(heap.ptr_to_raw(k2_now) as *const ObjectCell))
                    .header
                    .extra,
                102
            );
            assert_eq!(
                (*(heap.ptr_to_raw(val_now) as *const ObjectCell))
                    .header
                    .extra,
                103
            );
            // Entry 2 (k3 -> dead_val) MUST be tombstoned!
            assert_eq!(*slots.add(4), SmallValue::EMPTY);
            assert_eq!(*slots.add(5), SmallValue::EMPTY);
        }
    }

    #[test]
    fn snapshot_export_restore_rebinds_external_arraybuffer_and_typedarray_ptrs() {
        let mut heap = Heap::new(8 * 1024 * 1024).unwrap();
        let mut roots = VecRoots(Vec::new());
        let (ext_id, ept_h) = heap
            .alloc_external(vec![10u8, 20, 30, 40].into_boxed_slice(), EPT_KIND_BUFFER)
            .unwrap();

        let ab = heap
            .alloc_gc(core::mem::size_of::<ArrayBufferCell>(), &mut roots)
            .unwrap();
        unsafe {
            let c = heap.ptr_to_raw(ab) as *mut ArrayBufferCell;
            (*c).header = CellHeader::new(CellKind::ArrayBuffer, FLAG_EXTERNAL, 0, 4);
            (*c).ext_id = ext_id;
            (*c).proto = HeapPtr32::NULL;
            (*c).ept_handle = ept_h;
            (*c).ept_pad = 0;
            (*c).props = HeapPtr32::NULL;
            (*c).pad = 0;
        }
        roots.0.push(Value::from_object(ab));

        let ta = heap
            .alloc_gc(core::mem::size_of::<TypedArrayCell>(), &mut roots)
            .unwrap();
        let ab_now = roots.0[0].as_ptr().unwrap();
        unsafe {
            let c = heap.ptr_to_raw(ta) as *mut TypedArrayCell;
            (*c).header = CellHeader::new(CellKind::TypedArray, 0, TypedArrayKind::Uint8 as u16, 2);
            (*c).buffer = ab_now;
            (*c).byte_offset = 1;
            (*c).byte_len = 2;
            (*c).proto = HeapPtr32::NULL;
            (*c).ept_handle = ept_h;
            (*c).ept_pad = 0;
            (*c).props = HeapPtr32::NULL;
            (*c).pad = 0;
        }
        roots.0.push(Value::from_object(ta));

        heap.collect_major(&mut roots).unwrap();
        let tpl = heap.template_snapshot().to_vec();
        let (_, old_in_b, old_bytes) = heap.old_space_snapshot();
        let old_bytes = old_bytes.to_vec();
        let exts: Vec<ExternalPayload> = heap
            .externals_ref()
            .iter()
            .map(|e| ExternalPayload {
                data: e.data.clone(),
                used_len: e.used_len,
                marked: e.marked,
                live: e.live,
            })
            .collect();
        let ta_ptr = roots.0[1].as_ptr().unwrap();
        drop(heap); // Original external Box<[u8]> memory is now freed!

        let mut heap2 = Heap::new(8 * 1024 * 1024).unwrap();
        heap2
            .restore_snapshot_regions(&tpl, old_in_b, &old_bytes, exts)
            .unwrap();
        unsafe {
            let ta_cell = &*(heap2.ptr_to_raw(ta_ptr) as *const TypedArrayCell);
            let slice = heap2
                .ept
                .resolve_subslice(
                    ta_cell.ept_handle,
                    EPT_KIND_BUFFER,
                    ta_cell.byte_offset as usize,
                    2,
                )
                .unwrap();
            assert_eq!(slice, &[20u8, 30u8]);
        }
    }

    #[test]
    fn minor_gc_oom_during_remembered_set_recovers_via_major_gc() {
        let mut heap = Heap::new(8 * 1024 * 1024).unwrap();
        heap.gc_stress = false;
        let mut roots = VecRoots(Vec::new());

        // Allocate an object and promote it to old gen so it becomes a remembered container.
        let old_obj = heap.alloc_gc(object_size(2), &mut roots).unwrap();
        unsafe {
            let p = heap.ptr_to_raw(old_obj) as *mut ObjectCell;
            (*p).header = CellHeader::new(CellKind::Object, 0, 2, 11);
            (*p).overflow = HeapPtr32::NULL;
            (*p).proto = HeapPtr32::NULL;
            let slots = (p as *mut u8).add(16) as *mut SmallValue;
            *slots.add(0) = SmallValue::UNDEFINED;
            *slots.add(1) = SmallValue::UNDEFINED;
        }
        roots.0.push(Value::from_object(old_obj));
        heap.collect_minor(&mut roots).unwrap();
        let old_obj = roots.0[0].as_ptr().unwrap();
        assert!(!heap.is_nursery(old_obj));

        // Allocate two nursery boxed doubles and wire both into old_obj (triggering write barrier).
        let n1 = heap.alloc_gc(16, &mut roots).unwrap();
        let n2 = heap.alloc_gc(16, &mut roots).unwrap();
        assert!(heap.is_nursery(n1));
        assert!(heap.is_nursery(n2));
        unsafe {
            let b1 = heap.ptr_to_raw(n1) as *mut BoxedDoubleCell;
            (*b1).header = CellHeader::new(CellKind::BoxedDouble, 0, 0, 0);
            (*b1).value = 12.5;
            let b2 = heap.ptr_to_raw(n2) as *mut BoxedDoubleCell;
            (*b2).header = CellHeader::new(CellKind::BoxedDouble, 0, 0, 0);
            (*b2).value = 99.25;

            let p = heap.ptr_to_raw(old_obj) as *mut ObjectCell;
            let slots = (p as *mut u8).add(16) as *mut SmallValue;
            *slots.add(0) = SmallValue::from_boxed_double(n1);
            *slots.add(1) = SmallValue::from_boxed_double(n2);
        }
        heap.write_barrier_ptr(old_obj, n1);
        heap.write_barrier_ptr(old_obj, n2);
        // Also root n1 directly so minor GC evacuates n1 into old from-space before faulting on n2
        // during remembered-set scanning!
        roots.0.push(Value::from_cell(n1));

        heap.evac_fault = Some(gc::EvacFault::OnceAfter(1));
        let major_before = heap.major_gcs;
        heap.collect_minor(&mut roots).unwrap();
        assert_eq!(
            heap.major_gcs,
            major_before + 1,
            "minor GC OOM must fall back to major GC"
        );
        assert!(
            !heap.is_poisoned(),
            "successful major GC recovery must not poison heap"
        );

        // Verify remembered flag is cleared and all references resolve to live to-space cells.
        let old_now = roots.0[0].as_ptr().unwrap();
        let n1_root_now = roots.0[1].as_ptr().unwrap();
        unsafe {
            let p = heap.ptr_to_raw(old_now) as *const ObjectCell;
            assert_eq!((*p).header.flags() & FLAG_REMEMBERED, 0);
            assert_eq!((*p).header.extra, 11);
            let slots = (p as *const u8).add(16) as *const SmallValue;
            let slot0_ptr = (*slots.add(0)).as_ptr().unwrap();
            let slot1_ptr = (*slots.add(1)).as_ptr().unwrap();
            assert_eq!(
                slot0_ptr, n1_root_now,
                "nursery cell forwarded during aborted minor GC must resolve to the same to-space copy"
            );
            assert!(!heap.is_nursery(slot0_ptr));
            assert!(!heap.is_nursery(slot1_ptr));
            assert_eq!(
                (*(heap.ptr_to_raw(slot0_ptr) as *const BoxedDoubleCell)).value,
                12.5
            );
            assert_eq!(
                (*(heap.ptr_to_raw(slot1_ptr) as *const BoxedDoubleCell)).value,
                99.25
            );
        }
    }

    #[test]
    fn major_gc_oom_during_evacuation_preserves_source_and_poisons_heap() {
        let mut heap = Heap::new(8 * 1024 * 1024).unwrap();
        heap.gc_stress = false;
        let mut roots = VecRoots(Vec::new());

        // Root 0: plain object in nursery.
        let obj = heap.alloc_gc(object_size(0), &mut roots).unwrap();
        unsafe {
            let p = heap.ptr_to_raw(obj) as *mut ObjectCell;
            (*p).header = CellHeader::new(CellKind::Object, 0, 0, 1);
            (*p).overflow = HeapPtr32::NULL;
            (*p).proto = HeapPtr32::NULL;
        }
        roots.0.push(Value::from_object(obj));

        // Root 1: ArrayBuffer owning an external payload.
        let (ext_id, ext_h) = heap
            .alloc_external(vec![0xABu8; 32 * 1024].into_boxed_slice(), EPT_KIND_BUFFER)
            .unwrap();
        let ab = heap
            .alloc_gc(core::mem::size_of::<ArrayBufferCell>(), &mut roots)
            .unwrap();
        unsafe {
            let c = heap.ptr_to_raw(ab) as *mut ArrayBufferCell;
            (*c).header = CellHeader::new(CellKind::ArrayBuffer, FLAG_EXTERNAL, 0, 32 * 1024);
            (*c).ext_id = ext_id;
            (*c).proto = HeapPtr32::NULL;
            (*c).ept_handle = ext_h;
            (*c).ept_pad = 0;
            (*c).props = HeapPtr32::NULL;
            (*c).pad = 0;
        }
        roots.0.push(Value::from_object(ab));

        // Allow root 0 to evacuate, then fail root 1 during major GC evacuation.
        heap.evac_fault = Some(gc::EvacFault::StickyAfter(1));
        assert_eq!(heap.collect_major(&mut roots), Err(OutOfMemory));
        assert!(
            heap.is_poisoned(),
            "aborted major GC must terminally poison heap"
        );
        // Source state must NOT be discarded: external payload for unvisited root 1 stays live,
        // and nursery_ptr is clamped to nursery_end rather than reset to nursery_start.
        assert_eq!(
            heap.external_slice(ext_id).map(|s| s.len()),
            Some(32 * 1024),
            "externals must not be swept after partial evacuation OOM"
        );
        assert_eq!(heap.nursery_ptr, heap.nursery_end);

        // Every subsequent heap operation must fail closed with OutOfMemory / None.
        assert!(heap.try_alloc_nursery(16).is_none());
        assert_eq!(heap.alloc_gc(16, &mut roots), Err(OutOfMemory));
        assert_eq!(heap.alloc_template(16), Err(OutOfMemory));
        assert_eq!(heap.charge_aux(16), Err(OutOfMemory));
        assert_eq!(
            heap.alloc_external(vec![1u8; 64].into_boxed_slice(), EPT_KIND_BUFFER),
            Err(OutOfMemory)
        );
        assert_eq!(
            heap.alloc_external_gc(vec![1u8; 64].into_boxed_slice(), EPT_KIND_BUFFER, &mut roots),
            Err(OutOfMemory)
        );
        assert_eq!(heap.collect_minor(&mut roots), Err(OutOfMemory));
        assert_eq!(heap.collect_major(&mut roots), Err(OutOfMemory));
        assert_eq!(heap.end_host_arena(&mut roots), Err(OutOfMemory));
    }

    #[test]
    fn host_arena_large_string_promotion_oom_poisons_heap_without_sweeping_externals() {
        let mut heap = Heap::new(4 * 1024 * 1024).unwrap();
        heap.gc_stress = false;
        let mut roots = VecRoots(Vec::new());

        // Root 0: small object that evacuates first.
        let obj = heap.alloc_gc(object_size(0), &mut roots).unwrap();
        unsafe {
            let p = heap.ptr_to_raw(obj) as *mut ObjectCell;
            (*p).header = CellHeader::new(CellKind::Object, 0, 0, 5);
            (*p).overflow = HeapPtr32::NULL;
            (*p).proto = HeapPtr32::NULL;
        }
        roots.0.push(Value::from_object(obj));

        // Root 1: HostArena string >16 KiB whose promotion requires fresh external storage.
        let large_bytes = vec![b'a'; 1536 * 1024];
        let (arena_h, arena_len) = heap
            .host_arena_push_bytes(large_bytes.into_boxed_slice())
            .unwrap();
        let s = heap
            .alloc_gc(core::mem::size_of::<StringExternalCell>(), &mut roots)
            .unwrap();
        unsafe {
            let cell = heap.ptr_to_raw(s) as *mut StringExternalCell;
            (*cell).header = CellHeader::new(
                CellKind::StringExternal,
                FLAG_HOST_ARENA,
                0,
                arena_len as u32,
            );
            (*cell).hash = 0;
            (*cell).ext_id = 0;
            (*cell).ept_handle = arena_h;
            (*cell).ept_pad = 0;
            (*cell).byte_len = arena_len as u32;
            (*cell).pad = 0;
        }
        roots.0.push(Value::from_string(s));

        // Root 2: live external ArrayBuffer that pushes charged_bytes close to the 4 MiB cap
        // so promoting Root 1's 1.5 MiB HostArena string fails with OutOfMemory at gc.rs:930.
        let (ext_id, ext_h) = heap
            .alloc_external(vec![0x55u8; 2 * 1024 * 1024].into_boxed_slice(), EPT_KIND_BUFFER)
            .unwrap();
        let ab = heap
            .alloc_gc(core::mem::size_of::<ArrayBufferCell>(), &mut roots)
            .unwrap();
        unsafe {
            let c = heap.ptr_to_raw(ab) as *mut ArrayBufferCell;
            (*c).header = CellHeader::new(
                CellKind::ArrayBuffer,
                FLAG_EXTERNAL,
                0,
                (2 * 1024 * 1024) as u32,
            );
            (*c).ext_id = ext_id;
            (*c).proto = HeapPtr32::NULL;
            (*c).ept_handle = ext_h;
            (*c).ept_pad = 0;
            (*c).props = HeapPtr32::NULL;
            (*c).pad = 0;
        }
        roots.0.push(Value::from_object(ab));

        // Ending the host arena triggers minor GC -> OOM -> major GC -> OOM mid-evacuation!
        assert_eq!(heap.end_host_arena(&mut roots), Err(OutOfMemory));
        assert!(heap.is_poisoned());
        assert!(
            heap.external_slice(ext_id).is_some(),
            "live external payload of unvisited root must not be swept on failed evacuation"
        );
        assert_eq!(heap.alloc_gc(16, &mut roots), Err(OutOfMemory));
    }

    #[test]
    fn external_freelist_reuses_slots_and_string_slice_survives_gc() {
        let mut heap = Heap::new(16 * 1024 * 1024).unwrap();
        let mut roots = VecRoots(Vec::new());

        // Exercise O(1) external freelist reuse & trailing-slot compaction across major GC.
        let (id0, _) = heap
            .alloc_external_gc(vec![1u8; 8].into_boxed_slice(), EPT_KIND_BUFFER, &mut roots)
            .unwrap();
        let (id1, _) = heap
            .alloc_external_gc(vec![2u8; 8].into_boxed_slice(), EPT_KIND_BUFFER, &mut roots)
            .unwrap();
        heap.release_external(id0);
        let (id_reused, _) = heap
            .alloc_external_gc(vec![3u8; 8].into_boxed_slice(), EPT_KIND_BUFFER, &mut roots)
            .unwrap();
        assert_eq!(id_reused, id0, "freelist must reuse released slot in O(1)");
        heap.release_external(id1);
        heap.collect_major(&mut roots).unwrap();
        assert!(
            heap.externals_ref().is_empty(),
            "dead externals must be trimmed on major GC"
        );

        // Exercise StringSliceCell pointing into a HostArena parent across arena promotion + major GC.
        let payload =
            b"0123456789abcdef_hello_zero_copy_string_slice_payload_0123456789abcdef_tail";
        let (p_h, p_len) = heap.host_arena_push_slice(payload).unwrap();
        let parent = heap
            .alloc_gc(core::mem::size_of::<StringExternalCell>(), &mut roots)
            .unwrap();
        unsafe {
            let cell = heap.ptr_to_raw(parent) as *mut StringExternalCell;
            (*cell).header =
                CellHeader::new(CellKind::StringExternal, FLAG_HOST_ARENA, 0, p_len as u32);
            (*cell).hash = 0;
            (*cell).ext_id = 0;
            (*cell).ept_handle = p_h;
            (*cell).ept_pad = 0;
            (*cell).byte_len = p_len as u32;
            (*cell).pad = 0;
        }
        roots.0.push(Value::from_string(parent));
        let slice = heap
            .alloc_gc(core::mem::size_of::<StringSliceCell>(), &mut roots)
            .unwrap();
        let parent_live = roots.0.pop().unwrap().as_ptr().unwrap();
        unsafe {
            let sc = heap.ptr_to_raw(slice) as *mut StringSliceCell;
            (*sc).header = CellHeader::new(CellKind::StringSlice, 0, 0, 64);
            (*sc).hash = 0;
            (*sc).byte_offset = 6;
            (*sc).byte_len = 64;
            (*sc).parent = parent_live;
        }
        heap.write_barrier_ptr(slice, parent_live);
        roots.0.push(Value::from_string(slice));

        heap.end_host_arena(&mut roots).unwrap();
        heap.collect_major(&mut roots).unwrap();
        let slice_live = roots.0[0].as_ptr().unwrap();
        unsafe {
            let sc = &*(heap.ptr_to_raw(slice_live) as *const StringSliceCell);
            assert_eq!(sc.header.kind(), Some(CellKind::StringSlice));
            let p_raw = heap.ptr_to_raw(sc.parent);
            let phdr = *(p_raw as *const CellHeader);
            assert_eq!(phdr.kind(), Some(CellKind::StringInline));
            let bytes = core::slice::from_raw_parts(
                p_raw.add(core::mem::size_of::<StringInlineCell>() + sc.byte_offset as usize),
                sc.byte_len as usize,
            );
            assert_eq!(bytes, &payload[6..70]);
        }
    }

    #[test]
    fn remember_container_budget_overflow_escalates_to_major_gc() {
        let cap = 4 * 1024 * 1024;
        let mut heap = Heap::new(cap).unwrap();
        heap.gc_stress = false;
        let mut roots = VecRoots(Vec::new());

        // 1. Live old-gen container.
        let live_old = heap.alloc_gc(object_size(2), &mut roots).unwrap();
        unsafe {
            let p = heap.ptr_to_raw(live_old) as *mut ObjectCell;
            (*p).header = CellHeader::new(CellKind::Object, 0, 2, 7);
            (*p).overflow = HeapPtr32::NULL;
            (*p).proto = HeapPtr32::NULL;
            let slots = (p as *mut u8).add(16) as *mut SmallValue;
            *slots.add(0) = SmallValue::UNDEFINED;
            *slots.add(1) = SmallValue::UNDEFINED;
        }
        roots.0.push(Value::from_object(live_old));

        // 2. Allocate large old-gen chunks directly (`> nursery_size / 4`) so they sit in old-gen
        //    unrooted (reclaimable garbage) until < 256 KiB remain under `max_heap_bytes`, then run
        //    a minor GC to promote `live_old` and empty `remembered` (cap 0, charged 0).
        let big_bytes = 256 * 1024;
        while cap.saturating_sub(heap.charged_bytes()) > big_bytes + 64 * 1024 {
            let chunk = heap.alloc_gc(string_inline_size(big_bytes), &mut roots).unwrap();
            assert!(!heap.is_nursery(chunk));
            unsafe {
                let s = heap.ptr_to_raw(chunk) as *mut StringInlineCell;
                (*s).header = CellHeader::new(CellKind::StringInline, 0, 0, big_bytes as u32);
                (*s).hash = 0;
                (*s).byte_len = big_bytes as u32;
            }
        }
        heap.collect_minor(&mut roots).unwrap();
        let live_old = roots.0[0].as_ptr().unwrap();
        assert!(!heap.is_nursery(live_old));

        // Top up nursery so remaining headroom is < 1024 bytes (cannot charge a 256-entry remembered vec).
        let n_live = heap.alloc_gc(16, &mut roots).unwrap();
        assert!(heap.is_nursery(n_live));
        unsafe {
            let b = heap.ptr_to_raw(n_live) as *mut BoxedDoubleCell;
            (*b).header = CellHeader::new(CellKind::BoxedDouble, 0, 0, 0);
            (*b).value = 42.25;
            let p = heap.ptr_to_raw(live_old) as *mut ObjectCell;
            let slots = (p as *mut u8).add(16) as *mut SmallValue;
            *slots.add(0) = SmallValue::from_boxed_double(n_live);
        }
        while cap.saturating_sub(heap.charged_bytes()) >= 512 {
            let pad_bytes = 240;
            let pad = heap.try_alloc_nursery(string_inline_size(pad_bytes)).unwrap();
            unsafe {
                let s = heap.ptr_to_raw(pad) as *mut StringInlineCell;
                (*s).header = CellHeader::new(CellKind::StringInline, 0, 0, pad_bytes as u32);
                (*s).hash = 0;
                (*s).byte_len = pad_bytes as u32;
            }
        }
        assert!(cap.saturating_sub(heap.charged_bytes()) < 1024);

        // 3. Write barrier cannot charge 1024 B for `remembered`: must flag overflow instead of OOM.
        heap.write_barrier_ptr(live_old, n_live);
        assert!(heap.remembered_overflow, "must flag remembered_overflow when aux charge fails");
        assert!(!heap.is_poisoned(), "remember_container must not poison heap before major GC");
        assert!(heap.try_alloc_nursery(16).is_none(), "nursery fast path must yield to GC on overflow");

        // 4. Next allocation triggers major GC, reclaims dead old-gen garbage, and preserves `n_live`!
        let major_before = heap.major_gcs;
        let fresh = heap.alloc_gc(16, &mut roots).unwrap();
        assert!(!fresh.is_null());
        assert_eq!(heap.major_gcs, major_before + 1);
        assert!(!heap.remembered_overflow);
        assert!(!heap.is_poisoned());
        let old_now = roots.0[0].as_ptr().unwrap();
        unsafe {
            let p = heap.ptr_to_raw(old_now) as *const ObjectCell;
            let slots = (p as *const u8).add(16) as *const SmallValue;
            let child = (*slots.add(0)).as_ptr().unwrap();
            let b = heap.ptr_to_raw(child) as *const BoxedDoubleCell;
            assert_eq!((*b).header.kind(), Some(CellKind::BoxedDouble));
            assert_eq!((*b).value, 42.25);
        }
    }
}
