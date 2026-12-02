//! iOS-safe contiguous `cage_base + offset32` heap, STW generational GC, >16 KiB external
//! payloads, and `HostArena` copy-on-promotion.
//!
//! @ref LLP 0001#32-ios-safe-heap-cage-and-stop-the-world-generational-gc — cage & generational GC

pub mod cage;
pub mod cell;
pub mod gc;

pub use cell::{
    ArrayBufferCell, ArrayCell, BigIntCell, BoxedDoubleCell, CellHeader, CellKind, ClosureCell,
    CollectionCell, DoubleArrayCell, ElementsKind, FLAG_COW, FLAG_EXTERNAL, FLAG_FORWARDED,
    FLAG_HOST_ARENA, FLAG_MARKED, FLAG_REMEMBERED, FLAG_TWO_BYTE, FLAG_WEAK_ENTRIES, NativeFnCell,
    ObjectCell, PromiseCell, ProxyCell, RegExpCell, SmallValueArrayCell, StringExternalCell,
    StringInlineCell, TypedArrayCell, TypedArrayKind, UpvalCell, align8, cell_byte_size,
    closure_size, double_array_size, object_size, string_inline_size, sv_array_size,
};
pub use gc::{
    DEFAULT_MAX_HEAP_BYTES, DEFAULT_NURSERY_BYTES, ExternalPayload, Heap, HostArena,
    LARGE_PAYLOAD_THRESHOLD, OutOfMemory, RootVisitor, SlotVisitor, TEMPLATE_END,
};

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
        let (raw_ptr, len) = heap
            .begin_host_arena()
            .push_bytes(b"caltrain_express".to_vec().into_boxed_slice());

        let mut roots = VecRoots(Vec::new());
        let s = heap
            .alloc_gc(core::mem::size_of::<StringExternalCell>(), &mut roots)
            .unwrap();
        unsafe {
            let cell = heap.ptr_to_raw(s) as *mut StringExternalCell;
            (*cell).header = CellHeader::new(CellKind::StringExternal, FLAG_HOST_ARENA, 0, len as u32);
            (*cell).hash = 0x1234;
            (*cell).ext_id = 0;
            (*cell).data_ptr = raw_ptr;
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
                heap.ptr_to_raw(promoted).add(core::mem::size_of::<StringInlineCell>()),
                len,
            );
            assert_eq!(bytes, b"caltrain_express");
        }
    }

    #[test]
    fn external_payload_swept_when_unreachable_and_cap_enforced() {
        let mut heap = Heap::new(4 * 1024 * 1024).unwrap();
        let mut roots = VecRoots(Vec::new());
        let (ext_id, _) = heap.alloc_external(vec![7u8; 2 * 1024 * 1024].into_boxed_slice()).unwrap();
        assert!(heap.external_slice(ext_id).is_some());
        // Trying to exceed 4 MiB cap fails cleanly
        assert!(heap.alloc_external(vec![0u8; 3 * 1024 * 1024].into_boxed_slice()).is_err());
        // Major GC sweeps unrooted external payload, freeing space!
        heap.collect_major(&mut roots).unwrap();
        assert!(heap.external_slice(ext_id).is_none());
        assert!(heap.alloc_external(vec![1u8; 2 * 1024 * 1024].into_boxed_slice()).is_ok());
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
            (*wc).pad = 0;
        }

        // Run both minor and major GC!
        heap.collect_minor(&mut roots).unwrap();
        heap.collect_major(&mut roots).unwrap();

        let wm_now = roots.0[1].as_ptr().unwrap();
        unsafe {
            let wc = &*(heap.ptr_to_raw(wm_now) as *const CollectionCell);
            let ea = &*(heap.ptr_to_raw(wc.entries) as *const SmallValueArrayCell);
            let slots = (ea as *const SmallValueArrayCell as *const u8).add(16) as *const SmallValue;
            // Entry 0 (k2 -> val) and Entry 1 (k1 -> k2) MUST survive and point to valid cells!
            let k2_now = (*slots.add(0)).as_ptr().expect("k2 survives via k1");
            let val_now = (*slots.add(1)).as_ptr().expect("val survives via k2");
            let k1_now = (*slots.add(2)).as_ptr().expect("k1 rooted");
            assert_eq!((*(heap.ptr_to_raw(k1_now) as *const ObjectCell)).header.extra, 101);
            assert_eq!((*(heap.ptr_to_raw(k2_now) as *const ObjectCell)).header.extra, 102);
            assert_eq!((*(heap.ptr_to_raw(val_now) as *const ObjectCell)).header.extra, 103);
            // Entry 2 (k3 -> dead_val) MUST be tombstoned!
            assert_eq!(*slots.add(4), SmallValue::EMPTY);
            assert_eq!(*slots.add(5), SmallValue::EMPTY);
        }
    }

    #[test]
    fn snapshot_export_restore_rebinds_external_arraybuffer_and_typedarray_ptrs() {
        let mut heap = Heap::new(8 * 1024 * 1024).unwrap();
        let mut roots = VecRoots(Vec::new());
        let (ext_id, ptr) = heap.alloc_external(vec![10u8, 20, 30, 40].into_boxed_slice()).unwrap();

        let ab = heap
            .alloc_gc(core::mem::size_of::<ArrayBufferCell>(), &mut roots)
            .unwrap();
        unsafe {
            let c = heap.ptr_to_raw(ab) as *mut ArrayBufferCell;
            (*c).header = CellHeader::new(CellKind::ArrayBuffer, FLAG_EXTERNAL, 0, 4);
            (*c).ext_id = ext_id;
            (*c).pad = 0;
            (*c).data_ptr = ptr;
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
            (*c).data_ptr = ptr.add(1);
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
            let slice = core::slice::from_raw_parts(ta_cell.data_ptr, 2);
            assert_eq!(slice, &[20u8, 30u8]);
        }
    }
}
