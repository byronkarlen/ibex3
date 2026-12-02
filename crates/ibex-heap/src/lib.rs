//! iOS-safe contiguous `cage_base + offset32` heap, STW generational GC, >16 KiB external
//! payloads, and `HostArena` copy-on-promotion.
//!
//! @ref LLP 0001#32-ios-safe-heap-cage-and-stop-the-world-generational-gc — cage & generational GC

pub mod cage;
pub mod cell;
pub mod gc;

pub use cell::{
    ArrayBufferCell, ArrayCell, BoxedDoubleCell, CellHeader, CellKind, ClosureCell,
    DoubleArrayCell, ElementsKind, FLAG_COW, FLAG_EXTERNAL, FLAG_FORWARDED, FLAG_HOST_ARENA,
    FLAG_MARKED, FLAG_TWO_BYTE, NativeFnCell, ObjectCell, SmallValueArrayCell, StringExternalCell,
    StringInlineCell, TypedArrayCell, TypedArrayKind, UpvalCell, align8, cell_byte_size,
    closure_size, double_array_size, object_size, string_inline_size, sv_array_size,
};
pub use gc::{
    DEFAULT_MAX_HEAP_BYTES, DEFAULT_NURSERY_BYTES, Heap, HostArena, LARGE_PAYLOAD_THRESHOLD,
    OutOfMemory, RootVisitor, SlotVisitor, TEMPLATE_END,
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
}
