use ibex_heap::TypedArrayKind;
use ibex_seam::ffi::{
    IbexRowMeta, IbexSlabHeader, ibex_bytes_len, ibex_bytes_ptr, ibex_bytes_release,
    ibex_bytes_retain, ibex_frame_byte_len, ibex_frame_elem_kind, ibex_frame_ptr,
    ibex_frame_release, ibex_frame_retain, ibex_frame_used_elems, ibex_slab_bytes_len,
    ibex_slab_bytes_ptr, ibex_slab_from_bytes, ibex_slab_header, ibex_slab_release,
    ibex_slab_retain, ibex_slab_row_meta, ibex_slab_string_pool_len, ibex_slab_string_pool_ptr,
    into_ffi_bytes, into_ffi_frame, into_ffi_slab,
};
use ibex_seam::{
    DEFAULT_DECODE_BUDGET_BYTES, FrameBufferPool, SLAB_FLAG_ASCII_ONLY, SharedBytes,
    SlabFieldKind, StringOffsetMode, TypedSlabBuilder, TypedSlabSchema,
};
use ibex_vm::{Vm, VmConfig};

#[test]
fn ffi_zero_copy_pointer_identity_for_bytes_slab_and_frame_recycling() {
    // 1) SharedBytes C-ABI: zero-copy pointer identity across retain/release.
    let shared = SharedBytes::from_slice(b"exact3-zero-copy-swift-kotlin");
    let rust_ptr = shared.as_ptr();
    let h1 = into_ffi_bytes(shared);
    unsafe {
        let h2 = ibex_bytes_retain(h1);
        assert_eq!(ibex_bytes_ptr(h1), rust_ptr);
        assert_eq!(ibex_bytes_ptr(h2), rust_ptr);
        assert_eq!(ibex_bytes_len(h2), 29);
        ibex_bytes_release(h1);
        let slice = core::slice::from_raw_parts(ibex_bytes_ptr(h2), ibex_bytes_len(h2));
        assert_eq!(slice, b"exact3-zero-copy-swift-kotlin");
        ibex_bytes_release(h2);
        // Null-safe no-ops.
        assert!(ibex_bytes_retain(core::ptr::null()).is_null());
        assert!(ibex_bytes_ptr(core::ptr::null()).is_null());
        assert_eq!(ibex_bytes_len(core::ptr::null()), 0);
        ibex_bytes_release(core::ptr::null_mut());
    }

    // 2) TypedSlab C-ABI: open directly from SharedBytes with zero copy, read header/row_meta/pool.
    let schema = TypedSlabSchema::new(
        0xCAFE,
        vec![
            ("id".into(), SlabFieldKind::Str, false),
            ("ts".into(), SlabFieldKind::I64, false),
        ],
    )
    .unwrap();
    let mut b = TypedSlabBuilder::new(
        &schema,
        99,
        1,
        StringOffsetMode::Utf8Bytes,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    b.begin_row(0x1234, 7, 0).unwrap();
    b.set_str(0, "msg-ffi-0").unwrap();
    b.set_i64(1, 1_733_270_400).unwrap();
    b.finish_row().unwrap();
    let slab = b.finish().unwrap();
    let slab_ptr = slab.as_bytes().as_ptr();
    let pool_ptr = slab.string_pool_bytes().as_ptr();

    let h_bytes = into_ffi_bytes(slab.as_shared_bytes().clone());
    let h_slab_direct = into_ffi_slab(slab);
    unsafe {
        let h_slab_from_bytes = ibex_slab_from_bytes(h_bytes, 0);
        assert!(!h_slab_from_bytes.is_null());
        // Exact same underlying allocation pointer across Rust, SharedBytes, and FFI TypedSlab!
        assert_eq!(ibex_slab_bytes_ptr(h_slab_direct), slab_ptr);
        assert_eq!(ibex_slab_bytes_ptr(h_slab_from_bytes), slab_ptr);
        assert_eq!(
            ibex_slab_bytes_len(h_slab_direct),
            ibex_slab_bytes_len(h_slab_from_bytes)
        );
        assert_eq!(ibex_slab_string_pool_ptr(h_slab_from_bytes), pool_ptr);
        let pool_slice = core::slice::from_raw_parts(
            ibex_slab_string_pool_ptr(h_slab_from_bytes),
            ibex_slab_string_pool_len(h_slab_from_bytes),
        );
        assert_eq!(pool_slice, b"msg-ffi-0");

        let mut hdr = IbexSlabHeader::default();
        assert_eq!(ibex_slab_header(h_slab_from_bytes, &mut hdr), 1);
        assert_eq!(hdr.schema_id, 0xCAFE);
        assert_eq!(hdr.slab_id, 99);
        assert_eq!(hdr.row_count, 1);
        assert_eq!(hdr.row_stride % 8, 0);
        assert_ne!(hdr.flags & SLAB_FLAG_ASCII_ONLY, 0);

        let mut meta = IbexRowMeta::default();
        assert_eq!(ibex_slab_row_meta(h_slab_from_bytes, 0, &mut meta), 1);
        assert_eq!(meta.key_hash, 0x1234);
        assert_eq!(meta.row_rev, 7);
        assert_eq!(ibex_slab_row_meta(h_slab_from_bytes, 1, &mut meta), 0);

        let h_slab_clone = ibex_slab_retain(h_slab_from_bytes);
        assert_eq!(ibex_slab_bytes_ptr(h_slab_clone), slab_ptr);
        ibex_slab_release(h_slab_clone);
        ibex_slab_release(h_slab_from_bytes);
        ibex_slab_release(h_slab_direct);
        ibex_bytes_release(h_bytes);
    }

    // 3) PublishedFrame C-ABI: releasing final C-ABI handle recycles buffer straight back to FrameBufferPool!
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let pool = FrameBufferPool::new(20, 4);
    let writer = pool
        .acquire_writer(&mut vm, TypedArrayKind::Float32, 16, true)
        .unwrap();
    let frame = pool.publish(&mut vm, writer, 16).unwrap();
    let frame_ptr = frame.as_ptr();
    assert_eq!(pool.idle_count(), 0);

    let fh1 = into_ffi_frame(frame);
    unsafe {
        let fh2 = ibex_frame_retain(fh1);
        assert_eq!(ibex_frame_ptr(fh1), frame_ptr);
        assert_eq!(ibex_frame_ptr(fh2), frame_ptr);
        assert_eq!(ibex_frame_byte_len(fh2), 64);
        assert_eq!(ibex_frame_used_elems(fh2), 16);
        assert_eq!(ibex_frame_elem_kind(fh2), TypedArrayKind::Float32 as u16);

        ibex_frame_release(fh1);
        assert_eq!(pool.idle_count(), 0); // Still held by fh2!
        ibex_frame_release(fh2);
        assert_eq!(pool.idle_count(), 1); // Returned to pool on final release!
    }
}
