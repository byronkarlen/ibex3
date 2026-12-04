use ibex_compile::{CompileOptions, compile_source};
use ibex_heap::TypedArrayKind;
use ibex_seam::{
    DEFAULT_DECODE_BUDGET_BYTES, FrameBufferPool, HandleError, HandleTable, OpaqueHandleBrand,
    OpaqueHandleId, RingSlab, SharedBytes, SlabFieldKind, StringOffsetMode, TypedSlabBuilder,
    TypedSlabSchema, as_bytes, mint_opaque_handle_js, read_opaque_handle_js, set_plain_prop,
};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};
use std::time::Instant;

fn eval_js(vm: &mut Vm, body: &str) -> Value {
    let src = format!("globalThis.__res = (function() {{\n{body}\n}})();");
    let bc = compile_source(&src, &CompileOptions::default()).expect("compile");
    vm.run_module(bc).expect("run_module");
    vm.get_global("__res")
}

#[test]
fn frame_buffer_120hz_ping_pong_zero_alloc_and_detach_on_publish() {
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let pool = FrameBufferPool::new(10, 4);

    // Pre-compile a hot JS frame-writer function that populates 256 f32 transforms (64 entities * 4 floats).
    eval_js(
        &mut vm,
        r#"
        globalThis.__writeFrame = function(buf, frameIdx) {
            for (let i = 0; i < 256; i++) {
                buf[i] = frameIdx * 1000 + i;
            }
            return 256;
        };
        "#,
    );

    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let mut retained_ta = Value::UNDEFINED;
    let mut times_us = Vec::with_capacity(240);

    for frame in 0..240usize {
        let t0 = Instant::now();
        let writer = pool
            .acquire_writer(&mut vm, TypedArrayKind::Float32, 256, false)
            .expect("acquire_writer");
        let ta = writer.js_typed_array(&vm).expect("js_typed_array");
        set_plain_prop(&mut vm, g, "__fb", ta).unwrap();

        let used_v = eval_js(&mut vm, &format!("return __writeFrame(__fb, {frame});"));
        let used = used_v.as_f64().unwrap() as usize;

        if frame == 0 {
            retained_ta = vm.get_global("__fb");
        }
        let published = pool.publish(&mut vm, writer, used).expect("publish");
        times_us.push(t0.elapsed().as_secs_f64() * 1_000_000.0);

        // Immediately after publish(), the JS writer view MUST be deterministically detached (byteLength === 0).
        let detached_len = eval_js(&mut vm, "return __fb.buffer.byteLength;").as_f64();
        assert_eq!(detached_len, Some(0.0));

        // Verify zero-copy f32 slice values match JS writes.
        let slice = published.as_f32_slice().expect("aligned f32 slice");
        assert_eq!(slice.len(), 256);
        assert_eq!(slice[0], (frame * 1000) as f32);
        assert_eq!(slice[255], (frame * 1000 + 255) as f32);

        // Dropping `published` returns the Box<[u8]> straight back to `pool`!
        drop(published);
    }

    assert_eq!(as_bytes(&vm, retained_ta), Some(&[][..]));
    // Single buffer reused across all 240 frames: 1 OS allocation, 239 recycles!
    assert_eq!(pool.allocation_count(), 1);
    assert_eq!(pool.recycle_count(), 239);
    assert_eq!(pool.idle_count(), 1);

    times_us.sort_by(|a, b| a.total_cmp(b));
    eprintln!(
        "FrameBuffer 120Hz 256x f32 ping-pong median: {:.1} us (allocs={}, recycles={})",
        times_us[times_us.len() / 2],
        pool.allocation_count(),
        pool.recycle_count(),
    );
}

#[test]
fn frame_buffer_double_buffered_cross_thread_consumer() {
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let pool = FrameBufferPool::new(11, 4);
    let g = Value::from_object(vm.roots.intrinsics.global_obj);

    // Frame A held alive on a background consumer thread while JS writes Frame B!
    let w1 = pool
        .acquire_writer(&mut vm, TypedArrayKind::Uint32, 64, true)
        .unwrap();
    let ta1 = w1.js_typed_array(&vm).unwrap();
    set_plain_prop(&mut vm, g, "__u", ta1).unwrap();
    eval_js(&mut vm, "for (let i = 0; i < 64; i++) __u[i] = i + 100;");
    let f1 = pool.publish(&mut vm, w1, 64).unwrap();

    let consumer = std::thread::spawn(move || {
        let s = f1.as_u32_slice().unwrap();
        assert_eq!(s[0], 100);
        assert_eq!(s[63], 163);
        s.iter().copied().sum::<u32>()
    });

    // While consumer thread owns f1, acquire second ping-pong buffer f2 on VM thread.
    let w2 = pool
        .acquire_writer(&mut vm, TypedArrayKind::Uint32, 64, true)
        .unwrap();
    let ta2 = w2.js_typed_array(&vm).unwrap();
    set_plain_prop(&mut vm, g, "__u", ta2).unwrap();
    eval_js(&mut vm, "for (let i = 0; i < 64; i++) __u[i] = i + 200;");
    let f2 = pool.publish(&mut vm, w2, 64).unwrap();
    assert_eq!(f2.read_u32(0), Some(200));
    assert_eq!(f2.read_u32(63), Some(263));

    let sum = consumer.join().unwrap();
    assert_eq!(sum, (100u32..164).sum());
    drop(f2);

    assert_eq!(pool.allocation_count(), 2);
    assert_eq!(pool.idle_count(), 2);
}

#[test]
fn frame_buffer_multi_view_subarray_also_detaches_on_publish() {
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let pool = FrameBufferPool::new(12, 2);
    let g = Value::from_object(vm.roots.intrinsics.global_obj);

    let writer = pool
        .acquire_writer(&mut vm, TypedArrayKind::Float32, 32, true)
        .unwrap();
    let ta = writer.js_typed_array(&vm).unwrap();
    set_plain_prop(&mut vm, g, "__fbMain", ta).unwrap();

    // Guest JS creates a derived `.subarray` AND a second `Uint8Array` view on the same ArrayBuffer.
    eval_js(
        &mut vm,
        r#"
        globalThis.__fbSub = __fbMain.subarray(4, 12);
        globalThis.__fbAlias = new Uint8Array(__fbMain.buffer);
        __fbMain[4] = 123.5;
        "#,
    );

    let published = pool.publish(&mut vm, writer, 32).unwrap();
    assert_eq!(published.read_f32(4), Some(123.5));

    // ALL views (primary, subarray, and alias) MUST observe byteLength === 0 after publish!
    let check = eval_js(
        &mut vm,
        "return __fbMain.byteLength + ':' + __fbSub.byteLength + ':' + __fbAlias.byteLength + ':' + __fbMain.buffer.byteLength;",
    );
    assert_eq!(ibex_seam::as_str_cow(&vm, check).as_deref(), Some("0:0:0:0"));
    drop(published);
    assert_eq!(pool.idle_count(), 1);
}

#[test]
fn ring_slab_wraparound_and_atomic_backpressure() {
    let mut ring = RingSlab::new(16);
    assert!(ring.try_push(b"0123456789")); // 10 bytes
    assert_eq!(ring.len(), 10);
    assert_eq!(ring.available(), 6);
    // Atomic backpressure: 7 bytes does not fit -> refused with zero partial write!
    assert!(!ring.try_push(b"abcdefg"));
    assert_eq!(ring.len(), 10);

    let mut out = [0u8; 6];
    assert_eq!(ring.pop_into(&mut out), 6);
    assert_eq!(&out, b"012345");
    assert_eq!(ring.len(), 4);

    // Wrap around the end of the 16-byte buffer.
    assert!(ring.try_push(b"ABCDEFGHIJ")); // 10 bytes -> total 14
    let (front, back) = ring.readable_slices();
    let mut combined = Vec::new();
    combined.extend_from_slice(front);
    combined.extend_from_slice(back);
    assert_eq!(&combined, b"6789ABCDEFGHIJ");

    let mut drain = [0u8; 20];
    assert_eq!(ring.pop_into(&mut drain), 14);
    assert_eq!(&drain[..14], b"6789ABCDEFGHIJ");
    assert!(ring.is_empty());
}

#[test]
fn opaque_handle_unforgeable_partition_fenced_and_zero_byte_pipeline() {
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let brand = OpaqueHandleBrand::register_in_vm(&mut vm);

    // 1) Lossless 112-bit packing check (including high bits > 2^28).
    let high_id = OpaqueHandleId {
        id: 0xF123_4567,
        generation: 0xE89A_BCDE,
        tag: 0xBEEF,
        account_partition_epoch: 0xD765_4321,
    };
    let h_high = mint_opaque_handle_js(&mut vm, brand, high_id).unwrap();
    assert_eq!(
        read_opaque_handle_js(&vm, brand, h_high, Some(0xBEEF)),
        Ok(high_id)
    );
    assert_eq!(
        read_opaque_handle_js(&vm, brand, h_high, Some(0x1234)),
        Err(HandleError::WrongTag {
            expected: 0x1234,
            actual: 0xBEEF,
        })
    );

    // 2) Zero-byte-in-JS native pipeline with HandleTable + partition sign-out fence.
    const TAG_BLOB: u16 = 1;
    let mut table: HandleTable<SharedBytes> = HandleTable::new(1);
    let big_payload = SharedBytes::from_vec(vec![b'X'; 256 * 1024]);
    let raw_ptr = big_payload.as_ptr();
    let hid = table.insert(TAG_BLOB, big_payload);
    let charged_before = vm.heap.charged_bytes();

    let js_handle = mint_opaque_handle_js(&mut vm, brand, hid).unwrap();
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    set_plain_prop(&mut vm, g, "__blobHandle", js_handle).unwrap();

    // Confirm the 256 KiB payload did NOT enter the JS heap (only the tiny 32-byte frozen handle cell).
    assert!(vm.heap.charged_bytes() <= charged_before + 1024);

    // Guest JS sees a frozen, null-prototype, zero-property opaque token and CANNOT forge it!
    let reflection = eval_js(
        &mut vm,
        r#"
        const h = __blobHandle;
        const okKeys = Object.keys(h).length === 0 && Reflect.ownKeys(h).length === 0;
        const okFrozen = Object.isFrozen(h) && Object.getPrototypeOf(h) === null;
        let mutateFailed = false;
        try { "use strict"; h.x = 1; } catch (_) { mutateFailed = true; }
        globalThis.__forgedPlain = Object.freeze(Object.create(null));
        globalThis.__forgedProxy = new Proxy(h, {});
        return (okKeys && okFrozen && mutateFailed) ? "ok" : "bad";
        "#,
    );
    assert_eq!(ibex_seam::as_str_cow(&vm, reflection).as_deref(), Some("ok"));

    // Forged plain object and Proxy wrapper are rejected!
    let forged_plain = vm.get_global("__forgedPlain");
    let forged_proxy = vm.get_global("__forgedProxy");
    assert_eq!(
        read_opaque_handle_js(&vm, brand, forged_plain, Some(TAG_BLOB)),
        Err(HandleError::InvalidHandle)
    );
    assert_eq!(
        read_opaque_handle_js(&vm, brand, forged_proxy, Some(TAG_BLOB)),
        Err(HandleError::InvalidHandle)
    );

    // Passing authentic handle from JS back into Rust recovers the exact zero-copy SharedBytes!
    let roundtrip_h = vm.get_global("__blobHandle");
    let decoded_id = read_opaque_handle_js(&vm, brand, roundtrip_h, Some(TAG_BLOB)).unwrap();
    let blob_ref = table.get(decoded_id, Some(TAG_BLOB)).unwrap();
    assert_eq!(blob_ref.len(), 256 * 1024);
    assert_eq!(blob_ref.as_ptr(), raw_ptr);

    // Build a TypedSlab summary from the handle without bytes ever touching JS!
    let schema = TypedSlabSchema::new(
        77,
        vec![("size".into(), SlabFieldKind::U32, false)],
    )
    .unwrap();
    let mut sb = TypedSlabBuilder::new(
        &schema,
        1,
        1,
        StringOffsetMode::Utf8Bytes,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    sb.begin_row(1, 1, 0).unwrap();
    sb.set_u32(0, blob_ref.len() as u32).unwrap();
    sb.finish_row().unwrap();
    let slab = sb.finish().unwrap();
    assert_eq!(slab.row_view(&schema, 0).unwrap().get_u32(0), Some(256 * 1024));

    // Sign-out bumps account_partition_epoch -> instantaneously fences ALL outstanding handles!
    assert_eq!(table.live_count(), 1);
    let new_epoch = table.bump_partition_epoch();
    assert_eq!(new_epoch, 2);
    assert_eq!(table.live_count(), 0);
    assert_eq!(
        table.get(decoded_id, Some(TAG_BLOB)),
        Err(HandleError::PartitionFenced)
    );

    // Fresh handle in new epoch closes cleanly; double-close returns StaleGeneration.
    let hid2 = table.insert(TAG_BLOB, SharedBytes::from_slice(b"after-relogin"));
    assert_eq!(hid2.account_partition_epoch, 2);
    let closed = table.close(hid2, Some(TAG_BLOB)).unwrap();
    assert_eq!(closed.as_slice(), b"after-relogin");
    assert_eq!(
        table.close(hid2, Some(TAG_BLOB)),
        Err(HandleError::StaleGeneration)
    );
}
