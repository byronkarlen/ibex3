use ibex_compile::{CompileOptions, compile_source};
use ibex_seam::{
    BufferOwnership, DEFAULT_DECODE_BUDGET_BYTES, DetachedBufferScope, JS_MAX_SAFE_INT,
    RowIdentityMode, SLAB_FLAG_ASCII_ONLY, SLAB_FLAG_HAS_NULL_MASK,
    SLAB_FLAG_STRING_OFFSETS_UTF16_CU, SLAB_HEADER_BYTES, SharedBytes, SlabError, SlabFieldKind,
    SlabPublishCache, StringOffsetMode, TypedSlab, TypedSlabBuilder, TypedSlabSchema, as_bytes,
    end_seam_turn, set_plain_prop,
};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};
use std::time::Instant;

fn eval_js(vm: &mut Vm, expr_or_stmts: &str) -> Value {
    let wrapped = format!("globalThis.__ret = (function() {{\n{expr_or_stmts}\n}})();");
    let bc = compile_source(&wrapped, &CompileOptions::default()).expect("compile_source");
    vm.run_module(bc).expect("run_module");
    vm.get_global("__ret")
}

fn message_schema() -> TypedSlabSchema {
    TypedSlabSchema::new(
        0xE0C0_0001,
        vec![
            ("id".into(), SlabFieldKind::Str, false),
            ("channel".into(), SlabFieldKind::Str, false),
            ("author".into(), SlabFieldKind::Str, false),
            ("body".into(), SlabFieldKind::Str, false),
            ("timestamp".into(), SlabFieldKind::I64, false),
            ("score".into(), SlabFieldKind::F64, false),
            ("reactions".into(), SlabFieldKind::U32, false),
            ("edited".into(), SlabFieldKind::Bool, false),
            ("replyTo".into(), SlabFieldKind::Str, true),
        ],
    )
    .expect("schema")
}

#[test]
fn shared_bytes_refcount_and_detached_js_handoff() {
    let bytes = SharedBytes::from_slice(b"hello exact3 slab");
    let clone = bytes.clone();
    assert_eq!(bytes.as_ptr(), clone.as_ptr());
    assert_eq!(bytes.strong_count(), 2);

    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let ta_val = {
        let mut scope = DetachedBufferScope::new(&mut vm);
        let ta = bytes
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .expect("to_js_uint8_array");
        let roundtrip = SharedBytes::from_js_bytes(scope.vm_ref(), ta).expect("from_js_bytes");
        assert_eq!(roundtrip.as_slice(), b"hello exact3 slab");
        ta
    };
    // After scope drops, JS Uint8Array backing buffer is deterministically detached!
    assert_eq!(as_bytes(&vm, ta_val), Some(&[][..]));
}

#[test]
fn typed_slab_utf8_and_utf16_modes_with_unicode_and_emoji() {
    let schema = message_schema();
    assert_eq!(schema.row_stride % 8, 0);
    assert!(schema.has_null_mask);

    // 1) Native / Web JS->Rust mode: Utf8Bytes
    let mut b_utf8 = TypedSlabBuilder::new(
        &schema,
        7,
        2,
        StringOffsetMode::Utf8Bytes,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    b_utf8.begin_row(100, 1, 0).unwrap();
    b_utf8.set_str(0, "m1").unwrap();
    b_utf8.set_str(1, "general").unwrap();
    b_utf8.set_str(2, "Ada 🦀").unwrap();
    b_utf8.set_str(3, "Hello 🚀 café 日本語!").unwrap();
    b_utf8.set_i64(4, 1_733_270_400_000).unwrap();
    b_utf8.set_f64(5, 99.5).unwrap();
    b_utf8.set_u32(6, 4).unwrap();
    b_utf8.set_bool(7, true).unwrap();
    b_utf8.set_null(8).unwrap();
    b_utf8.finish_row().unwrap();

    b_utf8.begin_row(200, 2, 0).unwrap();
    b_utf8.set_str(0, "m2").unwrap();
    b_utf8.set_str(1, "general").unwrap();
    b_utf8.set_str(2, "Bob").unwrap();
    b_utf8.set_str(3, "plain ascii reply").unwrap();
    b_utf8.set_i64(4, 1_733_270_401_000).unwrap();
    b_utf8.set_f64(5, 1.25).unwrap();
    b_utf8.set_u32(6, 0).unwrap();
    b_utf8.set_bool(7, false).unwrap();
    b_utf8.set_str(8, "m1").unwrap();
    b_utf8.finish_row().unwrap();

    let slab = b_utf8.finish().unwrap();
    assert_eq!(slab.as_bytes().len() % 8, 0);
    assert!(!slab.is_ascii_only());
    assert_eq!(slab.flags() & SLAB_FLAG_ASCII_ONLY, 0);
    assert_eq!(slab.flags() & SLAB_FLAG_STRING_OFFSETS_UTF16_CU, 0);
    assert_ne!(slab.flags() & SLAB_FLAG_HAS_NULL_MASK, 0);

    // Re-open from raw SharedBytes (simulating cross-thread / Swift / Kotlin / Web handoff).
    let reopened =
        TypedSlab::from_shared_bytes(slab.as_shared_bytes().clone(), DEFAULT_DECODE_BUDGET_BYTES)
            .unwrap();
    assert_eq!(reopened.row_count(), 2);
    let r0 = reopened.row_view(&schema, 0).unwrap();
    assert_eq!(r0.get_str(0), Some("m1"));
    assert_eq!(r0.get_str(2), Some("Ada 🦀"));
    assert_eq!(r0.get_str(3), Some("Hello 🚀 café 日本語!"));
    assert_eq!(r0.get_i64(4), Some(1_733_270_400_000));
    assert_eq!(r0.get_f64(5), Some(99.5));
    assert_eq!(r0.get_u32(6), Some(4));
    assert_eq!(r0.get_bool(7), Some(true));
    assert!(r0.is_null(8));
    assert_eq!(r0.get_str(8), None);

    let r1 = reopened.row_view(&schema, 1).unwrap();
    assert!(!r1.is_null(8));
    assert_eq!(r1.get_str(8), Some("m1"));

    // 2) Web Rust->JS mode: Utf16CodeUnits over contiguous UTF-8 pool (LLP 1208 batched TextDecoder.decode)
    let mut b_u16 = TypedSlabBuilder::new(
        &schema,
        8,
        1,
        StringOffsetMode::Utf16CodeUnits,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    b_u16.begin_row(100, 1, 0).unwrap();
    b_u16.set_str(0, "m1").unwrap();
    b_u16.set_str(1, "general").unwrap();
    b_u16.set_str(2, "Ada 🦀").unwrap(); // 6 UTF-16 code units (🦀 is surrogate pair = 2!)
    b_u16.set_str(3, "Hello 🚀 café 日本語!").unwrap();
    b_u16.set_i64(4, 42).unwrap();
    b_u16.set_f64(5, 1.0).unwrap();
    b_u16.set_u32(6, 1).unwrap();
    b_u16.set_bool(7, false).unwrap();
    b_u16.set_null(8).unwrap();
    b_u16.finish_row().unwrap();

    let slab_u16 = b_u16.finish().unwrap();
    assert_ne!(slab_u16.flags() & SLAB_FLAG_STRING_OFFSETS_UTF16_CU, 0);
    // Simulate Web JS: ONE decode of the contiguous UTF-8 pool into UTF-16 code units, then slice()!
    let decoded_utf16: Vec<u16> = slab_u16.string_pool_str().encode_utf16().collect();
    assert_eq!(decoded_utf16.len(), slab_u16.string_pool_utf16_len() as usize);

    let v0 = slab_u16.row_view(&schema, 0).unwrap();
    let slice_cu = |idx: usize| -> String {
        let (off, len) = v0.get_str_span(idx).unwrap();
        String::from_utf16(&decoded_utf16[off as usize..(off + len) as usize]).unwrap()
    };
    assert_eq!(slice_cu(0), "m1");
    assert_eq!(slice_cu(1), "general");
    assert_eq!(slice_cu(2), "Ada 🦀");
    assert_eq!(slice_cu(3), "Hello 🚀 café 日本語!");
}

#[test]
fn lazy_materialize_range_to_js_and_publish_cache_row_rev_skip() {
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let schema = message_schema();
    let reg = schema.register_in_vm(&mut vm).expect("register_in_vm");

    // Build a 300-row slab on the Rust side.
    let mut builder = TypedSlabBuilder::new(
        &schema,
        1,
        300,
        StringOffsetMode::Utf8Bytes,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    for i in 0..300usize {
        builder.begin_row(i as u64, 10 + i as u64, 0).unwrap();
        builder.set_str(0, &format!("msg-{i}")).unwrap();
        builder.set_str(1, "general").unwrap();
        builder.set_str(2, "charlie").unwrap();
        builder
            .set_str(3, &format!("Message number {i} in the transcript"))
            .unwrap();
        builder.set_i64(4, 1_733_270_400_000 + i as i64).unwrap();
        builder.set_f64(5, i as f64 * 0.5).unwrap();
        builder.set_u32(6, (i % 5) as u32).unwrap();
        builder.set_bool(7, i % 10 == 0).unwrap();
        if i % 3 == 0 {
            builder.set_str(8, &format!("msg-{}", i.saturating_sub(1))).unwrap();
        } else {
            builder.set_null(8).unwrap();
        }
        builder.finish_row().unwrap();
    }
    let initial_slab = builder.finish().unwrap();
    assert!(initial_slab.is_ascii_only());

    // 1) Lazy O(visible): materialize ONLY 15 visible rows [100..115] into JS.
    let visible_js = initial_slab
        .materialize_range_to_js(&mut vm, &reg, 100..115)
        .expect("materialize_range_to_js");
    let r_vis = vm.push_root(visible_js);
    // Freeze the rows in JS and read a field to confirm pre-shaped JS object correctness.
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let vis_init = vm.root_at(r_vis);
    set_plain_prop(&mut vm, g, "__vis", vis_init).unwrap();
    vm.pop_roots(r_vis);

    let check = eval_js(
        &mut vm,
        r#"
        const out = [];
        for (let i = 0; i < __vis.length; i++) {
            Object.freeze(__vis[i]);
            out.push(__vis[i].id);
        }
        return out.length + ":" + out[0] + ":" + out[14] + ":" + __vis[0].timestamp;
        "#,
    );
    assert_eq!(
        ibex_seam::as_str_cow(&vm, check).as_deref(),
        Some("15:msg-100:msg-114:1733270400100")
    );
    end_seam_turn(&mut vm).unwrap();

    // 2) Publish all 15 frozen rows via SlabPublishCache -> first publish encodes all 15.
    let mut cache = SlabPublishCache::new(1);
    let vis_val = vm.get_global("__vis");
    let p1 = cache
        .publish_js_array(
            &mut vm,
            &reg,
            vis_val,
            Some(0),
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            DEFAULT_DECODE_BUDGET_BYTES,
        )
        .expect("publish 1");
    assert_eq!(p1.changed_rows, 15);
    assert_eq!(p1.unchanged_rows, 0);
    let rev_before_0 = p1.slab.row_meta(0).unwrap().row_rev;
    let rev_before_7 = p1.slab.row_meta(7).unwrap().row_rev;

    // Replace ONLY row 7 with a new frozen object in JS, keeping the other 14 identical!
    eval_js(
        &mut vm,
        r#"
        __vis[7] = Object.freeze({
            id: "msg-107",
            channel: "general",
            author: "charlie",
            body: "Edited message 🚀",
            timestamp: 1733270400107,
            score: 53.5,
            reactions: 9,
            edited: true,
            replyTo: null,
        });
        "#,
    );

    let vis_val2 = vm.get_global("__vis");
    let p2 = cache
        .publish_js_array(
            &mut vm,
            &reg,
            vis_val2,
            Some(0),
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            DEFAULT_DECODE_BUDGET_BYTES,
        )
        .expect("publish 2");
    assert_eq!(p2.unchanged_rows, 14);
    assert_eq!(p2.changed_rows, 1);
    assert_eq!(p2.changed_indices, vec![7]);
    assert_eq!(p2.slab.row_meta(0).unwrap().row_rev, rev_before_0);
    assert_ne!(p2.slab.row_meta(7).unwrap().row_rev, rev_before_7);
    assert_eq!(
        p2.slab.row_view(&schema, 7).unwrap().get_str(3),
        Some("Edited message 🚀")
    );
    assert_eq!(p2.slab.row_view(&schema, 7).unwrap().get_u32(6), Some(9));
    assert_eq!(p2.slab.row_view(&schema, 0).unwrap().get_str(0), Some("msg-100"));

    cache.clear(&mut vm);
}

#[test]
fn ordinary_get_fallback_invokes_getters_proxy_traps_and_enforces_safe_int() {
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let schema = TypedSlabSchema::new(
        42,
        vec![
            ("id".into(), SlabFieldKind::Str, false),
            ("count".into(), SlabFieldKind::I64, false),
            ("flag".into(), SlabFieldKind::Bool, false),
        ],
    )
    .unwrap();
    let reg = schema.register_in_vm(&mut vm).unwrap();
    let mut cache = SlabPublishCache::new(2);

    // 1) Getter + Proxy + prototype inheritance must all work via ordinary [[Get]] fallback!
    let rows_val = eval_js(
        &mut vm,
        r#"
        let getterHits = 0;
        let proxyHits = 0;
        const proto = { flag: true };
        const withGetter = Object.create(proto);
        Object.defineProperty(withGetter, "id", {
            get() { getterHits++; return "from-getter"; },
            enumerable: true,
        });
        withGetter.count = 123;

        const proxied = new Proxy({ id: "raw", count: 7, flag: false }, {
            get(target, prop) {
                proxyHits++;
                if (prop === "id") return "from-proxy";
                return target[prop];
            }
        });
        globalThis.__hits = () => getterHits + ":" + proxyHits;
        return [withGetter, proxied];
        "#,
    );

    let out = cache
        .publish_js_array(
            &mut vm,
            &reg,
            rows_val,
            Some(0),
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            DEFAULT_DECODE_BUDGET_BYTES,
        )
        .expect("fallback publish");
    assert_eq!(out.slab.row_count(), 2);
    assert_eq!(out.slab.row_view(&schema, 0).unwrap().get_str(0), Some("from-getter"));
    assert_eq!(out.slab.row_view(&schema, 0).unwrap().get_i64(1), Some(123));
    assert_eq!(out.slab.row_view(&schema, 0).unwrap().get_bool(2), Some(true));
    assert_eq!(out.slab.row_view(&schema, 1).unwrap().get_str(0), Some("from-proxy"));
    assert_eq!(out.slab.row_view(&schema, 1).unwrap().get_i64(1), Some(7));
    assert_eq!(out.slab.row_view(&schema, 1).unwrap().get_bool(2), Some(false));
    let hits = eval_js(&mut vm, "return __hits();");
    assert_eq!(ibex_seam::as_str_cow(&vm, hits).as_deref(), Some("1:3"));

    // 2) Throwing getter propagates cleanly as SlabError::JsException (not swallowed or panicked).
    let throwing = eval_js(
        &mut vm,
        r#"return [{ get id() { throw "boom-from-getter"; }, count: 1, flag: true }];"#,
    );
    let err = cache
        .publish_js_array(
            &mut vm,
            &reg,
            throwing,
            Some(0),
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            DEFAULT_DECODE_BUDGET_BYTES,
        )
        .unwrap_err();
    assert_eq!(err, SlabError::JsException("boom-from-getter".into()));

    // 3) Out-of-range safe integer rejected cleanly.
    let unsafe_int = eval_js(
        &mut vm,
        &format!("return [{{ id: 'x', count: {}, flag: true }}];", (JS_MAX_SAFE_INT as f64) * 2.0),
    );
    let err2 = cache
        .publish_js_array(
            &mut vm,
            &reg,
            unsafe_int,
            Some(0),
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            DEFAULT_DECODE_BUDGET_BYTES,
        )
        .unwrap_err();
    assert!(matches!(err2, SlabError::SafeIntegerRange { .. }));

    // 4) Non-frozen object mutated in place is NEVER falsely skipped under FrozenOnly!
    let mut_arr = eval_js(&mut vm, r#"globalThis.__m = [{ id: "a", count: 1, flag: false }]; return __m;"#);
    let r1 = cache
        .publish_js_array(
            &mut vm,
            &reg,
            mut_arr,
            Some(0),
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            DEFAULT_DECODE_BUDGET_BYTES,
        )
        .unwrap();
    assert_eq!(r1.slab.row_view(&schema, 0).unwrap().get_i64(1), Some(1));

    let mut_arr2 = eval_js(&mut vm, r#"__m[0].count = 999; return __m;"#);
    let r2 = cache
        .publish_js_array(
            &mut vm,
            &reg,
            mut_arr2,
            Some(0),
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            DEFAULT_DECODE_BUDGET_BYTES,
        )
        .unwrap();
    assert_eq!(r2.unchanged_rows, 0);
    assert_eq!(r2.changed_rows, 1);
    assert_eq!(r2.slab.row_view(&schema, 0).unwrap().get_i64(1), Some(999));

    cache.clear(&mut vm);
}

#[test]
fn decode_budget_and_corrupt_header_validation() {
    let schema = message_schema();
    let mut b = TypedSlabBuilder::new(&schema, 1, 1, StringOffsetMode::Utf8Bytes, 128);
    b.begin_row(1, 1, 0).unwrap();
    let big = "a".repeat(256);
    assert!(matches!(
        b.set_str(0, &big),
        Err(SlabError::BudgetExceeded { .. })
    ));

    // Corrupt magic / truncated buffer rejected cleanly.
    let short = SharedBytes::from_slice(&[0u8; SLAB_HEADER_BYTES - 1]);
    assert!(matches!(
        TypedSlab::from_shared_bytes(short, DEFAULT_DECODE_BUDGET_BYTES),
        Err(SlabError::InvalidSlab(_))
    ));
    let mut bad_magic = vec![0u8; SLAB_HEADER_BYTES];
    bad_magic[0..4].copy_from_slice(b"NOPE");
    assert!(matches!(
        TypedSlab::from_shared_bytes(SharedBytes::from_vec(bad_magic), DEFAULT_DECODE_BUDGET_BYTES),
        Err(SlabError::InvalidSlab(_))
    ));
}

#[test]
fn excord_300_row_1_row_update_fast_skip_timing() {
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let schema = message_schema();
    let reg = schema.register_in_vm(&mut vm).unwrap();

    // Create 300 frozen Message rows inside JS (matching render.ts immutable row cache).
    eval_js(
        &mut vm,
        r#"
        globalThis.__win = [];
        for (let i = 0; i < 300; i++) {
            __win.push(Object.freeze({
                id: "130000000000000" + i,
                channel: "1191168914231394304",
                author: "user_" + (i % 25),
                body: "Message body number " + i + " with some ordinary transcript text.",
                timestamp: 1733270400000 + i * 1000,
                score: i * 1.25,
                reactions: i % 7,
                edited: (i % 15) === 0,
                replyTo: (i % 4 === 0) ? ("130000000000000" + (i - 1)) : null,
            }));
        }
        "#,
    );

    let mut cache = SlabPublishCache::new(3);
    let win_val = vm.get_global("__win");

    // Cold full publish of 300 rows.
    let first = cache
        .publish_js_array(
            &mut vm,
            &reg,
            win_val,
            Some(0),
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            DEFAULT_DECODE_BUDGET_BYTES,
        )
        .unwrap();
    assert_eq!(first.changed_rows, 300);
    assert_eq!(first.unchanged_rows, 0);

    // Mutate 1 row out of 300 and measure incremental publish.
    eval_js(
        &mut vm,
        r#"
        __win[299] = Object.freeze({
            id: "130000000000000299",
            channel: "1191168914231394304",
            author: "charlie",
            body: "New live message arrived!",
            timestamp: 1733270999000,
            score: 42.0,
            reactions: 1,
            edited: false,
            replyTo: null,
        });
        "#,
    );

    let win_val2 = vm.get_global("__win");
    let t0 = Instant::now();
    let second = cache
        .publish_js_array(
            &mut vm,
            &reg,
            win_val2,
            Some(0),
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            DEFAULT_DECODE_BUDGET_BYTES,
        )
        .unwrap();
    let first_inc = t0.elapsed();

    // Measure 50 steady-state 1-row updates in a 300-row window.
    let mut times_us = Vec::with_capacity(50);
    for iter in 0..50usize {
        eval_js(
            &mut vm,
            &format!(
                r#"__win[299] = Object.freeze({{
                    id: "130000000000000299",
                    channel: "1191168914231394304",
                    author: "charlie",
                    body: "New live message #{iter}!",
                    timestamp: {},
                    score: 42.0,
                    reactions: {},
                    edited: false,
                    replyTo: null,
                }});"#,
                1_733_270_999_000i64 + iter as i64,
                iter % 5
            ),
        );
        let wv = vm.get_global("__win");
        let ts = Instant::now();
        let res = cache
            .publish_js_array(
                &mut vm,
                &reg,
                wv,
                Some(0),
                StringOffsetMode::Utf8Bytes,
                RowIdentityMode::FrozenOnly,
                DEFAULT_DECODE_BUDGET_BYTES,
            )
            .unwrap();
        times_us.push(ts.elapsed().as_secs_f64() * 1_000_000.0);
        assert_eq!(res.unchanged_rows, 299);
        assert_eq!(res.changed_rows, 1);
    }
    times_us.sort_by(|a, b| a.total_cmp(b));
    let median_us = times_us[times_us.len() / 2];

    assert_eq!(second.unchanged_rows, 299);
    assert_eq!(second.changed_rows, 1);
    assert_eq!(second.changed_indices, vec![299]);
    assert_eq!(
        second.slab.row_view(&schema, 299).unwrap().get_str(3),
        Some("New live message arrived!")
    );
    eprintln!(
        "excord 300-row 1-row-update TypedSlab publish: cold={:.1} us, steady-state median={:.1} us (unchanged=299, changed=1)",
        first_inc.as_secs_f64() * 1_000_000.0,
        median_us,
    );

    cache.clear(&mut vm);
}
