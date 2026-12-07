#![cfg(feature = "serde")]

use ibex_compile::{CompileOptions, compile_source};
use ibex_seam::direct::alloc_shared_uint8_array_from_arc;
use ibex_seam::serde_bridge::{SerdeLimits, from_js, from_js_with_limits, to_js};
use ibex_vm::{Vm, VmConfig};
use serde::{Deserialize, Serialize};
use std::sync::Arc;

#[derive(Debug, PartialEq, Serialize, Deserialize)]
struct Row {
    id: u32,
    price: f64,
    qty: i32,
    active: bool,
    symbol: String,
}

#[derive(Debug, PartialEq, Deserialize)]
struct RowRef<'a> {
    id: u32,
    price: f64,
    qty: i32,
    active: bool,
    symbol: &'a str,
}

#[derive(Debug, PartialEq, Serialize, Deserialize)]
struct OptRow {
    id: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    tag: Option<String>,
    score: f64,
}

#[derive(Debug, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
struct StrictRow {
    a: i32,
    b: i32,
}

mod m1 {
    use serde::{Deserialize, Serialize};
    #[derive(Debug, PartialEq, Serialize, Deserialize)]
    pub struct Item {
        pub a: i32,
        pub b: String,
    }
}

mod m2 {
    use serde::{Deserialize, Serialize};
    #[derive(Debug, PartialEq, Serialize, Deserialize)]
    pub struct Item {
        pub x: f64,
        pub y: bool,
    }
}

#[test]
fn shape_cached_structs_borrowed_str_collisions_and_skip_fields() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let rows: Vec<Row> = (0..250)
        .map(|i| Row {
            id: i,
            price: 100.25 + (i as f64) * 0.5,
            qty: (i as i32) - 50,
            active: (i & 1) == 0,
            symbol: format!("SYM{}", i % 16),
        })
        .collect();
    let js_rows = to_js(&mut vm, &rows).unwrap();
    let back_owned: Vec<Row> = from_js(&vm, js_rows).unwrap();
    assert_eq!(back_owned, rows);

    // Zero-copy &'de str borrow directly from &Vm!
    let back_borrowed: Vec<RowRef<'_>> = from_js(&vm, js_rows).unwrap();
    assert_eq!(back_borrowed.len(), rows.len());
    for (b, orig) in back_borrowed.iter().zip(rows.iter()) {
        assert_eq!(b.id, orig.id);
        assert_eq!(b.price, orig.price);
        assert_eq!(b.qty, orig.qty);
        assert_eq!(b.active, orig.active);
        assert_eq!(b.symbol, orig.symbol.as_str());
    }

    // Unordered JS properties, extra fields, deny_unknown_fields, and getters skipped!
    let ibc = compile_source(
        r#"
        globalThis.reordered = { symbol: "AAPL", active: true, qty: 7, price: 12.5, id: 9 };
        globalThis.withGetter = { id: 1, price: 2.5, qty: 3, active: false, symbol: "GOOG" };
        Object.defineProperty(globalThis.withGetter, "boom", {
            enumerable: true,
            get() { throw new Error("getter must not run"); }
        });
        globalThis.strictOk = { b: 2, a: 1 };
        globalThis.strictBad = { a: 1, b: 2, c: 3 };
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();
    let reordered = vm.get_global("reordered");
    let r1: RowRef<'_> = from_js(&vm, reordered).unwrap();
    assert_eq!(r1.symbol, "AAPL");
    assert_eq!(r1.id, 9);
    let with_getter = vm.get_global("withGetter");
    let r2: RowRef<'_> = from_js(&vm, with_getter).unwrap();
    assert_eq!(r2.symbol, "GOOG");
    let strict_ok = vm.get_global("strictOk");
    let ok: StrictRow = from_js(&vm, strict_ok).unwrap();
    assert_eq!(ok, StrictRow { a: 1, b: 2 });
    let strict_bad = vm.get_global("strictBad");
    assert!(from_js::<StrictRow>(&vm, strict_bad).is_err());

    // skip_serializing_if alternating present / omitted fields
    let opt_rows = vec![
        OptRow {
            id: 1,
            tag: Some("first".into()),
            score: 1.5,
        },
        OptRow {
            id: 2,
            tag: None,
            score: 2.5,
        },
        OptRow {
            id: 3,
            tag: Some("third".into()),
            score: 3.5,
        },
        OptRow {
            id: 4,
            tag: None,
            score: 4.5,
        },
    ];
    let js_opt = to_js(&mut vm, &opt_rows).unwrap();
    let back_opt: Vec<OptRow> = from_js(&vm, js_opt).unwrap();
    assert_eq!(back_opt, opt_rows);

    // Colliding unqualified struct names ("Item", len 2) in the same `to_js` payload!
    let mixed = (
        m1::Item {
            a: 42,
            b: "hello".into(),
        },
        m2::Item { x: 3.25, y: true },
        m1::Item {
            a: 99,
            b: "world".into(),
        },
    );
    let js_mixed = to_js(&mut vm, &mixed).unwrap();
    let back_mixed: (m1::Item, m2::Item, m1::Item) = from_js(&vm, js_mixed).unwrap();
    assert_eq!(back_mixed, mixed);

    // Non-ASCII strings in to_js & from_js
    let unicode_rows = vec![
        Row {
            id: 1,
            price: 1.5,
            qty: 2,
            active: true,
            symbol: "café🚀日本語".into(),
        },
        Row {
            id: 2,
            price: 2.5,
            qty: 3,
            active: false,
            symbol: "ASCII".into(),
        },
    ];
    let js_uni = to_js(&mut vm, &unicode_rows).unwrap();
    let back_uni: Vec<Row> = from_js(&vm, js_uni).unwrap();
    assert_eq!(back_uni, unicode_rows);

    // Raised SerdeLimits allows >65,536 nodes while default from_js keeps the 65,536 cap.
    let big: Vec<Row> = (0..11_000)
        .map(|i| Row {
            id: i,
            price: i as f64,
            qty: 1,
            active: true,
            symbol: "S".into(),
        })
        .collect();
    let js_big = to_js(&mut vm, &big).unwrap();
    assert!(from_js::<Vec<Row>>(&vm, js_big).is_err());
    let raised = SerdeLimits {
        max_nodes: 200_000,
        max_bytes: 16 * 1024 * 1024,
        ..SerdeLimits::default()
    };
    let back_big: Vec<RowRef<'_>> = from_js_with_limits(&vm, js_big, raised).unwrap();
    assert_eq!(back_big.len(), 11_000);
    assert_eq!(back_big[10_999].id, 10_999);
}

#[test]
fn from_js_borrows_shared_bytes_ro() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let data: Arc<[u8]> = Arc::from(&b"hello shared bytes"[..]);
    let (ta, _ab) = alloc_shared_uint8_array_from_arc(&mut vm, data).unwrap();
    let borrowed: &[u8] = from_js(&vm, ta).unwrap();
    assert_eq!(borrowed, b"hello shared bytes");
}

#[test]
fn typed_deserializer_scalars_strings_edge_cases_and_budgets() {
    #[derive(Serialize, Deserialize, Debug, PartialEq)]
    struct AllTypes<'a> {
        b: bool,
        si8: i8,
        si16: i16,
        si32: i32,
        si64: i64,
        su8: u8,
        su16: u16,
        su32: u32,
        su64: u64,
        sf32: f32,
        sf64: f64,
        short_s: &'a str,
        long_s: &'a str,
        owned_uni: String,
    }

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let src = AllTypes {
        b: true,
        si8: -128,
        si16: -32768,
        si32: -1_000_000,
        si64: -(1i64 << 50),
        su8: 255,
        su16: 65535,
        su32: 4_000_000_000,
        su64: (1u64 << 52) + 7,
        sf32: 1.25,
        sf64: -0.0,
        short_s: "ok_200",
        long_s: "this_is_a_long_ascii_string_over_32_bytes_for_simd_path",
        owned_uni: "café🚀日本語".into(),
    };
    let js_val = to_js(&mut vm, &src).unwrap();
    let dst: AllTypes<'_> = from_js(&vm, js_val).unwrap();
    assert_eq!(dst, src);
    assert!(dst.sf64.is_sign_negative() && dst.sf64 == 0.0);

    // Edge cases: -0.0, fractional, out-of-range, 2^63 (for i64), 2^64 (for u64), NaN, Inf, wrong types.
    assert!(from_js::<u8>(&vm, ibex_value::Value::from_f64(-0.0)).is_err());
    assert!(from_js::<i32>(&vm, ibex_value::Value::from_f64(-0.0)).is_err());
    assert!(from_js::<i64>(&vm, ibex_value::Value::from_f64(-0.0)).is_err());
    assert!(from_js::<u64>(&vm, ibex_value::Value::from_f64(-0.0)).is_err());
    assert!(from_js::<u16>(&vm, ibex_value::Value::from_f64(1.5)).is_err());
    assert!(from_js::<u8>(&vm, ibex_value::Value::from_f64(256.0)).is_err());
    assert!(from_js::<u16>(&vm, ibex_value::Value::from_f64(-1.0)).is_err());
    assert!(
        from_js::<i64>(
            &vm,
            ibex_value::Value::from_f64(9_223_372_036_854_775_808.0)
        )
        .is_err()
    );
    assert_eq!(
        from_js::<u64>(
            &vm,
            ibex_value::Value::from_f64(9_223_372_036_854_775_808.0)
        )
        .unwrap(),
        1u64 << 63
    );
    assert!(
        from_js::<u64>(
            &vm,
            ibex_value::Value::from_f64(18_446_744_073_709_551_616.0)
        )
        .is_err()
    );
    assert!(from_js::<u32>(&vm, ibex_value::Value::from_f64(f64::NAN)).is_err());
    assert!(from_js::<i32>(&vm, ibex_value::Value::from_f64(f64::INFINITY)).is_err());
    assert!(from_js::<bool>(&vm, ibex_value::Value::from_f64(1.0)).is_err());
    assert!(from_js::<&str>(&vm, ibex_value::Value::from_f64(42.0)).is_err());
    let s_num = to_js(&mut vm, &"42").unwrap();
    assert!(from_js::<u32>(&vm, s_num).is_err());

    // SerdeLimits budgets remain enforced on direct typed scalar & string paths.
    let tiny_nodes = SerdeLimits {
        max_nodes: 0,
        ..SerdeLimits::default()
    };
    assert!(from_js_with_limits::<u16>(&vm, ibex_value::Value::from_f64(7.0), tiny_nodes).is_err());
    assert!(
        from_js_with_limits::<bool>(&vm, ibex_value::Value::from_bool(true), tiny_nodes).is_err()
    );
    let s_ten = to_js(&mut vm, &"0123456789").unwrap();
    let tiny_bytes = SerdeLimits {
        max_bytes: 5,
        ..SerdeLimits::default()
    };
    assert!(from_js_with_limits::<&str>(&vm, s_ten, tiny_bytes).is_err());
    assert!(from_js_with_limits::<String>(&vm, s_ten, tiny_bytes).is_err());
}

#[test]
fn zero_alloc_root_struct_and_deep_seen_set_cycle_detection() {
    use ibex_compile::{CompileOptions, compile_source};

    #[derive(Serialize, Deserialize, Debug, PartialEq)]
    struct RootResp<'a> {
        action: &'a str,
        status: u16,
        upstream: &'a str,
        ttl: u32,
    }

    #[derive(Serialize, Deserialize, Debug, PartialEq)]
    struct Wide17 {
        f0: u32,
        f1: u32,
        f2: u32,
        f3: u32,
        f4: u32,
        f5: u32,
        f6: u32,
        f7: u32,
        f8: u32,
        f9: u32,
        f10: u32,
        f11: u32,
        f12: u32,
        f13: u32,
        f14: u32,
        f15: u32,
        f16: u32,
    }

    #[derive(Deserialize, Debug, PartialEq)]
    struct Node {
        id: u32,
        next: Option<Box<Node>>,
    }

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ibc = compile_source(
        r#"
        globalThis.ordered = { action: "allow", status: 200, upstream: "origin-1", ttl: 60 };
        globalThis.reordered = { ttl: 90, upstream: "origin-2", status: 201, action: "route" };
        globalThis.dictObj = { action: "allow", tmp: 1, status: 204, upstream: "origin-3", ttl: 30 };
        delete globalThis.dictObj.tmp;
        globalThis.getterHits = 0;
        globalThis.withGetter = { action: "allow", status: 200, upstream: "origin-4", ttl: 15 };
        Object.defineProperty(globalThis.withGetter, "secret", {
            enumerable: true,
            get() { globalThis.getterHits += 1; return 999; }
        });
        // Deep 12-level non-cyclic chain (> 8 inline SeenSet slots) + cyclic variants
        function makeChain(n) {
            let head = { id: n, next: null };
            for (let i = n - 1; i >= 0; i--) head = { id: i, next: head };
            return head;
        }
        globalThis.deepOk = makeChain(12);
        globalThis.deepCycleRoot = makeChain(11);
        { let p = globalThis.deepCycleRoot; while (p.next) p = p.next; p.next = globalThis.deepCycleRoot; }
        globalThis.deepCycleMid = makeChain(11);
        { let p = globalThis.deepCycleMid; let mid = null; let k = 0; while (p.next) { if (k === 9) mid = p; p = p.next; k++; } p.next = mid; }
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();

    let v_ord = vm.get_global("ordered");
    let ord: RootResp<'_> = from_js(&vm, v_ord).unwrap();
    assert_eq!(
        ord,
        RootResp {
            action: "allow",
            status: 200,
            upstream: "origin-1",
            ttl: 60
        }
    );

    let v_reord = vm.get_global("reordered");
    let reord: RootResp<'_> = from_js(&vm, v_reord).unwrap();
    assert_eq!(
        reord,
        RootResp {
            action: "route",
            status: 201,
            upstream: "origin-2",
            ttl: 90
        }
    );

    let v_dict = vm.get_global("dictObj");
    let dict: RootResp<'_> = from_js(&vm, v_dict).unwrap();
    assert_eq!(
        dict,
        RootResp {
            action: "allow",
            status: 204,
            upstream: "origin-3",
            ttl: 30
        }
    );

    // Accessor property must be skipped without invoking the JS getter.
    let v_getter = vm.get_global("withGetter");
    let wg: RootResp<'_> = from_js(&vm, v_getter).unwrap();
    assert_eq!(
        wg,
        RootResp {
            action: "allow",
            status: 200,
            upstream: "origin-4",
            ttl: 15
        }
    );
    assert_eq!(vm.get_global("getterHits").as_f64(), Some(0.0));

    // >16 field struct falls back cleanly from [u8; 16] inline plan to cached Vec<u32> plan.
    let wide = Wide17 {
        f0: 0,
        f1: 1,
        f2: 2,
        f3: 3,
        f4: 4,
        f5: 5,
        f6: 6,
        f7: 7,
        f8: 8,
        f9: 9,
        f10: 10,
        f11: 11,
        f12: 12,
        f13: 13,
        f14: 14,
        f15: 15,
        f16: 16,
    };
    let js_wide = to_js(&mut vm, &wide).unwrap();
    let back_wide: Wide17 = from_js(&vm, js_wide).unwrap();
    assert_eq!(back_wide, wide);

    // SeenSet overflow (> 8 depth): non-cyclic succeeds; cycles back to depth 0 or depth 9 error.
    let v_ok = vm.get_global("deepOk");
    let ok_chain: Node = from_js(&vm, v_ok).unwrap();
    assert_eq!(ok_chain.id, 0);
    let v_cyc_root = vm.get_global("deepCycleRoot");
    let v_cyc_mid = vm.get_global("deepCycleMid");
    assert!(from_js::<Node>(&vm, v_cyc_root).is_err());
    assert!(from_js::<Node>(&vm, v_cyc_mid).is_err());

    // Exact max_depth & max_nodes accounting with per-struct depth hoisting & Option::None fields.
    #[derive(Deserialize, Debug, PartialEq)]
    struct OptRow {
        a: u32,
        b: Option<u32>,
    }
    let ibc_opt = compile_source(
        "globalThis.optRow = { a: 7, b: null };",
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc_opt).unwrap();
    let v_opt = vm.get_global("optRow");
    // max_depth = 0 rejects a 1-field struct (fields are at depth 1), while max_depth = 1 accepts it.
    assert!(
        from_js_with_limits::<OptRow>(
            &vm,
            v_opt,
            SerdeLimits {
                max_depth: 0,
                ..SerdeLimits::default()
            },
        )
        .is_err()
    );
    let parsed_opt: OptRow = from_js_with_limits(
        &vm,
        v_opt,
        SerdeLimits {
            max_depth: 1,
            max_nodes: 3,
            ..SerdeLimits::default()
        },
    )
    .unwrap();
    assert_eq!(parsed_opt, OptRow { a: 7, b: None });
}

/// Wave 6 (`LLP 0007.008`): single-pass SWAR `alloc_str_nursery_fast` rollback on non-ASCII
/// strings at every length boundary and `write_inline_slot_rooted` old-space write-barrier
/// soundness under `gc_stress`.
#[test]
fn nursery_swar_str_alloc_rollback_and_inline_slot_gc_stress() {
    #[derive(Serialize, Deserialize, Debug, PartialEq)]
    struct Row {
        id: u32,
        score: f64,
        ok: bool,
        tag: String,
        note: Option<String>,
    }

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    // Test ASCII & non-ASCII rollback (non-ASCII at start, middle, and last byte) across SWAR chunk boundaries.
    for len in [
        0usize, 1, 7, 8, 9, 15, 16, 31, 32, 33, 63, 64, 65, 255, 512, 1024, 2048,
    ] {
        let ascii: String = (0..len).map(|i| (b'a' + (i % 26) as u8) as char).collect();
        let v_a = to_js(&mut vm, &ascii).unwrap();
        let back_a: String = from_js(&vm, v_a).unwrap();
        assert_eq!(back_a, ascii);

        if len > 0 {
            for pos in [0, len / 2, len - 1] {
                let mut s = String::with_capacity(len + 4);
                for i in 0..len {
                    if i == pos {
                        s.push('\u{00e9}');
                    } else {
                        s.push((b'A' + (i % 26) as u8) as char);
                    }
                }
                let v_u = to_js(&mut vm, &s).unwrap();
                let back_u: String = from_js(&vm, v_u).unwrap();
                assert_eq!(back_u, s);
            }
        }
    }

    // Exercise write_inline_slot_rooted under gc_stress so newly-allocated objects get promoted
    // into old space mid-struct-serialization and nursery string/box values MUST trigger the
    // remembered-set write barrier.
    vm.heap.gc_stress = true;
    let rows: Vec<Row> = (0..32)
        .map(|i| Row {
            id: i,
            score: if i % 3 == 0 {
                (i as f64) + 0.5
            } else {
                i as f64
            },
            ok: (i & 1) == 0,
            tag: if i % 4 == 0 {
                format!("caf\u{00e9}_{i}")
            } else {
                format!("svc_tag_{i:04}")
            },
            note: if i % 5 == 0 {
                Some(format!("note_payload_{i}_abcdefgh"))
            } else {
                None
            },
        })
        .collect();
    let js_rows = to_js(&mut vm, &rows).unwrap();
    let root = vm.push_root(js_rows);
    vm.heap.collect_major(&mut vm.roots).unwrap(); // force major GC to verify all remembered-set pointers survived intact!
    let live = vm.root_at(root);
    let back_rows: Vec<Row> = from_js(&vm, live).unwrap();
    vm.pop_roots(root);
    assert_eq!(back_rows, rows);
}

/// Wave 7 (`LLP 0007.009`): direct `ArrayStorageSlice` (`PackedSmallValue`, `PackedDoubles`,
/// holes, boxed doubles) and `push_plain_array_fast` (pre-sized, growth fallback, old-space barrier).
#[test]
fn serde_direct_array_slice_packed_doubles_holes_and_fast_push() {
    use ibex_compile::{CompileOptions, compile_source};

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ibc = compile_source(
        r#"
        globalThis.dblArr = [1.5, -0.0, 3.25, 1e200, -42.125];
        globalThis.holeyArr = [10, , 3.5, , 1e100];
        globalThis.mixedArr = [{ a: 1, b: "hello" }, { a: 2.5, b: "caf\u00e9" }, { a: 3, b: "" }];
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();

    let dbl_v = vm.get_global("dblArr");
    let dbls: Vec<f64> = from_js(&vm, dbl_v).unwrap();
    assert_eq!(dbls, vec![1.5, -0.0, 3.25, 1e200, -42.125]);

    let holey_v = vm.get_global("holeyArr");
    let holey: Vec<Option<f64>> = from_js(&vm, holey_v).unwrap();
    assert_eq!(holey, vec![Some(10.0), None, Some(3.5), None, Some(1e100)]);

    #[derive(Serialize, Deserialize, Debug, PartialEq)]
    struct Pair {
        a: f64,
        b: String,
    }
    let mixed_v = vm.get_global("mixedArr");
    let mixed: Vec<Pair> = from_js(&vm, mixed_v).unwrap();
    assert_eq!(
        mixed,
        vec![
            Pair {
                a: 1.0,
                b: "hello".to_owned()
            },
            Pair {
                a: 2.5,
                b: "caf\u{00e9}".to_owned()
            },
            Pair {
                a: 3.0,
                b: String::new()
            },
        ]
    );

    // Roundtrip a 128-element Vec<Pair> with empty strings, ASCII, and non-ASCII under gc_stress
    // so array backing storage gets promoted to old space mid-push (remembered-set barrier check).
    vm.heap.gc_stress = true;
    let big: Vec<Pair> = (0..128)
        .map(|i| Pair {
            a: (i as f64) * 0.5,
            b: if i % 3 == 0 {
                String::new()
            } else if i % 5 == 0 {
                format!("caf\u{00e9}_{i}")
            } else {
                format!("item_{i:04}")
            },
        })
        .collect();
    let js_big = to_js(&mut vm, &big).unwrap();
    let r = vm.push_root(js_big);
    vm.heap.collect_major(&mut vm.roots).unwrap();
    let back_big: Vec<Pair> = from_js(&vm, vm.root_at(r)).unwrap();
    vm.pop_roots(r);
    assert_eq!(back_big, big);
}

#[test]
fn serde_u64_i64_exact_roundtrip_and_precision_loss_refusal() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // Exactly representable u64 values (including 2^62, 2^63, and 2^64 - 2048) round-trip losslessly.
    for v in [
        0u64,
        1,
        (1u64 << 53) - 1,
        1u64 << 53,
        1u64 << 62,
        1u64 << 63,
        u64::MAX - 2047, // 18_446_744_073_709_549_568: largest exact f64 < 2^64
    ] {
        let js_val = to_js(&mut vm, &v).unwrap_or_else(|e| panic!("to_js({v}u64) failed: {e}"));
        let back: u64 =
            from_js(&vm, js_val).unwrap_or_else(|e| panic!("from_js::<u64>({v}) failed: {e}"));
        assert_eq!(back, v);
    }

    // deserialize_any path (untagged enum) also preserves u64 in [2^63, 2^64).
    #[derive(Debug, PartialEq, Deserialize)]
    #[serde(untagged)]
    enum IntOrFloat {
        U64(u64),
        I64(i64),
        F64(f64),
    }
    let js_pow63 = to_js(&mut vm, &(1u64 << 63)).unwrap();
    assert_eq!(
        from_js::<IntOrFloat>(&vm, js_pow63).unwrap(),
        IntOrFloat::U64(1u64 << 63)
    );
    assert!(from_js::<i64>(&vm, js_pow63).is_err());
    assert!(
        from_js::<u64>(
            &vm,
            ibex_value::Value::from_f64(18_446_744_073_709_551_616.0)
        )
        .is_err()
    );

    // Inexact u64 values must fail serialization clearly rather than silently rounding.
    for v in [
        9_007_199_254_740_993u64, // 2^53 + 1
        (1u64 << 63) + 1,
        u64::MAX - 2046,
        u64::MAX,
    ] {
        let err = to_js(&mut vm, &v).unwrap_err();
        assert!(
            err.0.contains("losslessly"),
            "expected lossless refusal for {v}u64, got: {err}"
        );
    }

    // Exactly representable i64 values round-trip losslessly.
    for v in [
        i64::MIN,
        -(1i64 << 62),
        -(1i64 << 53),
        -((1i64 << 53) - 1),
        0,
        (1i64 << 53) - 1,
        1i64 << 53,
        1i64 << 62,
        i64::MAX - 1023, // 9_223_372_036_854_774_784: largest exact f64 < 2^63
    ] {
        let js_val = to_js(&mut vm, &v).unwrap_or_else(|e| panic!("to_js({v}i64) failed: {e}"));
        let back: i64 =
            from_js(&vm, js_val).unwrap_or_else(|e| panic!("from_js::<i64>({v}) failed: {e}"));
        assert_eq!(back, v);
    }

    // Inexact i64 values must also fail serialization cleanly.
    for v in [
        i64::MIN + 1,
        -9_007_199_254_740_993i64,
        9_007_199_254_740_993i64,
        i64::MAX - 1022,
        i64::MAX,
    ] {
        let err = to_js(&mut vm, &v).unwrap_err();
        assert!(
            err.0.contains("losslessly"),
            "expected lossless refusal for {v}i64, got: {err}"
        );
    }
}

#[test]
fn roundtrip_nested_maps_vecs_and_cycle_rejection() {
    use serde::de::{self, SeqAccess, Visitor};
    use std::collections::BTreeMap;
    use std::fmt;

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let mut map: BTreeMap<String, Vec<i64>> = BTreeMap::new();
    map.insert("primes".into(), vec![2, 3, 5, 7]);
    map.insert("empty".into(), vec![]);
    let js_val = to_js(&mut vm, &map).unwrap();
    let back: BTreeMap<String, Vec<i64>> = from_js(&vm, js_val).unwrap();
    assert_eq!(back, map);

    // Circular JS object rejected cleanly without recursing!
    let ibc = compile_source(
        "globalThis.cyc = { a: 1 }; globalThis.cyc.self = globalThis.cyc;",
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();
    let cyc = vm.get_global("cyc");
    let err = from_js::<BTreeMap<String, i64>>(&vm, cyc).unwrap_err();
    assert!(err.0.contains("circular"), "got: {err}");

    // Sparse array & exponential DAG rejected cleanly without host OOM!
    let ibc2 = compile_source(
        r#"
        globalThis.sparse = new Array(4294967295);
        let a = [1, 1];
        for (let i = 0; i < 20; i++) a = [a, a];
        globalThis.dag = a;
        globalThis.negZero = -0;
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc2).unwrap();
    let sparse_val = vm.get_global("sparse");
    assert!(from_js::<Vec<Option<i64>>>(&vm, sparse_val).is_err());

    struct AnyTree;
    impl<'de> de::Deserialize<'de> for AnyTree {
        fn deserialize<D: de::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            struct V;
            impl<'de> Visitor<'de> for V {
                type Value = AnyTree;
                fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                    f.write_str("any tree")
                }
                fn visit_i64<E>(self, _: i64) -> Result<Self::Value, E> {
                    Ok(AnyTree)
                }
                fn visit_f64<E>(self, _: f64) -> Result<Self::Value, E> {
                    Ok(AnyTree)
                }
                fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                    while seq.next_element::<AnyTree>()?.is_some() {}
                    Ok(AnyTree)
                }
            }
            deserializer.deserialize_any(V)
        }
    }
    let dag_val = vm.get_global("dag");
    assert!(from_js::<AnyTree>(&vm, dag_val).is_err());
    let nz_val = vm.get_global("negZero");
    let nz: f64 = from_js(&vm, nz_val).unwrap();
    assert!(nz == 0.0 && nz.is_sign_negative(), "expected -0.0");
}
