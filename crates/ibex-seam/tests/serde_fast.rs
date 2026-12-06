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

    // Edge cases: -0.0, fractional, out-of-range, 2^63, NaN, Inf, and wrong types must error.
    assert!(from_js::<u8>(&vm, ibex_value::Value::from_f64(-0.0)).is_err());
    assert!(from_js::<i32>(&vm, ibex_value::Value::from_f64(-0.0)).is_err());
    assert!(from_js::<i64>(&vm, ibex_value::Value::from_f64(-0.0)).is_err());
    assert!(from_js::<u64>(&vm, ibex_value::Value::from_f64(-0.0)).is_err());
    assert!(from_js::<u16>(&vm, ibex_value::Value::from_f64(1.5)).is_err());
    assert!(from_js::<u8>(&vm, ibex_value::Value::from_f64(256.0)).is_err());
    assert!(from_js::<u16>(&vm, ibex_value::Value::from_f64(-1.0)).is_err());
    assert!(from_js::<i64>(&vm, ibex_value::Value::from_f64(9_223_372_036_854_775_808.0)).is_err());
    assert!(from_js::<u64>(&vm, ibex_value::Value::from_f64(9_223_372_036_854_775_808.0)).is_err());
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
    assert!(from_js_with_limits::<bool>(&vm, ibex_value::Value::from_bool(true), tiny_nodes).is_err());
    let s_ten = to_js(&mut vm, &"0123456789").unwrap();
    let tiny_bytes = SerdeLimits {
        max_bytes: 5,
        ..SerdeLimits::default()
    };
    assert!(from_js_with_limits::<&str>(&vm, s_ten, tiny_bytes).is_err());
    assert!(from_js_with_limits::<String>(&vm, s_ten, tiny_bytes).is_err());
}
