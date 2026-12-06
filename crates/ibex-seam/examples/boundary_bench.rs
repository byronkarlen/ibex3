//! Reproducible Rust <-> ibex3 data-boundary microbenchmark (`LLP 0007.001` & `LLP 0007.002`).
//!
//! Run with:
//! `cargo run --release -p ibex-seam --features serde --example boundary_bench`

use ibex_compile::{CompileOptions, compile_source};
#[cfg(feature = "serde")]
use ibex_seam::serde_bridge::{SerdeLimits, from_js_with_limits, to_js};
use ibex_seam::{
    ArrayView, BufferOwnership, ContractShape, DetachedBufferScope, SharedBytes, as_bytes,
    as_str_cow, end_seam_turn, intern_borrowed_ascii, push_rows_array_with, register_record_shape,
};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig, alloc_external_native_fn, register_external_native};
#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};
use std::hint::black_box;
use std::time::Instant;

const NHOT: usize = 100_000;
const NROWS: usize = 10_000;
const BULK_BYTES: usize = 1024 * 1024;

const JS_BENCH: &str = r#"
function w1_ext() {
    const f = host_add_ext;
    let s = 0;
    for (let i = 0; i < 100000; i++) s += f(i, 5);
    return s;
}
function w1_fast() {
    const f = host_add_fast;
    let s = 0;
    for (let i = 0; i < 100000; i++) s += f(i, 5);
    return s;
}
function w1_scoped() {
    const f = host_add_scoped;
    let s = 0;
    for (let i = 0; i < 100000; i++) s += f(i, 5);
    return s;
}
function w1_str_cap(s) {
    const f = host_measure_cap;
    let acc = 0;
    for (let i = 0; i < 100000; i++) acc += f(s, 12);
    return acc;
}
function w1_str_fast(s) {
    const f = host_measure_fast;
    let acc = 0;
    for (let i = 0; i < 100000; i++) acc += f(s, 12);
    return acc;
}
function w1_bytes_cap(u8) {
    const f = host_hash_cap;
    let acc = 0;
    for (let i = 0; i < 100000; i++) acc += f(u8);
    return acc;
}
function w1_bytes_fast(u8) {
    const f = host_hash_fast;
    let acc = 0;
    for (let i = 0; i < 100000; i++) acc += f(u8);
    return acc;
}
function w2_objs(rows) {
    let val = 0, symLen = 0;
    for (let i = 0; i < rows.length; i++) {
        const r = rows[i];
        if (r.active) {
            val += r.price * r.qty;
            symLen += r.symbol.length;
        }
    }
    return val + symLen;
}
function w2_ab(u8, n) {
    const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
    let val = 0;
    for (let i = 0; i < n; i++) {
        const off = i * 32;
        if (dv.getUint8(off + 24) !== 0) {
            const p = dv.getFloat64(off + 8, true);
            const q = dv.getFloat64(off + 16, true);
            val += p * q;
        }
    }
    return val;
}
function w2_ab_f32(u8, n) {
    const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
    let val = 0;
    for (let i = 0; i < n; i++) {
        const off = i * 24;
        const id = dv.getUint32(off, true);
        const x = dv.getFloat32(off + 4, true);
        const y = dv.getFloat32(off + 8, true);
        const vx = dv.getFloat32(off + 12, true);
        const vy = dv.getFloat32(off + 16, true);
        const fl = dv.getUint32(off + 20, true);
        if ((fl & 1) !== 0) val += (x + vx) * (y + vy) + (id & 7);
    }
    return val;
}
function w5_bytes(u8) {
    let s = 0;
    for (let i = 0; i < u8.length; i += 16384) s += u8[i];
    return s + u8.length;
}
function w5_make_bytes(n) {
    const u8 = new Uint8Array(n);
    u8[0] = 42;
    u8[n - 1] = 99;
    return u8;
}
function w5_str(s) {
    return s.length + s.charCodeAt(0) + s.charCodeAt(524288) + s.charCodeAt(s.length - 1);
}
"#;

#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
struct Row {
    id: u32,
    price: f64,
    qty: f64,
    active: bool,
    symbol: String,
}

#[cfg(feature = "serde")]
#[derive(Deserialize)]
#[allow(dead_code)]
struct RowRef<'a> {
    id: u32,
    price: f64,
    qty: f64,
    active: bool,
    symbol: &'a str,
}

fn bench(warmup: usize, iters: usize, mut f: impl FnMut(usize)) -> f64 {
    for i in 0..warmup {
        f(i);
    }
    let mut times = Vec::with_capacity(iters);
    for i in 0..iters {
        let t0 = Instant::now();
        f(warmup + i);
        times.push(t0.elapsed().as_secs_f64() * 1e6);
    }
    times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    times[times.len() / 2]
}

fn host_add_ext(_vm: &mut Vm, _this: Value, args: &[Value], _op: u16) -> Result<Value, Value> {
    let a = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
    let b = args.get(1).and_then(|v| v.as_f64()).unwrap_or(0.0);
    Ok(Value::from_f64(a + b))
}

fn host_add_fast(a: f64, b: f64) -> f64 {
    a + b
}

struct AccState {
    bias: f64,
    calls: u64,
}

fn host_add_scoped(state: &mut AccState, a: f64, b: f64) -> f64 {
    state.calls += 1;
    a + b + state.bias
}

fn main() {
    let rows: Vec<Row> = (0..NROWS)
        .map(|i| Row {
            id: i as u32,
            price: 10.0 + (i % 500) as f64 * 0.25,
            qty: 1.0 + (i % 20) as f64,
            active: (i & 1) == 0,
            symbol: format!("SYM{:04}", i % 256),
        })
        .collect();

    // Packed 32-byte rows (matches original cross-engine harness W2_ab: u32 + f64 + f64 + u8)
    let mut packed32 = vec![0u8; NROWS * 32];
    for (i, r) in rows.iter().enumerate() {
        let o = i * 32;
        packed32[o..o + 4].copy_from_slice(&r.id.to_le_bytes());
        packed32[o + 8..o + 16].copy_from_slice(&r.price.to_le_bytes());
        packed32[o + 16..o + 24].copy_from_slice(&r.qty.to_le_bytes());
        packed32[o + 24] = u8::from(r.active);
    }

    // Packed 24-byte f32 rows (65,000 DataView calls per pass: 2 u32 + 4 f32 per row)
    let mut packed_f32 = vec![0u8; NROWS * 24];
    for i in 0..NROWS {
        let o = i * 24;
        packed_f32[o..o + 4].copy_from_slice(&(i as u32).to_le_bytes());
        packed_f32[o + 4..o + 8].copy_from_slice(&((i as f32) * 0.1).to_le_bytes());
        packed_f32[o + 8..o + 12].copy_from_slice(&((i as f32) * 0.2).to_le_bytes());
        packed_f32[o + 12..o + 16].copy_from_slice(&1.5f32.to_le_bytes());
        packed_f32[o + 16..o + 20].copy_from_slice(&2.5f32.to_le_bytes());
        packed_f32[o + 20..o + 24].copy_from_slice(&((i as u32) & 3).to_le_bytes());
    }

    let bulk_shared = SharedBytes::from_vec((0..BULK_BYTES).map(|i| (i & 0xff) as u8).collect());
    let big_str: String = "abcdefghij".repeat(BULK_BYTES / 10 + 1)[..BULK_BYTES].to_owned();

    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 64 * 1024 * 1024,
        fuel_budget: u64::MAX,
        ..VmConfig::default()
    })
    .unwrap();

    let mod_id = register_external_native(&mut vm, host_add_ext);
    let ext_fn = alloc_external_native_fn(&mut vm, "host_add_ext", mod_id, 0).unwrap();
    vm.set_global("host_add_ext", Value::from_object(ext_fn))
        .unwrap();

    let (fast_fn, _fast_cap) = vm
        .mint_fast_host_cap_f64_2("host_add_fast", host_add_fast)
        .unwrap();
    vm.set_global("host_add_fast", fast_fn).unwrap();

    let ibc = compile_source(JS_BENCH, &CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();

    let root_global = |vm: &mut Vm, name: &str| {
        let v = vm.get_global(name);
        vm.push_root(v)
    };
    let r_w1_ext = root_global(&mut vm, "w1_ext");
    let r_w1_fast = root_global(&mut vm, "w1_fast");
    let r_w1_scoped = root_global(&mut vm, "w1_scoped");
    let r_w2_objs = root_global(&mut vm, "w2_objs");
    let r_w2_ab = root_global(&mut vm, "w2_ab");
    let r_w2_ab_f32 = root_global(&mut vm, "w2_ab_f32");
    let r_w5_bytes = root_global(&mut vm, "w5_bytes");
    let r_w5_make = root_global(&mut vm, "w5_make_bytes");
    let r_w5_str = root_global(&mut vm, "w5_str");
    let r_w1_str_cap = root_global(&mut vm, "w1_str_cap");
    let r_w1_str_fast = root_global(&mut vm, "w1_str_fast");
    let r_w1_bytes_cap = root_global(&mut vm, "w1_bytes_cap");
    let r_w1_bytes_fast = root_global(&mut vm, "w1_bytes_fast");

    let (cap_str_fn, _) = vm
        .mint_host_cap(
            "host_measure_cap",
            Box::new(|vm, _slot, args| {
                let s = args.first().and_then(|&v| as_str_cow(vm, v)).unwrap_or_default();
                let sz = args.get(1).and_then(|v| v.as_f64()).unwrap_or(0.0);
                Ok(Value::from_f64((s.len() as f64) * sz))
            }),
        )
        .unwrap();
    vm.set_global("host_measure_cap", cap_str_fn).unwrap();
    let (cap_bytes_fn, _) = vm
        .mint_host_cap(
            "host_hash_cap",
            Box::new(|vm, _slot, args| {
                let b = args.first().and_then(|&v| as_bytes(vm, v)).unwrap_or(&[]);
                let h = b.first().copied().unwrap_or(0) as f64 + b.len() as f64;
                Ok(Value::from_f64(h))
            }),
        )
        .unwrap();
    vm.set_global("host_hash_cap", cap_bytes_fn).unwrap();

    let w1_ext_us = bench(3, 11, |it| {
        let f = vm.root_at(r_w1_ext);
        let v = vm.call_value(f, Value::UNDEFINED, &[]).unwrap().as_f64().unwrap();
        if it == 0 {
            assert_eq!(v as i64, 5_000_450_000);
        }
    });

    let w1_fast_us = bench(3, 11, |it| {
        let f = vm.root_at(r_w1_fast);
        let v = vm.call_value(f, Value::UNDEFINED, &[]).unwrap().as_f64().unwrap();
        if it == 0 {
            assert_eq!(v as i64, 5_000_450_000);
        }
    });

    let mut acc = AccState { bias: 0.0, calls: 0 };
    let w1_scoped_us = vm
        .with_fast_host_ctx(
            &mut acc,
            |b| {
                b.bind_global_f64_2("host_add_scoped", host_add_scoped)?;
                Ok(())
            },
            |vm| {
                bench(3, 11, |it| {
                    let f = vm.root_at(r_w1_scoped);
                    let v = vm.call_value(f, Value::UNDEFINED, &[]).unwrap().as_f64().unwrap();
                    if it == 0 {
                        assert_eq!(v as i64, 5_000_450_000);
                    }
                })
            },
        )
        .unwrap();
    assert_eq!(acc.calls, (14 * NHOT) as u64);

    let reg = register_record_shape(
        &mut vm,
        &[
            ("id".to_owned(), ContractShape::Number),
            ("price".to_owned(), ContractShape::Number),
            ("qty".to_owned(), ContractShape::Number),
            ("active".to_owned(), ContractShape::Bool),
            ("symbol".to_owned(), ContractShape::String),
        ],
    );

    let w2_seam_us = bench(2, 7, |_| {
        let arr = push_rows_array_with(&mut vm, &reg, rows.len(), |i, w| {
            let r = &rows[i];
            w.set_f64(0, r.id as f64)?;
            w.set_f64(1, r.price)?;
            w.set_f64(2, r.qty)?;
            w.set_bool(3, r.active);
            unsafe { w.set_str_borrowed(4, r.symbol.as_bytes()) }?;
            Ok(())
        })
        .unwrap();
        let f = vm.root_at(r_w2_objs);
        black_box(vm.call_value(f, Value::UNDEFINED, &[arr]).unwrap().as_f64().unwrap());
        end_seam_turn(&mut vm).unwrap();
    });

    let packed32_shared = SharedBytes::from_vec(packed32);
    let w2_ab_us = bench(3, 11, |_| {
        let f = vm.root_at(r_w2_ab);
        let mut scope = DetachedBufferScope::new(&mut vm);
        let ta = packed32_shared
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .unwrap();
        black_box(
            scope
                .vm()
                .call_value(f, Value::UNDEFINED, &[ta, Value::from_f64(NROWS as f64)])
                .unwrap()
                .as_f64()
                .unwrap(),
        );
    });

    let packed_f32_shared = SharedBytes::from_vec(packed_f32);
    let w2_ab_f32_us = bench(3, 11, |_| {
        let f = vm.root_at(r_w2_ab_f32);
        let mut scope = DetachedBufferScope::new(&mut vm);
        let ta = packed_f32_shared
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .unwrap();
        black_box(
            scope
                .vm()
                .call_value(f, Value::UNDEFINED, &[ta, Value::from_f64(NROWS as f64)])
                .unwrap()
                .as_f64()
                .unwrap(),
        );
    });

    let held_rows = push_rows_array_with(&mut vm, &reg, rows.len(), |i, w| {
        let r = &rows[i];
        w.set_f64(0, r.id as f64)?;
        w.set_f64(1, r.price)?;
        w.set_f64(2, r.qty)?;
        w.set_bool(3, r.active);
        w.set_str_copied(4, &r.symbol)?;
        Ok(())
    })
    .unwrap();
    end_seam_turn(&mut vm).unwrap();
    let r_held = vm.push_root(held_rows);

    let w3_seam_us = bench(3, 11, |_| {
        let hv = vm.root_at(r_held);
        let av = ArrayView::new(&vm, hv).unwrap();
        let mut vs = 0.0f64;
        let mut ss = 0usize;
        for rv in av.iter_records(&reg) {
            let rv = rv.unwrap();
            if rv.get_bool(3).unwrap_or(false) {
                vs += rv.get_f64(1).unwrap_or(0.0) * rv.get_f64(2).unwrap_or(0.0);
                ss += rv.get_ascii_str(4).unwrap_or("").len();
            }
        }
        black_box(vs + ss as f64);
    });

    let w5a_ro_us = bench(3, 11, |_| {
        let f = vm.root_at(r_w5_bytes);
        let mut scope = DetachedBufferScope::new(&mut vm);
        let ta = bulk_shared
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .unwrap();
        let v = scope
            .vm()
            .call_value(f, Value::UNDEFINED, &[ta])
            .unwrap()
            .as_f64()
            .unwrap();
        let back = SharedBytes::from_js_bytes(scope.vm_ref(), ta).unwrap();
        assert_eq!(back.as_ptr(), bulk_shared.as_ptr());
        black_box((v, back.len()));
    });

    let w5a_take_us = bench(3, 11, |_| {
        let f = vm.root_at(r_w5_make);
        let ta = vm
            .call_value(f, Value::UNDEFINED, &[Value::from_f64(BULK_BYTES as f64)])
            .unwrap();
        let taken = SharedBytes::take_from_js_bytes(&mut vm, ta).unwrap();
        assert_eq!(taken.len(), BULK_BYTES);
        assert_eq!(taken.as_slice()[0], 42);
        black_box(taken);
    });

    let w5b_us = bench(3, 11, |_| {
        let js_s = unsafe { intern_borrowed_ascii(&mut vm, big_str.as_bytes()).unwrap() };
        let f = vm.root_at(r_w5_str);
        black_box(vm.call_value(f, Value::UNDEFINED, &[js_s]).unwrap().as_f64().unwrap());
        end_seam_turn(&mut vm).unwrap();
    });

    // LLP 0007.002: 100k chatty string & bytes host calls (CapTable zero-copy baseline vs CapFast desc)
    let sample_str = Value::from_string(vm.alloc_ascii_fast(b"Hello, World!").unwrap());
    let r_sample_str = vm.push_root(sample_str);
    let w1_str_cap_us = bench(2, 7, |_| {
        let f = vm.root_at(r_w1_str_cap);
        let s = vm.root_at(r_sample_str);
        black_box(vm.call_value(f, Value::UNDEFINED, &[s]).unwrap().as_f64().unwrap());
    });
    let mut slice_state = AccState { bias: 0.0, calls: 0 };
    let w1_str_fast_us = vm
        .with_fast_host_ctx(
            &mut slice_state,
            |b| {
                b.bind_global("host_measure_fast", |st: &mut AccState, s: &str, sz: f64| {
                    st.calls += 1;
                    (s.len() as f64) * sz + st.bias
                })?;
                Ok(())
            },
            |vm| {
                bench(2, 7, |_| {
                    let f = vm.root_at(r_w1_str_fast);
                    let s = vm.root_at(r_sample_str);
                    black_box(vm.call_value(f, Value::UNDEFINED, &[s]).unwrap().as_f64().unwrap());
                })
            },
        )
        .unwrap();

    let small_shared = SharedBytes::from_vec(vec![7u8; 64]);
    let w1_bytes_cap_us = bench(2, 7, |_| {
        let f = vm.root_at(r_w1_bytes_cap);
        let mut scope = DetachedBufferScope::new(&mut vm);
        let ta = small_shared
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .unwrap();
        black_box(scope.vm().call_value(f, Value::UNDEFINED, &[ta]).unwrap().as_f64().unwrap());
    });
    let w1_bytes_fast_us = vm
        .with_fast_host_ctx(
            &mut slice_state,
            |b| {
                b.bind_global("host_hash_fast", |st: &mut AccState, buf: &[u8]| {
                    st.calls += 1;
                    buf.first().copied().unwrap_or(0) as f64 + buf.len() as f64
                })?;
                Ok(())
            },
            |vm| {
                bench(2, 7, |_| {
                    let f = vm.root_at(r_w1_bytes_fast);
                    let mut scope = DetachedBufferScope::new(vm);
                    let ta = small_shared
                        .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
                        .unwrap();
                    black_box(
                        scope
                            .vm()
                            .call_value(f, Value::UNDEFINED, &[ta])
                            .unwrap()
                            .as_f64()
                            .unwrap(),
                    );
                })
            },
        )
        .unwrap();

    #[cfg(feature = "serde")]
    let (w2_serde_push_us, w2_serde_total_us, w3_serde_owned_us, w3_serde_borrowed_us) = {
        let limits = SerdeLimits {
            max_nodes: 200_000,
            max_bytes: 16 * 1024 * 1024,
            ..SerdeLimits::default()
        };
        let push_only = bench(2, 7, |_| {
            black_box(to_js(&mut vm, &rows).unwrap());
        });
        let push_and_run = bench(2, 7, |_| {
            let arr = to_js(&mut vm, &rows).unwrap();
            let f = vm.root_at(r_w2_objs);
            black_box(vm.call_value(f, Value::UNDEFINED, &[arr]).unwrap().as_f64().unwrap());
        });
        let pull_owned = bench(2, 7, |_| {
            let hv = vm.root_at(r_held);
            let back: Vec<Row> = from_js_with_limits(&vm, hv, limits).unwrap();
            black_box(back.len());
        });
        let pull_borrowed = bench(2, 7, |_| {
            let hv = vm.root_at(r_held);
            let back: Vec<RowRef<'_>> = from_js_with_limits(&vm, hv, limits).unwrap();
            let mut vs = 0.0f64;
            let mut ss = 0usize;
            for r in &back {
                if r.active {
                    vs += r.price * r.qty;
                    ss += r.symbol.len();
                }
            }
            black_box(vs + ss as f64);
        });
        (push_only, push_and_run, pull_owned, pull_borrowed)
    };

    println!("=== ibex3 Rust <-> JS Boundary Benchmark (Interpreter, Release) ===");
    println!("W1  100k host calls (ExternalNative): {:8.2} us ({:5.2} ns/call)", w1_ext_us, w1_ext_us * 1000.0 / NHOT as f64);
    println!("W1  100k host calls (CapFast leaf):   {:8.2} us ({:5.2} ns/call)", w1_fast_us, w1_fast_us * 1000.0 / NHOT as f64);
    println!("W1  100k host calls (Scoped &mut S):  {:8.2} us ({:5.2} ns/call)", w1_scoped_us, w1_scoped_us * 1000.0 / NHOT as f64);
    println!("W1s 100k &str calls (CapTable cow):   {:8.2} us ({:5.2} ns/call)", w1_str_cap_us, w1_str_cap_us * 1000.0 / NHOT as f64);
    println!("W1s 100k &str calls (CapFast desc):   {:8.2} us ({:5.2} ns/call)", w1_str_fast_us, w1_str_fast_us * 1000.0 / NHOT as f64);
    println!("W1b 100k &[u8] calls (CapTable view): {:8.2} us ({:5.2} ns/call)", w1_bytes_cap_us, w1_bytes_cap_us * 1000.0 / NHOT as f64);
    println!("W1b 100k &[u8] calls (CapFast desc):  {:8.2} us ({:5.2} ns/call)", w1_bytes_fast_us, w1_bytes_fast_us * 1000.0 / NHOT as f64);
    println!("W2a 10k objects (RowWriter+Arena):    {:8.2} us", w2_seam_us);
    #[cfg(feature = "serde")]
    {
        println!("W2a 10k objects (serde to_js only):   {:8.2} us", w2_serde_push_us);
        println!("W2a 10k objects (serde to_js + JS):   {:8.2} us", w2_serde_total_us);
    }
    println!("W2b 10k packed f64 rows (DataView):   {:8.2} us", w2_ab_us);
    println!("W2b 10k packed f32 rows (60k DV):     {:8.2} us", w2_ab_f32_us);
    println!("W3  10k objects pull (ArrayView):     {:8.2} us", w3_seam_us);
    #[cfg(feature = "serde")]
    {
        println!("W3  10k objects pull (serde owned):   {:8.2} us", w3_serde_owned_us);
        println!("W3  10k objects pull (serde &str):    {:8.2} us", w3_serde_borrowed_us);
    }
    println!("W5a 1 MiB SharedBytes RO roundtrip:   {:8.2} us", w5a_ro_us);
    println!("W5a 1 MiB JS->Rust zero-copy move:    {:8.2} us", w5a_take_us);
    println!("W5b 1 MiB ASCII string borrowed:      {:8.2} us", w5b_us);
}
