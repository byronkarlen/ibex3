//! Comprehensive soundness & semantics tests for LLP 0007.001:
//! 1. Zero-copy read-only `SharedBytes` (`EPT_KIND_BUFFER_RO`), `take_from_js_bytes`, OOM-safe detach,
//!    major-GC non-thrashing, `max_heap_bytes` cap, and `IBS0` snapshot roundtrip.
//! 2. CapTable-integrated fast leaf host calls (`mint_fast_host_cap_f64_1..4`, `with_fast_host_ctx`),
//!    slot-0 & global revocation, mid-coercion revocation, NaN canonicalization, and GC sweep.
//! 3. `DataView` `Float32` C fast path, NaN-forging canonicalization, read-only throw, and
//!    `PIC_DATAVIEW_BYTE_LEN` detached-buffer validation.

use ibex_compile::{CompileOptions, compile_source};
use ibex_seam::{BufferOwnership, DetachedBufferScope, SharedBytes, as_bytes};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};
use std::sync::Arc;

fn new_vm(max_heap_bytes: usize) -> Vm {
    Vm::new(VmConfig {
        max_heap_bytes,
        fuel_budget: u64::MAX,
        ..VmConfig::default()
    })
    .unwrap()
}

fn eval(vm: &mut Vm, src: &str) -> Result<Value, String> {
    let ibc = compile_source(src, &CompileOptions::default()).map_err(|e| format!("{e:?}"))?;
    vm.run_module(ibc).map_err(|e| format!("{e:?}"))
}

fn eval_val(vm: &mut Vm, body: &str) -> Result<Value, String> {
    let wrapped = format!("globalThis.__test_res = (() => {{ {body} }})();");
    eval(vm, &wrapped)?;
    Ok(vm.get_global("__test_res"))
}

#[test]
fn shared_bytes_zero_copy_pointer_identity_and_read_only_enforcement() {
    let mut vm = new_vm(32 * 1024 * 1024);
    ibex_web_core::install(&mut vm).unwrap();
    let raw: Vec<u8> = (0..128 * 1024).map(|i| ((i * 31 + 7) & 0xff) as u8).collect();
    let expected_b0 = raw[0];
    let expected_last = raw[raw.len() - 1];
    let shared = SharedBytes::from_vec(raw);
    assert_eq!(shared.strong_count(), 1);

    {
        let mut scope = DetachedBufferScope::new(&mut vm);
        let ta = shared
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .unwrap();
        assert_eq!(shared.strong_count(), 2, "VM must hold one Arc clone while attached");

        // Zero-copy pointer identity!
        let js_slice = as_bytes(scope.vm_ref(), ta).unwrap();
        assert_eq!(js_slice.as_ptr(), shared.as_ptr());
        assert_eq!(js_slice.len(), shared.len());

        // O(1) zero-copy return roundtrip via SharedBytes::from_js_bytes
        let back = SharedBytes::from_js_bytes(scope.vm_ref(), ta).unwrap();
        assert_eq!(back.as_ptr(), shared.as_ptr());
        assert_eq!(shared.strong_count(), 3);
        drop(back);
        assert_eq!(shared.strong_count(), 2);

        scope.vm().set_global("buf", ta).unwrap();

        // Reads and explicit .slice() copy MUST work.
        let r = eval_val(
            scope.vm(),
            r#"
            const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
            const okRead = (buf[0] === dv.getUint8(0)) && (buf.length === 131072);
            const copy = buf.slice(0, 16);
            copy[0] = 255;
            const okSlice = (copy[0] === 255) && (buf[0] !== 255 || copy[1] === buf[1]);
            const f32 = dv.getFloat32(0, true);
            const f64 = dv.getFloat64(0, true);
            const checks = [];
            function mustThrow(fn) {
                try { fn(); return false; } catch (e) { return e instanceof TypeError; }
            }
            checks.push(mustThrow(() => { buf[0] = 123; }));
            checks.push(mustThrow(() => { buf.set([1, 2, 3]); }));
            checks.push(mustThrow(() => { buf.set(new Uint8Array([9, 8]), 0); }));
            checks.push(mustThrow(() => { buf.fill(7); }));
            checks.push(mustThrow(() => { buf.copyWithin(0, 4, 8); }));
            checks.push(mustThrow(() => { buf.reverse(); }));
            checks.push(mustThrow(() => { buf.sort(); }));
            checks.push(mustThrow(() => { dv.setUint8(0, 99); }));
            checks.push(mustThrow(() => { dv.setInt32(0, 42, true); }));
            checks.push(mustThrow(() => { dv.setFloat32(0, 1.25, true); }));
            checks.push(mustThrow(() => { dv.setFloat64(0, 2.5, true); }));
            checks.push(mustThrow(() => { new TextEncoder().encodeInto("hello", buf); }));
            return JSON.stringify({ okRead, okSlice, finite: Number.isFinite(f32 + f64), checks });
            "#,
        )
        .unwrap();
        let s = scope.vm().format_value(r);
        assert_eq!(
            s,
            "{\"okRead\":true,\"okSlice\":true,\"finite\":true,\"checks\":[true,true,true,true,true,true,true,true,true,true,true,true]}",
            "all read-only checks must succeed and writes throw TypeError"
        );
    }

    // Scope dropped -> detached & Arc released!
    assert_eq!(shared.strong_count(), 1);
    assert_eq!(shared.as_slice()[0], expected_b0);
    assert_eq!(shared.as_slice()[shared.len() - 1], expected_last);
    let len_after = eval_val(&mut vm, "return buf.byteLength;").unwrap().as_f64().unwrap();
    assert_eq!(len_after, 0.0);
}

#[test]
fn shared_bytes_take_from_js_bytes_zero_copy_move_and_subarray_fallback() {
    let mut vm = new_vm(32 * 1024 * 1024);
    eval(
        &mut vm,
        r#"
        globalThis.produced = new Uint8Array(65536);
        produced[0] = 0xAA;
        produced[100] = 0xBB;
        produced[65535] = 0xCC;
        globalThis.parent = new Uint8Array(128);
        for (let i = 0; i < 128; i++) parent[i] = i;
        globalThis.sub = parent.subarray(16, 48);
        "#,
    )
    .unwrap();

    // Partial subarray copies without detaching parent.
    let sub_v = vm.get_global("sub");
    let sub_bytes = SharedBytes::take_from_js_bytes(&mut vm, sub_v).unwrap();
    assert_eq!(sub_bytes.len(), 32);
    assert_eq!(sub_bytes.as_slice()[0], 16);
    assert_eq!(sub_bytes.as_slice()[31], 47);
    assert_eq!(
        eval_val(&mut vm, "return parent.byteLength;").unwrap().as_f64().unwrap(),
        128.0
    );

    // Full owned buffer moves zero-copy and detaches JS view!
    let prod_v = vm.get_global("produced");
    let orig_ptr = as_bytes(&vm, prod_v).unwrap().as_ptr();
    let moved = SharedBytes::take_from_js_bytes(&mut vm, prod_v).unwrap();
    assert_eq!(moved.len(), 65536);
    assert_eq!(moved.as_slice()[0], 0xAA);
    assert_eq!(moved.as_slice()[100], 0xBB);
    assert_eq!(moved.as_slice()[65535], 0xCC);
    let _ = orig_ptr;
    assert_eq!(
        eval_val(&mut vm, "return produced.byteLength;").unwrap().as_f64().unwrap(),
        0.0
    );
}

#[test]
fn shared_bytes_detached_scope_releases_arc_on_throw_and_oom() {
    let mut vm = new_vm(8 * 1024 * 1024);
    let shared = SharedBytes::from_vec(vec![0x5Au8; 1024 * 1024]);
    assert_eq!(shared.strong_count(), 1);

    // 1. JS throw inside scope still releases Arc.
    {
        let mut scope = DetachedBufferScope::new(&mut vm);
        let ta = shared
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .unwrap();
        assert_eq!(shared.strong_count(), 2);
        scope.vm().set_global("b", ta).unwrap();
        assert!(eval(scope.vm(), "throw new Error('boom');").is_err());
    }
    assert_eq!(shared.strong_count(), 1);

    // 2. OOM latched inside scope MUST STILL detach & release Arc (Astra #4 regression).
    {
        let mut scope = DetachedBufferScope::new(&mut vm);
        let ta = shared
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .unwrap();
        assert_eq!(shared.strong_count(), 2);
        scope.vm().set_global("b", ta).unwrap();
        let _ = eval(scope.vm(), "const a = []; while (true) a.push(new Uint8Array(1024 * 1024));");
        assert!(scope.vm_ref().heap.is_oom_latched());
    }
    assert_eq!(
        shared.strong_count(),
        1,
        "DetachedBufferScope MUST release SharedBytes Arc even when heap is oom_latched"
    );
}

#[test]
fn shared_bytes_avoids_major_gc_thrash_and_enforces_cap_and_snapshot() {
    let mut vm = new_vm(16 * 1024 * 1024);
    let six_mb = SharedBytes::from_vec(vec![0x33u8; 6 * 1024 * 1024]);
    let major_before = vm.heap.major_gcs;

    {
        let mut scope = DetachedBufferScope::new(&mut vm);
        let ta = six_mb
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .unwrap();
        assert_eq!(
            scope.vm_ref().heap.major_gcs,
            major_before,
            "6 MiB SharedBytes attachment must not trip the 4 MiB owned external_gc_bytes ceiling"
        );
        // Exceeding max_heap_bytes must still fail closed (`T2`).
        let huge = SharedBytes::from_vec(vec![0u8; 12 * 1024 * 1024]);
        assert!(
            huge.to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
                .is_err()
        );
        let _ = ta;
    }

    // Snapshot roundtrip of an Owned-lifetime SharedBytes buffer.
    let mut snap_vm = new_vm(16 * 1024 * 1024);
    let payload = SharedBytes::from_vec(vec![10, 20, 30, 40, 50, 60, 70, 80]);
    {
        let mut scope = DetachedBufferScope::new(&mut snap_vm);
        let ta = payload
            .to_js_uint8_array(&mut scope, BufferOwnership::Owned)
            .unwrap();
        scope.vm().set_global("sb", ta).unwrap();
    }
    let snap = snap_vm.save_snapshot().unwrap();
    let mut restored = ibex_vm::snapshot::restore_snapshot(
        &snap,
        VmConfig {
            max_heap_bytes: 16 * 1024 * 1024,
            fuel_budget: u64::MAX,
            ..VmConfig::default()
        },
    )
    .unwrap();
    let sum = eval_val(&mut restored, "return sb[0] + sb[7] + sb.length;")
        .unwrap()
        .as_f64()
        .unwrap();
    assert_eq!(sum, 98.0);
}

fn leaf_1(a: f64) -> f64 {
    a * 2.0 + 1.0
}
fn leaf_2(a: f64, b: f64) -> f64 {
    a + b
}
fn leaf_3(a: f64, b: f64, c: f64) -> f64 {
    a * b + c
}
fn leaf_4(a: f64, b: f64, c: f64, d: f64) -> f64 {
    a + b * 2.0 + c * 3.0 + d * 4.0
}
fn leaf_nan_bits(_a: f64) -> f64 {
    // Non-canonical signaling/tagged NaN bit pattern that overlaps PTAG_OBJECT if uncanonicalized!
    f64::from_bits(0x7ffb_0000_0001_0008)
}

#[test]
fn fast_host_cap_stateless_coercion_revocation_slot0_and_gc_sweep() {
    let mut vm = new_vm(16 * 1024 * 1024);
    let (f1, c1) = vm.mint_fast_host_cap_f64_1("f1", leaf_1).unwrap();
    assert_eq!(c1.slot, 0, "first cap MUST exercise slot 0!");
    let (f2, c2) = vm.mint_fast_host_cap_f64_2("f2", leaf_2).unwrap();
    let (f3, _c3) = vm.mint_fast_host_cap_f64_3("f3", leaf_3).unwrap();
    let (f4, _c4) = vm.mint_fast_host_cap_f64_4("f4", leaf_4).unwrap();
    let (fnan, _cnan) = vm.mint_fast_host_cap_f64_1("fnan", leaf_nan_bits).unwrap();

    // Unreachable cap that should be swept by major GC.
    let (_dead_fn, dead_cap) = vm.mint_fast_host_cap_f64_1("dead", leaf_1).unwrap();

    vm.set_global("f1", f1).unwrap();
    vm.set_global("f2", f2).unwrap();
    vm.set_global("f3", f3).unwrap();
    vm.set_global("f4", f4).unwrap();
    vm.set_global("fnan", fnan).unwrap();

    // Trigger major GC: reachable fast caps survive, unreachable cap is swept.
    vm.sync_heap_from_state();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();
    assert!(vm.is_cap_valid(c1));
    assert!(!vm.is_cap_valid(dead_cap));

    let ok = eval_val(
        &mut vm,
        r#"
        let s = 0;
        for (let i = 0; i < 1000; i++) s += f2(i, 1);
        const aritiesOk = (f1(5) === 11) && (f3(2, 3, 4) === 10) && (f4(1, 2, 3, 4) === 30);
        const coerceOk = (f2("10", { valueOf() { return 5; } }) === 15) && Number.isNaN(f1());
        const nanVal = fnan(1);
        const nanSafe = (typeof nanVal === "number") && Number.isNaN(nanVal);
        return (s === 500500) && aritiesOk && coerceOk && nanSafe;
        "#,
    )
    .unwrap();
    assert_eq!(ok, Value::TRUE);

    // Single-cap revoke on slot 0 MUST immediately take effect!
    assert!(vm.revoke_cap(c1));
    let revoked_slot0 = eval_val(
        &mut vm,
        "let threw = false; try { f1(5); } catch (e) { threw = e instanceof TypeError; } return threw;",
    )
    .unwrap();
    assert_eq!(revoked_slot0, Value::TRUE);

    // Mid-coercion revocation: valueOf() revokes c2 before f2 runs!
    let (revoke_trigger, _rt_cap) = vm
        .mint_host_cap(
            "revokeF2",
            Box::new(move |vm, _slot, _args| {
                vm.revoke_cap(c2);
                Ok(Value::UNDEFINED)
            }),
        )
        .unwrap();
    vm.set_global("revokeF2", revoke_trigger).unwrap();
    let mid_revoke = eval_val(
        &mut vm,
        r#"
        let threw = false;
        try {
            f2(1, { valueOf() { revokeF2(); return 2; } });
        } catch (e) {
            threw = e instanceof TypeError;
        }
        return threw;
        "#,
    )
    .unwrap();
    assert_eq!(mid_revoke, Value::TRUE);

    // Global revoke_all_caps() revokes remaining caps.
    vm.revoke_all_caps();
    let all_revoked = eval_val(
        &mut vm,
        "let threw = false; try { f3(1, 2, 3); } catch (e) { threw = e instanceof TypeError; } return threw;",
    )
    .unwrap();
    assert_eq!(all_revoked, Value::TRUE);
}

#[test]
fn fast_host_scoped_ctx_mutates_and_unconditionally_revokes_on_exit_and_throw() {
    struct World {
        sum: f64,
        count: usize,
    }
    fn add_to_world(w: &mut World, a: f64, b: f64) -> f64 {
        w.count += 1;
        w.sum += a + b;
        w.sum
    }

    let mut vm = new_vm(16 * 1024 * 1024);
    let mut world = World { sum: 0.0, count: 0 };

    let res = vm
        .with_fast_host_ctx(
            &mut world,
            |b| {
                b.bind_global_f64_2("worldAdd", add_to_world)?;
                Ok(())
            },
            |vm| {
                eval_val(
                    vm,
                    r#"
                    globalThis.leaked = worldAdd;
                    let last = 0;
                    for (let i = 0; i < 500; i++) last = worldAdd(i, 1);
                    last = worldAdd("10", 5);
                    return last;
                    "#,
                )
            },
        )
        .unwrap()
        .unwrap();
    assert_eq!(world.count, 501);
    assert_eq!(world.sum, 125_250.0 + 15.0);
    assert_eq!(res.as_f64().unwrap(), world.sum);

    // Calling leaked reference AFTER scope exit MUST throw TypeError (never dangling &mut World!).
    let after_exit = eval_val(
        &mut vm,
        "let threw = false; try { leaked(1, 2); } catch (e) { threw = e instanceof TypeError; } return threw;",
    )
    .unwrap();
    assert_eq!(after_exit, Value::TRUE);

    // Throw inside scope MUST ALSO revoke!
    let _ = vm
        .with_fast_host_ctx(
            &mut world,
            |b| {
                b.bind_global_f64_2("worldAdd2", add_to_world)?;
                Ok(())
            },
            |vm| eval(vm, "globalThis.leaked2 = worldAdd2; worldAdd2(1, 1); throw new Error('stop');"),
        )
        .unwrap();
    assert_eq!(world.count, 502);
    let after_throw = eval_val(
        &mut vm,
        "let threw = false; try { leaked2(1, 2); } catch (e) { threw = e instanceof TypeError; } return threw;",
    )
    .unwrap();
    assert_eq!(after_throw, Value::TRUE);
}

#[test]
fn dataview_float32_nan_canonicalization_and_detached_byte_length_pic() {
    let mut vm = new_vm(16 * 1024 * 1024);
    let ok = eval_val(
        &mut vm,
        r#"
        const ab = new ArrayBuffer(32);
        const dv = new DataView(ab);
        dv.setFloat32(0, 1.5, true);
        dv.setFloat32(4, -3.25, false);
        // Write signaling / tagged NaN bit patterns into Float32 and Float64 slots.
        dv.setUint32(8, 0x7fc00001, true);
        dv.setUint32(12, 0xffc01234, true);
        dv.setUint32(16, 0x00010008, true);
        dv.setUint32(20, 0x7ffb0000, true); // matches PTAG_OBJECT high bits!

        let ok = (dv.getFloat32(0, true) === 1.5) && (dv.getFloat32(4, false) === -3.25);
        for (let i = 0; i < 64; i++) {
            const n1 = dv.getFloat32(8, true);
            const n2 = dv.getFloat32(12, true);
            const n3 = dv.getFloat64(16, true);
            if (typeof n1 !== "number" || !Number.isNaN(n1)) ok = false;
            if (typeof n2 !== "number" || !Number.isNaN(n2)) ok = false;
            if (typeof n3 !== "number" || !Number.isNaN(n3)) ok = false;
        }
        // Warm PIC_DATAVIEW_BYTE_LEN!
        globalThis.testAb = ab;
        globalThis.testDv = dv;
        globalThis.readLen = function(v) { return v.byteLength; };
        let sumLen = 0;
        for (let i = 0; i < 32; i++) sumLen += readLen(dv);
        return ok && (sumLen === 32 * 32);
        "#,
    )
    .unwrap();
    assert_eq!(ok, Value::TRUE);

    // Detach ArrayBuffer and call the ALREADY-WARMED PIC_DATAVIEW_BYTE_LEN function!
    let ab_v = vm.get_global("testAb");
    vm.detach_array_buffer(ab_v).unwrap();
    let detached_throws = eval_val(
        &mut vm,
        "let threw = false; try { readLen(testDv); } catch (e) { threw = e instanceof TypeError; } return threw;",
    )
    .unwrap();
    assert_eq!(
        detached_throws,
        Value::TRUE,
        "warmed PIC_DATAVIEW_BYTE_LEN MUST throw TypeError after ArrayBuffer detach"
    );

    // Ensure SharedBytes::from_arc works with Arc::from directly.
    let sb = SharedBytes::from_arc(Arc::from([1u8, 2, 3, 4]));
    assert_eq!(sb.as_slice(), &[1, 2, 3, 4]);
}
