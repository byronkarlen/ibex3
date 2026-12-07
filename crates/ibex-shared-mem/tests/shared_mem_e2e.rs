//! Comprehensive integration, concurrency, security, GC-cap, timeout-race, and snapshot
//! tests for opt-in `ibex-shared-mem` (`LLP 0012`).

use ibex_compile::compile_source;
use ibex_shared_mem::{
    SharedMemPolicy, SharedMemWakeup, WaiterRegistration, alloc_shared_backing, drain_wait_async,
    export_shared_buffer, import_shared_buffer, install, pending_wait_async_count,
};
use ibex_vm::{Vm, VmConfig, VmError, save_snapshot};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

fn run_js(vm: &mut Vm, src: &str) -> Result<ibex_value::Value, VmError> {
    let wrapped = format!("globalThis.__test_res = (function() {{\n{src}\n}})();");
    let ibc = compile_source(&wrapped, &ibex_compile::CompileOptions::default())
        .expect("compile_source failed");
    let _ = vm.run_module(ibc)?;
    Ok(vm.get_global("__test_res"))
}

fn new_opt_in_vm(policy: SharedMemPolicy) -> Vm {
    let cfg = VmConfig {
        lockdown: false,
        ..Default::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    install(&mut vm, policy).unwrap();
    vm
}

#[test]
fn ambient_globals_absent_without_install() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let v = run_js(
        &mut vm,
        r#"
        return typeof SharedArrayBuffer === "undefined" && typeof Atomics === "undefined";
        "#,
    )
    .unwrap();
    assert_eq!(v.as_bool(), Some(true));
}

#[test]
fn sab_brand_separation_and_es2024_surface() {
    let mut vm = new_opt_in_vm(SharedMemPolicy::default());
    let v = run_js(
        &mut vm,
        r#"
        const sab = new SharedArrayBuffer(16);
        const ab = new ArrayBuffer(16);

        // Brand checks: ArrayBuffer.prototype.* MUST reject SAB, and vice versa
        let abByteLenThrew = false;
        try { Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "byteLength").get.call(sab); }
        catch (e) { abByteLenThrew = e instanceof TypeError; }

        let abSliceThrew = false;
        try { ArrayBuffer.prototype.slice.call(sab, 0, 4); }
        catch (e) { abSliceThrew = e instanceof TypeError; }

        let abTransferThrew = false;
        try { ArrayBuffer.prototype.transfer.call(sab); }
        catch (e) { abTransferThrew = e instanceof TypeError; }

        let sabByteLenThrew = false;
        try { Object.getOwnPropertyDescriptor(SharedArrayBuffer.prototype, "byteLength").get.call(ab); }
        catch (e) { sabByteLenThrew = e instanceof TypeError; }

        let sabSliceThrew = false;
        try { SharedArrayBuffer.prototype.slice.call(ab, 0, 4); }
        catch (e) { sabSliceThrew = e instanceof TypeError; }

        let noNewThrew = false;
        try { SharedArrayBuffer(16); }
        catch (e) { noNewThrew = e instanceof TypeError; }

        let atomicsCtorThrew = false;
        try { new Atomics.add(); }
        catch (e) { atomicsCtorThrew = e instanceof TypeError; }

        // Basic TypedArray + DataView + slice + toStringTag + ArrayBuffer.isView
        const u8 = new Uint8Array(sab);
        u8.set([10, 20, 30, 40, 50, 60, 70, 80]);
        const sliced = sab.slice(2, 6);
        const su8 = new Uint8Array(sliced);
        const dv = new DataView(sab);
        dv.setInt32(8, 0x12345678, true);

        const checks = {
            bl: sab.byteLength === 16,
            tagSab: Object.prototype.toString.call(sab) === "[object SharedArrayBuffer]",
            tagAtomics: Object.prototype.toString.call(Atomics) === "[object Atomics]",
            isViewU8: ArrayBuffer.isView(u8) === true,
            isViewDv: ArrayBuffer.isView(dv) === true,
            inst: sliced instanceof SharedArrayBuffer,
            sbl: sliced.byteLength === 4,
            s0: su8[0] === 30,
            s3: su8[3] === 60,
            dv32: dv.getInt32(8, true) === 0x12345678,
            abByteLenThrew, abSliceThrew, abTransferThrew,
            sabByteLenThrew, sabSliceThrew, noNewThrew, atomicsCtorThrew,
        };
        const bad = Object.keys(checks).filter(k => !checks[k]);
        if (bad.length) throw new Error("bad: " + bad.join(",") + " toStr=" + Object.prototype.toString.call(sab));
        return true;
        "#,
    )
    .unwrap();
    assert_eq!(v.as_bool(), Some(true));
}

#[test]
fn atomics_all_integer_types_rmw_and_non_shared() {
    let mut vm = new_opt_in_vm(SharedMemPolicy::default());
    let v = run_js(
        &mut vm,
        r#"
        const sab = new SharedArrayBuffer(64);
        const i8 = new Int8Array(sab, 0, 4);
        const u16 = new Uint16Array(sab, 8, 4);
        const i32 = new Int32Array(sab, 16, 4);
        const bi64 = new BigInt64Array(sab, 32, 4);

        // store returns coerced value (ToIntegerOrInfinity / ToBigInt), NOT truncated
        const s1 = Atomics.store(i8, 0, 260);
        const l1 = Atomics.load(i8, 0); // 4
        const a1 = Atomics.add(i8, 0, 10); // old=4, new=14
        const sub1 = Atomics.sub(i8, 0, 20); // old=14, new=-6
        const i8after = Atomics.load(i8, 0);

        Atomics.store(u16, 1, 0x0f0f);
        const or1 = Atomics.or(u16, 1, 0x00f0);
        const and1 = Atomics.and(u16, 1, 0x0fff);
        const xor1 = Atomics.xor(u16, 1, 0x00ff);
        const ex1 = Atomics.exchange(u16, 1, 42);
        const casFail = Atomics.compareExchange(u16, 1, 99, 100);
        const casOk = Atomics.compareExchange(u16, 1, 42, 100);

        const s64 = Atomics.store(bi64, 0, 1000n);
        const a64 = Atomics.add(bi64, 0, 234n);
        const cas64 = Atomics.compareExchange(bi64, 0, 1234n, -5n);
        const l64 = Atomics.load(bi64, 0);

        // Non-shared ArrayBuffer works for load/store/add/notify (returns 0), throws on wait/waitAsync
        const plain = new Int32Array(new ArrayBuffer(16));
        Atomics.store(plain, 0, 77);
        const pOld = Atomics.add(plain, 0, 3);
        const pNotify = Atomics.notify(plain, 0, 1);
        let waitPlainThrew = false;
        try { Atomics.wait(plain, 0, 80, 0); } catch (e) { waitPlainThrew = e instanceof TypeError; }
        let waitAsyncPlainThrew = false;
        try { Atomics.waitAsync(plain, 0, 80, 0); } catch (e) { waitAsyncPlainThrew = e instanceof TypeError; }

        // Float32Array and Uint8ClampedArray rejected
        let f32Threw = false;
        try { Atomics.load(new Float32Array(sab), 0); } catch (e) { f32Threw = e instanceof TypeError; }
        let clampedThrew = false;
        try { Atomics.load(new Uint8ClampedArray(sab), 0); } catch (e) { clampedThrew = e instanceof TypeError; }

        // Default policy has can_block = false => Atomics.wait throws TypeError
        let nonBlockThrew = false;
        try { Atomics.wait(i32, 0, 0, 1); } catch (e) { nonBlockThrew = e instanceof TypeError; }

        // TypedArray bulk ops on SAB (copyWithin, fill, set, sort, reverse, subarray)
        const u8a = new Uint8Array(sab, 0, 8);
        u8a.fill(9);
        u8a.set([5, 3, 1, 4, 2], 0);
        u8a.copyWithin(3, 0, 3); // [5, 3, 1, 5, 3, 1, 9, 9]
        const cwOk = u8a[3] === 5 && u8a[4] === 3 && u8a[5] === 1;
        u8a.sort();
        const sortOk = u8a[0] === 1 && u8a[1] === 1 && u8a[7] === 9;

        // structuredClone shares underlying SAB bytes
        const cloned = structuredClone(sab);
        Atomics.store(new Int32Array(cloned, 16, 4), 2, 98765);
        const cloneShared = Atomics.load(i32, 2) === 98765;

        const checks = {
            s1: s1 === 260, l1: l1 === 4, a1: a1 === 4, sub1: sub1 === 14, i8end: i8after === -6,
            or1: or1 === 0x0f0f, and1: and1 === 0x0fff, xor1: xor1 === 0x0fff, ex1: ex1 === 0x0f00,
            casFail: casFail === 42, casOk: casOk === 42, u16end: Atomics.load(u16, 1) === 100,
            s64: s64 === 1000n, a64: a64 === 1000n, cas64: cas64 === 1234n, l64: l64 === -5n,
            pOld: pOld === 77, pEnd: Atomics.load(plain, 0) === 80, pNotify: pNotify === 0,
            waitPlainThrew, waitAsyncPlainThrew, f32Threw, clampedThrew, nonBlockThrew,
            lf1: Atomics.isLockFree(1), lf2: Atomics.isLockFree(2), lf4: Atomics.isLockFree(4),
            lf3: !Atomics.isLockFree(3), cwOk, sortOk, cloneShared,
        };
        const failed = Object.keys(checks).filter(k => !checks[k]);
        if (failed.length) throw new Error("failed: " + failed.join(","));
        return true;
        "#,
    )
    .unwrap();
    assert_eq!(v.as_bool(), Some(true));
}

#[test]
fn multithread_four_vms_atomics_and_wait_notify_stress() {
    let backing = alloc_shared_backing(64).unwrap();
    let threads = 4usize;
    let iters = 5_000usize;
    let mut handles = Vec::new();

    for tid in 0..threads {
        let b = Arc::clone(&backing);
        handles.push(thread::spawn(move || {
            let policy = SharedMemPolicy {
                can_block: true,
                ..Default::default()
            };
            let mut vm = new_opt_in_vm(policy);
            let sab = import_shared_buffer(&mut vm, b).unwrap();
            let g = vm.roots.intrinsics.global_obj;
            let a_sab = vm.roots.atoms.intern("SHARED");
            ibex_vm::object::put_own_prop_unchecked(&mut vm, g, a_sab, sab).unwrap();

            let script = format!(
                r#"
                const i32 = new Int32Array(SHARED);
                const u8 = new Uint8Array(SHARED);
                const dv = new DataView(SHARED);
                // Hammer atomic counter + concurrent mixed-width non-atomic accesses!
                for (let i = 0; i < {iters}; i++) {{
                    Atomics.add(i32, 0, 1);
                    // Mixed-width concurrent writes on bytes [16..24]
                    if ({tid} % 2 === 0) {{
                        i32[4] = i;
                    }} else {{
                        u8[16 + (i & 3)] = i & 0xff;
                        dv.getUint32(16, true);
                    }}
                }}
                // Signal completion barrier on slot 1
                const done = Atomics.add(i32, 1, 1) + 1;
                if (done === {threads}) {{
                    Atomics.notify(i32, 1, {threads});
                }} else {{
                    while (Atomics.load(i32, 1) < {threads}) {{
                        Atomics.wait(i32, 1, done, 50);
                    }}
                }}
                return Atomics.load(i32, 0);
                "#
            );
            run_js(&mut vm, &script).unwrap()
        }));
    }

    for h in handles {
        let _ = h.join().unwrap();
    }
    assert_eq!(
        backing.load_seqcst_u32(0),
        Some((threads * iters) as u32)
    );
    assert_eq!(backing.load_seqcst_u32(4), Some(threads as u32));
}

#[test]
fn wait_async_timeout_does_not_steal_subsequent_notify_astra_fix() {
    struct TestWakeup {
        ready_calls: AtomicUsize,
        regs: Mutex<Vec<WaiterRegistration>>,
    }
    impl SharedMemWakeup for TestWakeup {
        fn on_ready(&self) {
            self.ready_calls.fetch_add(1, Ordering::SeqCst);
        }
        fn schedule_timeout(&self, reg: WaiterRegistration, _deadline: Instant) {
            self.regs.lock().unwrap().push(reg);
        }
    }

    let wakeup = Arc::new(TestWakeup {
        ready_calls: AtomicUsize::new(0),
        regs: Mutex::new(Vec::new()),
    });
    let policy = SharedMemPolicy {
        wakeup: Some(wakeup.clone()),
        ..Default::default()
    };
    let mut vm = new_opt_in_vm(policy);

    let sab_val = run_js(
        &mut vm,
        r#"
        globalThis.results = [];
        globalThis.sab = new SharedArrayBuffer(16);
        globalThis.i32 = new Int32Array(sab);
        const r1 = Atomics.waitAsync(i32, 0, 0, 5000);
        const r2 = Atomics.waitAsync(i32, 0, 0, 5000);
        r1.value.then(v => results.push("r1:" + v));
        r2.value.then(v => results.push("r2:" + v));
        return sab;
        "#,
    )
    .unwrap();
    let _backing = export_shared_buffer(&vm, sab_val).unwrap();
    assert_eq!(pending_wait_async_count(&vm), 2);

    // Host timer fires r1's timeout atomically BEFORE notify(..., 1).
    let regs: Vec<WaiterRegistration> = wakeup.regs.lock().unwrap().clone();
    assert_eq!(regs.len(), 2);
    assert!(regs[0].complete_timeout());
    // Duplicate timeout fire is a no-op!
    assert!(!regs[0].complete_timeout());

    // Now Atomics.notify(..., 1) MUST wake r2 (NOT steal a wakeup on timed-out r1)!
    let woken = run_js(&mut vm, "return Atomics.notify(i32, 0, 1);").unwrap();
    assert_eq!(woken.as_f64(), Some(1.0));
    // r2 was already woken by notify, so firing r2's timeout now MUST fail!
    assert!(!regs[1].complete_timeout());

    let _ = drain_wait_async(&mut vm).unwrap();
    assert_eq!(pending_wait_async_count(&vm), 0);

    let joined = run_js(&mut vm, "return results.join(',');").unwrap();
    let s = unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, joined.as_ptr().unwrap()) };
    assert_eq!(s, "r1:timed-out,r2:ok");
}

#[test]
fn wait_async_realm_drop_cancels_waiters_cleanly() {
    let backing = alloc_shared_backing(16).unwrap();
    {
        let mut vm = new_opt_in_vm(SharedMemPolicy::default());
        let sab = import_shared_buffer(&mut vm, Arc::clone(&backing)).unwrap();
        let g = vm.roots.intrinsics.global_obj;
        let a_sab = vm.roots.atoms.intern("SHARED");
        ibex_vm::object::put_own_prop_unchecked(&mut vm, g, a_sab, sab).unwrap();
        let _ = run_js(
            &mut vm,
            "const i32 = new Int32Array(SHARED); Atomics.waitAsync(i32, 0, 0);",
        )
        .unwrap();
        assert_eq!(pending_wait_async_count(&vm), 1);
        // Drop `vm` without notifying!
    }
    // Second VM notifying on the same backing must observe 0 woken waiters (dropped realm cleaned up!).
    let mut vm2 = new_opt_in_vm(SharedMemPolicy::default());
    let sab2 = import_shared_buffer(&mut vm2, Arc::clone(&backing)).unwrap();
    let g = vm2.roots.intrinsics.global_obj;
    let a_sab = vm2.roots.atoms.intern("SHARED");
    ibex_vm::object::put_own_prop_unchecked(&mut vm2, g, a_sab, sab2).unwrap();
    let woken = run_js(
        &mut vm2,
        "return Atomics.notify(new Int32Array(SHARED), 0, 10);",
    )
    .unwrap();
    assert_eq!(woken.as_f64(), Some(0.0));
}

#[test]
fn major_gc_preserves_sab_cap_accounting_and_sweeps_dead_sabs() {
    let policy = SharedMemPolicy {
        max_shared_bytes: 64 * 1024,
        ..Default::default()
    };
    let mut vm = new_opt_in_vm(policy);

    let ok = run_js(
        &mut vm,
        r#"
        globalThis.live = new SharedArrayBuffer(40 * 1024);
        // Exceeding 64 KiB while `live` (40 KiB) is alive MUST throw RangeError even after GC!
        let threw = false;
        try { new SharedArrayBuffer(40 * 1024); }
        catch (e) { threw = e instanceof RangeError; }
        return threw;
        "#,
    )
    .unwrap();
    assert_eq!(ok.as_bool(), Some(true));
    assert_eq!(vm.heap.shared_atomic_bytes(), 40 * 1024);

    // Explicit major GC must keep `shared_atomic_bytes == 40 KiB` (never collapse to 0!).
    vm.sync_heap_from_state();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();
    assert_eq!(vm.heap.shared_atomic_bytes(), 40 * 1024);

    // Drop JS reference -> next allocation triggers major GC sweep and succeeds!
    let ok2 = run_js(
        &mut vm,
        r#"
        globalThis.live = null;
        const fresh = new SharedArrayBuffer(48 * 1024);
        return fresh.byteLength === 48 * 1024;
        "#,
    )
    .unwrap();
    assert_eq!(ok2.as_bool(), Some(true));
    assert_eq!(vm.heap.shared_atomic_bytes(), 48 * 1024);
}

#[test]
fn snapshot_and_realm_template_reject_live_sab() {
    let mut vm = new_opt_in_vm(SharedMemPolicy::default());
    let _ = run_js(&mut vm, "globalThis.s = new SharedArrayBuffer(32);").unwrap();
    assert!(matches!(save_snapshot(&mut vm), Err(VmError::Verify(_))));
    assert!(matches!(
        vm.capture_realm_template(),
        Err(VmError::Verify(_))
    ));
}

#[test]
fn blocking_wait_respects_interrupt_flag() {
    let interrupt = Arc::new(AtomicBool::new(false));
    let policy = SharedMemPolicy {
        can_block: true,
        interrupt: Some(Arc::clone(&interrupt)),
        ..Default::default()
    };
    let backing = alloc_shared_backing(16).unwrap();

    let int_clone = Arc::clone(&interrupt);
    let stopper = thread::spawn(move || {
        thread::sleep(Duration::from_millis(25));
        int_clone.store(true, Ordering::Relaxed);
    });

    let mut vm = new_opt_in_vm(policy);
    let sab = import_shared_buffer(&mut vm, backing).unwrap();
    let g = vm.roots.intrinsics.global_obj;
    let a_sab = vm.roots.atoms.intern("SHARED");
    ibex_vm::object::put_own_prop_unchecked(&mut vm, g, a_sab, sab).unwrap();

    let t0 = Instant::now();
    let res = run_js(&mut vm, "return Atomics.wait(new Int32Array(SHARED), 0, 0);").unwrap();
    stopper.join().unwrap();
    assert!(t0.elapsed() < Duration::from_secs(2));
    let s = unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, res.as_ptr().unwrap()) };
    assert_eq!(s, "timed-out");
}

#[test]
fn pic_ab_byte_len_does_not_hijack_shared_array_buffer() {
    let mut vm = new_opt_in_vm(SharedMemPolicy::default());
    let res = run_js(
        &mut vm,
        r#"
        function getBL(b) { return b.byteLength; }
        const ab = new ArrayBuffer(8);
        for (let i = 0; i < 6; i++) getBL(ab);
        const sab = new SharedArrayBuffer(16);
        const normal = getBL(sab);
        Object.setPrototypeOf(sab, { get byteLength() { return 777; } });
        const custom = getBL(sab);
        return normal === 16 && custom === 777;
        "#,
    )
    .unwrap();
    assert_eq!(res.as_bool(), Some(true));
}

#[test]
fn shared_float32_overflow_matches_ieee754_without_ub() {
    let mut vm = new_opt_in_vm(SharedMemPolicy::default());
    let res = run_js(
        &mut vm,
        r#"
        const sab = new SharedArrayBuffer(32);
        const f32 = new Float32Array(sab);
        const u32 = new Uint32Array(sab);
        f32[0] = 1e308;
        f32[1] = -1e308;
        f32[2] = 3.4028235677973366e38; // exact halfway -> +Infinity
        f32[3] = 3.4028235677973362e38; // just below halfway -> +FLT_MAX
        f32[4] = -3.4028235677973362e38; // just above -halfway -> -FLT_MAX
        f32[5] = -0;
        f32[6] = NaN;
        const copy = new Float32Array(f32);
        const cu32 = new Uint32Array(copy.buffer);
        return u32[0] === 0x7f800000
            && u32[1] === 0xff800000
            && u32[2] === 0x7f800000
            && u32[3] === 0x7f7fffff
            && u32[4] === 0xff7fffff
            && u32[5] === 0x80000000
            && ((u32[6] & 0x7f800000) === 0x7f800000 && (u32[6] & 0x007fffff) !== 0)
            && cu32[0] === 0x7f800000
            && cu32[3] === 0x7f7fffff;
        "#,
    )
    .unwrap();
    assert_eq!(res.as_bool(), Some(true));
}

#[test]
fn atomics_bigint_store_rejects_non_js_bigint_strings() {
    let mut vm = new_opt_in_vm(SharedMemPolicy::default());
    let res = run_js(
        &mut vm,
        r#"
        function throwsSyntax(fn) {
            try { fn(); return false; } catch (e) { return e instanceof SyntaxError; }
        }
        const sab = new SharedArrayBuffer(16);
        const i64 = new BigInt64Array(sab);
        const u64 = new BigUint64Array(sab);
        Atomics.store(i64, 0, 123n);
        Atomics.store(u64, 1, 456n);
        const ok = [
            throwsSyntax(() => Atomics.store(i64, 0, "1_0")),
            throwsSyntax(() => Atomics.store(i64, 0, "-0x1")),
            throwsSyntax(() => Atomics.store(u64, 1, "1_0")),
            throwsSyntax(() => Atomics.store(u64, 1, "+0b1")),
            Atomics.load(i64, 0) === 123n,
            Atomics.load(u64, 1) === 456n,
        ];
        Atomics.store(i64, 0, "  -77 ");
        return ok.every(Boolean) && Atomics.load(i64, 0) === -77n;
        "#,
    )
    .unwrap();
    assert_eq!(res.as_bool(), Some(true));
}
