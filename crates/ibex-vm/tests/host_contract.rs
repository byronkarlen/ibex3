//! Integration tests for LLP 0005.001:
//! - Tier 1: Debug/stress from-space poisoning (`0xDE`) & `ptr_to_raw` assertions + RAII `RootScope`
//! - Tier 2: Major-GC reclamation of discarded native callbacks under GC stress
//! - Tier 3: Bounded nested-frame fuel overdraw, `HostRoot`, `HostPromise`, idle microtask drain,
//!   `cancel_turn`, `detach_array_buffer`, and `save_snapshot` refusal.

use ibex_compile::{CompileOptions, compile_source};
use ibex_heap::{CellHeader, CellKind, TypedArrayKind};
use ibex_value::{HostCap, Value};
use ibex_vm::{RunOutcome, Vm, VmConfig, VmError, make_host_cap_fn, object, promise};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

fn compile_js(src: &str) -> Vec<u8> {
    compile_source(src, &CompileOptions::default()).expect("compile JS")
}

#[test]
fn from_space_poisoning_catches_stale_nursery_and_old_space_reads() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.heap.gc_stress = false;

    // 1. Allocate in nursery, evacuate via minor GC -> stale nursery pointer must be poisoned (`0xDE`) and panic!
    let proto = vm.roots.intrinsics.object_proto;
    let nursery_obj = object::alloc_object_with_proto(&mut vm, proto, 4).unwrap();
    assert!(vm.heap.is_nursery(nursery_obj));
    let pinned = vm.pin_host_root(Value::from_object(nursery_obj), 1);

    vm.sync_heap_from_state();
    vm.heap.collect_minor(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();

    // Verify evacuated nursery slot contains 0xDE poison bytes (active in debug or gc_stress builds).
    if cfg!(debug_assertions) || vm.heap.gc_stress {
        let poison_byte = unsafe { *vm.heap.cage_base().add(nursery_obj.raw() as usize) };
        assert_eq!(poison_byte, 0xDE, "evacuated nursery must be poisoned with 0xDE");

        let stale_catch = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = vm.heap.ptr_to_raw(nursery_obj);
        }));
        assert!(
            stale_catch.is_err(),
            "ptr_to_raw must abort on stale evacuated nursery pointer"
        );
    }

    // 2. Evacuate old-gen object via major GC -> retired semi-space pointer must be poisoned (`0xDE`) and panic!
    let old_obj = vm.read_host_root(&pinned).unwrap().as_ptr().unwrap();
    assert!(!vm.heap.is_nursery(old_obj));

    vm.sync_heap_from_state();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();

    if cfg!(debug_assertions) || vm.heap.gc_stress {
        let poison_byte = unsafe { *vm.heap.cage_base().add(old_obj.raw() as usize) };
        assert_eq!(
            poison_byte, 0xDE,
            "retired old-gen semi-space must be poisoned with 0xDE"
        );

        let stale_old_catch = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = vm.heap.ptr_to_raw(old_obj);
        }));
        assert!(
            stale_old_catch.is_err(),
            "ptr_to_raw must abort on stale retired old-gen pointer"
        );
    }

    // Live HostRoot was updated by both GCs and remains valid!
    let live = vm.read_host_root(&pinned).unwrap().as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(live) as *const CellHeader) };
    assert_eq!(hdr.kind(), Some(CellKind::Object));
    assert!(vm.unpin_host_root(pinned));
}

#[test]
fn root_scope_cleans_up_on_error_and_relocates_across_gc() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let mark0 = vm.roots.handles.len();

    // Early `?` error return must truncate handles unconditionally via Drop!
    let err_res: Result<(), &'static str> = (|| {
        let mut scope = vm.root_scope();
        let s1 = scope.vm().alloc_str("alpha").unwrap();
        let h1 = scope.root(Value::from_string(s1));
        let s2 = scope.vm().alloc_str("beta").unwrap();
        let h_slice = scope.root_slice(&[scope.get(h1), Value::from_string(s2)]);
        assert_eq!(scope.slice_len(h_slice), 2);
        assert!(scope.vm_ref().roots.handles.len() >= mark0 + 3);
        Err("simulated failure")?;
        Ok(())
    })();
    assert!(err_res.is_err());
    assert_eq!(
        vm.roots.handles.len(),
        mark0,
        "RootScope Drop must clean up handles on early ? return"
    );

    // Nested sub_scope + relocation across minor & major GC!
    {
        let mut scope = vm.root_scope();
        let s = scope.vm().alloc_str("survivor").unwrap();
        let h_str = scope.root(Value::from_string(s));
        for i in 0..8 {
            let mut inner = scope.sub_scope();
            let tmp = inner.vm().alloc_str(&format!("temp-{i}")).unwrap();
            let _h_tmp = inner.root(Value::from_string(tmp));
            let vm = inner.vm();
            vm.sync_heap_from_state();
            vm.heap.collect_minor(&mut vm.roots).unwrap();
            vm.sync_state_from_heap();
        }
        // Only h_str should remain on the handle stack (all 8 inner scopes dropped).
        assert_eq!(scope.vm_ref().roots.handles.len(), mark0 + 1);
        {
            let vm = scope.vm();
            vm.sync_heap_from_state();
            vm.heap.collect_major(&mut vm.roots).unwrap();
            vm.sync_state_from_heap();
        }
        let live_v = scope.get(h_str);
        assert_eq!(scope.vm().format_value(live_v), "survivor");
    }
    assert_eq!(vm.roots.handles.len(), mark0);
}

#[test]
fn nested_fuel_overdraw_array_map_pauses_cleanly_without_repeating_side_effects() {
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 12,
        nested_overdraw_cap: 4_096,
        ..VmConfig::default()
    })
    .unwrap();

    let calls = Arc::new(AtomicUsize::new(0));
    let calls_c = calls.clone();
    vm.host_cap_handler = Some(Box::new(move |_vm, _cap, args| {
        calls_c.fetch_add(1, Ordering::SeqCst);
        let n = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
        Ok(Value::from_f64(n))
    }));
    let bump = make_host_cap_fn(&mut vm, "bump", HostCap(1)).unwrap();
    vm.set_global("bump", bump).unwrap();

    // Array.prototype.map runs a loop per element (exceeding the initial 12 fuel mid-map!),
    // records a Rust side effect once per element, queues a microtask, and then runs another loop.
    let ibc = compile_js(
        r#"
        globalThis.microRan = 0;
        queueMicrotask(() => { globalThis.microRan += 1; });
        const mapped = [1, 2, 3, 4].map((x) => {
            bump(x);
            let acc = 0;
            for (let i = 0; i < 8; i++) acc += x;
            return acc;
        });
        let tail = 0;
        for (let j = 0; j < 20; j++) tail += j;
        globalThis.out = mapped[0] + mapped[1] + mapped[2] + mapped[3] + tail;
        "#,
    );

    let mut out = vm.run_module_stepped(ibc).unwrap();
    assert!(
        matches!(out, RunOutcome::OutOfFuel),
        "must pause cleanly at outer VM boundary after bounded nested overdraw"
    );
    let mut resumes = 0u32;
    while matches!(out, RunOutcome::OutOfFuel) {
        resumes += 1;
        assert!(resumes < 32, "must converge cleanly");
        out = vm.resume_with_fuel(12).unwrap();
    }
    assert!(matches!(out, RunOutcome::Completed(_)));
    // mapped = [8, 16, 24, 32] (sum = 80); tail = sum_{0..20} = 190 -> 270
    assert_eq!(vm.get_global("out").as_f64(), Some(270.0));
    assert_eq!(
        calls.load(Ordering::SeqCst),
        4,
        "Rust side effect inside Array.map must execute exactly once per element"
    );
    assert_eq!(
        vm.get_global("microRan").as_f64(),
        Some(1.0),
        "queued microtask must never be dropped across overdraw pause"
    );
}

#[test]
fn nested_fuel_overdraw_host_cap_reentrant_callback_and_microtask_pause() {
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 6,
        nested_overdraw_cap: 4_096,
        ..VmConfig::default()
    })
    .unwrap();

    let host_invocations = Arc::new(AtomicUsize::new(0));
    let host_inv_c = host_invocations.clone();
    vm.host_cap_handler = Some(Box::new(move |vm, _cap, args| {
        host_inv_c.fetch_add(1, Ordering::SeqCst);
        let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
        vm.call_value(cb, Value::UNDEFINED, &[Value::from_f64(7.0)])
    }));
    let invoke = make_host_cap_fn(&mut vm, "invokeHost", HostCap(9)).unwrap();
    vm.set_global("invokeHost", invoke).unwrap();

    // HostCap synchronously re-enters JS which exhausts the 6-unit fuel slice;
    // there are no loops after `invokeHost`, only queued microtasks!
    let ibc = compile_js(
        r#"
        globalThis.m1 = 0;
        globalThis.m2 = 0;
        queueMicrotask(() => { globalThis.m1 = 10; });
        queueMicrotask(() => { globalThis.m2 = 20; });
        globalThis.out = invokeHost((n) => {
            let s = 0;
            for (let i = 0; i < 15; i++) s += n;
            return s;
        });
        "#,
    );

    let mut out = vm.run_module_stepped(ibc).unwrap();
    assert!(
        matches!(out, RunOutcome::OutOfFuel),
        "must yield OutOfFuel after HostCap overdraw instead of aborting"
    );
    // Neither microtask should have been lost, and invokeHost ran exactly once.
    assert_eq!(host_invocations.load(Ordering::SeqCst), 1);

    let mut steps = 0;
    while matches!(out, RunOutcome::OutOfFuel) {
        steps += 1;
        assert!(steps < 16);
        out = vm.resume_with_fuel(2).unwrap();
    }
    assert!(matches!(out, RunOutcome::Completed(_)));
    assert_eq!(vm.get_global("out").as_f64(), Some(105.0));
    assert_eq!(host_invocations.load(Ordering::SeqCst), 1);
    assert_eq!(vm.get_global("m1").as_f64(), Some(10.0));
    assert_eq!(vm.get_global("m2").as_f64(), Some(20.0));
}

#[test]
fn nested_fuel_overdraw_infinite_loop_breaches_cap_deterministically() {
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 20,
        nested_overdraw_cap: 256,
        ..VmConfig::default()
    })
    .unwrap();

    // Even wrapped in JS `try { ... } catch (e) {}`, breaching nested_overdraw_cap must abort
    // deterministically with `Err(VmError::BudgetExceeded)`!
    let ibc = compile_js(
        r#"
        try {
            [1].map(() => { while (true) {} });
            999;
        } catch (e) {
            -1;
        }
        "#,
    );
    let err = vm.run_module_stepped(ibc).unwrap_err();
    assert!(
        matches!(err, VmError::BudgetExceeded),
        "expected BudgetExceeded on infinite loop inside Array.map, got {err:?}"
    );
}

#[test]
fn host_root_generation_checks_and_host_promise_lifecycle_with_gc_and_idle_drain() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // 1. HostRoot survives minor & major GC and invalidates stale generation on reuse.
    let s = Value::from_string(vm.alloc_str("pinned-payload").unwrap());
    let r1 = vm.pin_host_root(s, 10);
    vm.sync_heap_from_state();
    vm.heap.collect_minor(&mut vm.roots).unwrap();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();
    let v1 = vm.read_host_root(&r1).unwrap();
    assert_eq!(vm.format_value(v1), "pinned-payload");
    assert_eq!(vm.live_host_root_count(), 1);

    // Bulk-unpin turn 10, then allocate a new root (reusing slot 0 with bumped generation!).
    assert_eq!(vm.unpin_turn_roots(10), 1);
    assert_eq!(vm.live_host_root_count(), 0);
    assert!(vm.read_host_root(&r1).is_none());
    let r2 = vm.pin_host_root(Value::from_f64(99.0), 20);
    assert_eq!(r2.index, r1.index, "free list should reuse slot index");
    assert_ne!(r2.generation, r1.generation, "generation must advance");
    assert!(vm.read_host_root(&r1).is_none(), "stale HostRoot must not read reused slot");
    assert!(!vm.unpin_host_root(r1), "unpinning stale HostRoot returns false");
    assert_eq!(vm.read_host_root(&r2).and_then(|v| v.as_f64()), Some(99.0));
    assert!(vm.unpin_host_root(r2));

    // 2. HostPromise: create, attach JS `.then` chain with loops, GC while pending, resolve,
    //    then drain with small resumable fuel slices via `drain_microtasks_stepped_with_fuel`!
    let (p_val, hp) = vm.create_host_promise(42).unwrap();
    vm.set_global("hostP", p_val).unwrap();
    let setup = compile_js(
        r#"
        globalThis.chainResult = 0;
        hostP
            .then((v) => {
                let acc = v;
                for (let i = 0; i < 10; i++) acc += 1;
                return acc;
            })
            .then((v2) => {
                let acc = v2;
                for (let i = 0; i < 10; i++) acc += 2;
                globalThis.chainResult = acc;
            });
        "#,
    );
    vm.run_module(setup).unwrap();

    // Force minor + major GC while HostPromise is still pending!
    vm.sync_heap_from_state();
    vm.heap.collect_minor(&mut vm.roots).unwrap();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();
    assert_eq!(vm.live_host_root_count(), 1);

    // Resolve HostPromise -> automatically unpins HostRoot and enqueues microtasks!
    vm.resolve_host_promise(&hp, Value::from_f64(100.0)).unwrap();
    assert_eq!(vm.live_host_root_count(), 0);
    // Second settlement on the same token MUST return Err (already settled)!
    assert!(vm.resolve_host_promise(&hp, Value::from_f64(200.0)).is_err());

    // Drain microtasks with tiny fuel slices (5 units per step) -> pauses and resumes cleanly!
    let mut out = vm.drain_microtasks_stepped_with_fuel(5).unwrap();
    assert!(matches!(out, RunOutcome::OutOfFuel));
    let mut pauses = 0u32;
    while matches!(out, RunOutcome::OutOfFuel) {
        pauses += 1;
        assert!(pauses < 32);
        out = vm.drain_microtasks_stepped_with_fuel(5).unwrap();
    }
    assert!(matches!(out, RunOutcome::Completed(_)));
    assert!(pauses >= 2);
    // VM started with unlimited fuel (u64::MAX) -> restored after stepped drain completes!
    assert_eq!(vm.fuel_remaining(), u64::MAX);
    assert_eq!(vm.get_global("chainResult").as_f64(), Some(130.0));
}

#[test]
fn host_promise_refuses_settlement_while_paused_and_preserves_thenable_and_cycle_checks() {
    // 1. Refuse settlement while TURN_PAUSED_MODULE without unpinning, so retry after resume succeeds!
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 2,
        ..VmConfig::default()
    })
    .unwrap();
    let (p_val, hp) = vm.create_host_promise(1).unwrap();
    vm.set_global("deferred", p_val).unwrap();
    let ibc = compile_js(
        r#"
        globalThis.deferredVal = 0;
        deferred.then((v) => { globalThis.deferredVal = v; });
        let s = 0;
        for (let i = 0; i < 50; i++) s += i;
        globalThis.sum = s;
        "#,
    );
    assert!(matches!(vm.run_module_stepped(ibc).unwrap(), RunOutcome::OutOfFuel));
    assert!(
        vm.resolve_host_promise(&hp, Value::from_f64(77.0)).is_err(),
        "must refuse HostPromise settlement while JS module is fuel-paused"
    );
    assert!(
        vm.reject_host_promise(&hp, Value::from_f64(77.0)).is_err(),
        "must refuse HostPromise rejection while JS module is fuel-paused"
    );
    assert!(
        vm.drain_microtasks_stepped_with_fuel(10).is_err(),
        "must refuse idle microtask drain while JS module is fuel-paused"
    );
    // Token MUST remain pinned after refusal!
    assert_eq!(vm.live_host_root_count(), 1);

    // Resume module to completion cleanly.
    let mut out = vm.resume_with_fuel(100).unwrap();
    while matches!(out, RunOutcome::OutOfFuel) {
        out = vm.resume_with_fuel(100).unwrap();
    }
    assert!(matches!(out, RunOutcome::Completed(_)));
    assert_eq!(vm.get_global("sum").as_f64(), Some(1225.0));

    // Retry settlement now that the VM is idle -> MUST SUCCEED and unpin!
    vm.resolve_host_promise(&hp, Value::from_f64(77.0)).unwrap();
    assert_eq!(vm.live_host_root_count(), 0);
    vm.set_fuel_budget(u64::MAX);
    vm.drain_microtasks().unwrap();
    assert_eq!(vm.get_global("deferredVal").as_f64(), Some(77.0));

    // 2. Refuse settlement while active_frames > 0 (inside synchronous HostCap callback)!
    let (_p_active, hp_active) = vm.create_host_promise(11).unwrap();
    let hp_holder = std::sync::Arc::new(std::sync::Mutex::new(Some(hp_active)));
    let hp_holder_c = hp_holder.clone();
    vm.host_cap_handler = Some(Box::new(move |vm, _cap, _args| {
        let guard = hp_holder_c.lock().unwrap();
        let hp_ref = guard.as_ref().unwrap();
        let res = vm.resolve_host_promise(hp_ref, Value::from_f64(1.0));
        Ok(Value::from_bool(res.is_err()))
    }));
    let try_settle = make_host_cap_fn(&mut vm, "trySettle", HostCap(5)).unwrap();
    vm.set_global("trySettle", try_settle).unwrap();
    let ibc_active = compile_js("globalThis.refusedInCap = trySettle();");
    vm.run_module(ibc_active).unwrap();
    assert_eq!(vm.get_global("refusedInCap"), Value::TRUE);
    assert_eq!(vm.live_host_root_count(), 1, "refused settlement inside active frame must preserve pin");
    let hp_active = hp_holder.lock().unwrap().take().unwrap();
    vm.resolve_host_promise(&hp_active, Value::from_f64(1.0)).unwrap();
    assert_eq!(vm.live_host_root_count(), 0);

    // 3. Self-resolution cycle detection & thenable adoption via resolve_host_promise!
    let (p_self, hp_self) = vm.create_host_promise(2).unwrap();
    vm.set_global("pSelf", p_self).unwrap();
    let ibc_watch = compile_js(
        r#"
        globalThis.selfErr = "";
        pSelf.catch((e) => { globalThis.selfErr = e.name; });
        "#,
    );
    vm.run_module(ibc_watch).unwrap();
    let p_self_live = vm.get_global("pSelf");
    vm.resolve_host_promise(&hp_self, p_self_live).unwrap();
    vm.drain_microtasks().unwrap();
    let err_name = vm.get_global("selfErr");
    assert_eq!(vm.format_value(err_name), "TypeError");

    // 4. Thenable adoption via resolve_host_promise!
    let (p_then, hp_then) = vm.create_host_promise(3).unwrap();
    vm.set_global("pThen", p_then).unwrap();
    let ibc_then = compile_js(
        r#"
        globalThis.adopted = 0;
        pThen.then((v) => { globalThis.adopted = v; });
        globalThis.myThenable = { then(res) { res(777); } };
        "#,
    );
    vm.run_module(ibc_then).unwrap();
    let thenable = vm.get_global("myThenable");
    vm.resolve_host_promise(&hp_then, thenable).unwrap();
    vm.drain_microtasks().unwrap();
    assert_eq!(vm.get_global("adopted").as_f64(), Some(777.0));
}

#[test]
fn cancel_turn_rejects_pending_promises_and_unpins_roots_without_affecting_other_turns() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let (_p1, hp1) = vm.create_host_promise(100).unwrap();
    let (_p2, hp2) = vm.create_host_promise(200).unwrap();
    let extra_str = Value::from_string(vm.alloc_str("turn100-data").unwrap());
    let extra_root = vm.pin_host_root(extra_str, 100);
    let p1_live = vm.read_host_root(hp1.host_root()).unwrap();
    vm.set_global("p1", p1_live).unwrap();
    let p2_live = vm.read_host_root(hp2.host_root()).unwrap();
    vm.set_global("p2", p2_live).unwrap();

    let ibc = compile_js(
        r#"
        globalThis.p1Err = "";
        globalThis.p2Val = 0;
        p1.catch((e) => { globalThis.p1Err = String(e); });
        p2.then((v) => { globalThis.p2Val = v; });
        "#,
    );
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.live_host_root_count(), 3);

    // Cancel turn 100: rejects p1 and unpins extra_root, leaves turn 200 untouched!
    let reason = Value::from_string(vm.alloc_str("turn-cancelled").unwrap());
    let cleaned = vm.cancel_turn(100, reason).unwrap();
    assert_eq!(cleaned, 2);
    assert_eq!(vm.live_host_root_count(), 1);
    assert!(vm.read_host_root(&extra_root).is_none());

    // Drain microtasks -> p1's catch handler runs!
    vm.drain_microtasks().unwrap();
    let p1_err = vm.get_global("p1Err");
    assert_eq!(vm.format_value(p1_err), "turn-cancelled");
    assert_eq!(vm.get_global("p2Val").as_f64(), Some(0.0));

    // Turn 100's cancelled HostPromise must reject late settlement with Err!
    assert!(
        vm.resolve_host_promise(&hp1, Value::from_f64(999.0)).is_err(),
        "resolving a cancelled HostPromise must return Err"
    );

    // Turn 200's HostPromise still resolves cleanly!
    vm.resolve_host_promise(&hp2, Value::from_f64(55.0)).unwrap();
    vm.drain_microtasks().unwrap();
    assert_eq!(vm.get_global("p2Val").as_f64(), Some(55.0));
    assert_eq!(vm.live_host_root_count(), 0);
}

#[test]
fn detach_array_buffer_safely_zeroes_buffer_and_typed_array_views() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ab = object::alloc_array_buffer(&mut vm, 16).unwrap();
    let ab_root = vm.pin_host_root(Value::from_object(ab), 1);
    let ta = object::alloc_typed_array(&mut vm, TypedArrayKind::Uint8, 8).unwrap();
    let ta_root = vm.pin_host_root(Value::from_object(ta), 1);

    let ab_v = vm.read_host_root(&ab_root).unwrap();
    vm.set_global("ab", ab_v).unwrap();
    let ta_v = vm.read_host_root(&ta_root).unwrap();
    vm.set_global("ta", ta_v).unwrap();

    let setup = compile_js(
        r#"
        globalThis.view = new Uint8Array(ab);
        view[0] = 42;
        view[15] = 99;
        globalThis.before = [ab.byteLength, view.length, view[0], view[15]].join(",");
        "#,
    );
    vm.run_module(setup).unwrap();
    let before = vm.get_global("before");
    assert_eq!(vm.format_value(before), "16,16,42,99");

    // Detach `ab`!
    let ab_live = vm.read_host_root(&ab_root).unwrap();
    vm.detach_array_buffer(ab_live).unwrap();

    let after = compile_js(
        r#"
        view[0] = 123;
        let fillThrew = false;
        try { view.fill(7); } catch (e) { fillThrew = e instanceof TypeError; }
        let subLen = 0;
        try { subLen = view.subarray(0, 4).length; } catch (e) { subLen = (e instanceof TypeError) ? -1 : -2; }
        globalThis.after = [ab.byteLength, view.length, view.byteLength, view[0], fillThrew, subLen].join(",");
        "#,
    );
    vm.run_module(after).unwrap();
    let res = vm.get_global("after");
    assert_eq!(vm.format_value(res), "0,0,0,,true,-1");

    assert!(vm.unpin_host_root(ab_root));
    assert!(vm.unpin_host_root(ta_root));
}

#[test]
fn tier2_major_gc_reclaims_discarded_callbacks_under_gc_stress() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.heap.gc_stress = true;

    for _ in 0..40 {
        let p = promise::alloc_promise(&mut vm).unwrap();
        let (res_fn, _rej_fn) = promise::make_resolver_pair(&mut vm, p).unwrap();
        let _ = vm.call_value(res_fn, Value::UNDEFINED, &[Value::from_f64(1.0)]);
        vm.drain_microtasks().unwrap();
    }
    assert!(vm.roots.bound_callbacks.len() >= 80);

    vm.sync_heap_from_state();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();

    assert_eq!(
        vm.roots.bound_callbacks.len(),
        0,
        "all discarded Promise resolver callbacks must be reclaimed on major GC"
    );
    assert_eq!(vm.roots.promise_settled.len(), 0);
    assert_eq!(vm.roots.combinator_remaining.len(), 0);
}

#[test]
fn nested_fuel_overdraw_debt_is_repaid_on_resume_with_fuel() {
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 5,
        nested_overdraw_cap: 1_024,
        ..VmConfig::default()
    })
    .unwrap();

    let ibc = compile_js(
        r#"
        globalThis.after = 0;
        const arr = [1, 2, 3].map((x) => {
            let s = 0;
            for (let i = 0; i < 15; i++) s += x;
            return s;
        });
        for (let j = 0; j < 5; j++) globalThis.after += 1;
        globalThis.sum = arr[0] + arr[1] + arr[2];
        "#,
    );

    let out = vm.run_module_stepped(ibc).unwrap();
    assert!(matches!(out, RunOutcome::OutOfFuel));
    let debt = vm.nested_overdraw_used;
    assert!(debt >= 30, "expected substantial overdraw debt, got {debt}");
    let after_at_pause = vm.get_global("after").as_f64().unwrap();
    let spent_at_pause = vm.fuel_spent();
    assert!(after_at_pause < 5.0);

    // Granting 1 fuel unit must repay 1 unit of debt without executing any JS!
    assert!(matches!(vm.resume_with_fuel(1).unwrap(), RunOutcome::OutOfFuel));
    assert_eq!(vm.nested_overdraw_used, debt - 1);
    assert_eq!(vm.get_global("after").as_f64(), Some(after_at_pause));
    assert_eq!(vm.fuel_spent(), spent_at_pause);

    // Paying off the exact remaining debt leaves debt == 0 and still executes zero JS!
    assert!(matches!(
        vm.resume_with_fuel(debt - 1).unwrap(),
        RunOutcome::OutOfFuel
    ));
    assert_eq!(vm.nested_overdraw_used, 0);
    assert_eq!(vm.get_global("after").as_f64(), Some(after_at_pause));
    assert_eq!(vm.fuel_spent(), spent_at_pause);

    // Now granting fresh fuel runs the remaining loop to completion!
    let done = vm.resume_with_fuel(20).unwrap();
    assert!(matches!(done, RunOutcome::Completed(_)));
    assert_eq!(vm.get_global("after").as_f64(), Some(5.0));
    assert_eq!(vm.get_global("sum").as_f64(), Some(90.0));
}

#[test]
fn regexp_inside_nested_overdraw_respects_overdraw_and_never_throws_catchable_range_error() {
    // 1. Small regex inside Array.map that exceeds regular fuel (2) but fits in overdraw cap (1000)
    //    must succeed cleanly via overdraw and pause at outer boundary (never spurious RangeError!).
    let mut vm1 = Vm::new(VmConfig {
        fuel_budget: 2,
        nested_overdraw_cap: 1_000,
        ..VmConfig::default()
    })
    .unwrap();
    let ibc_ok = compile_js(
        r#"
        const out = ["alpha", "beta"].map((s) => /[a-z]+/.exec(s)[0]);
        let tail = 0;
        for (let i = 0; i < 4; i++) tail += 1;
        globalThis.res = out.join(",") + ":" + tail;
        "#,
    );
    let mut out = vm1.run_module_stepped(ibc_ok).unwrap();
    assert!(matches!(out, RunOutcome::OutOfFuel));
    while matches!(out, RunOutcome::OutOfFuel) {
        out = vm1.resume_with_fuel(100).unwrap();
    }
    assert!(matches!(out, RunOutcome::Completed(_)));
    let res = vm1.get_global("res");
    assert_eq!(vm1.format_value(res), "alpha,beta:4");

    // 2. Backtracking regex inside Array.map exceeding nested_overdraw_cap must abort with
    //    uncatchable VmError::BudgetExceeded (NEVER caught by guest try/catch as RangeError!).
    let mut vm2 = Vm::new(VmConfig {
        fuel_budget: 10,
        nested_overdraw_cap: 50,
        ..VmConfig::default()
    })
    .unwrap();
    let ibc_fail = compile_js(
        r#"
        globalThis.caught = "none";
        [1].map(() => {
            try {
                /(a+)+b/.exec("aaaaaaaaaaaaaaaaaaaaaaaa!");
                return 1;
            } catch (e) {
                globalThis.caught = e.name;
                return 2;
            }
        });
        "#,
    );
    let err = vm2.run_module_stepped(ibc_fail).unwrap_err();
    assert!(
        matches!(err, VmError::BudgetExceeded),
        "expected uncatchable BudgetExceeded, got {err:?}"
    );
    let caught = vm2.get_global("caught");
    assert_eq!(vm2.format_value(caught), "none");
}

#[test]
fn first_pass_drain_error_frees_roots_and_terminal_budget_clears_microtasks() {
    // 1. First-pass uncaught microtask throw must NOT leak the 2 drain handle roots!
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let handles_before = vm.roots.handles.len();
    let ibc_throw = compile_js(r#"queueMicrotask(() => { throw new Error("boom"); });"#);
    let err = vm.run_module_stepped(ibc_throw).unwrap_err();
    assert!(matches!(err, VmError::Thrown(_)));
    assert_eq!(
        vm.roots.handles.len(),
        handles_before,
        "first-pass drain error must pop drain handle slots"
    );

    // 2. Terminal BudgetExceeded inside a microtask must clear remaining microtasks so script B
    //    does not execute stranded tail jobs from aborted script A!
    let mut vm2 = Vm::new(VmConfig {
        fuel_budget: 20,
        nested_overdraw_cap: 128,
        ..VmConfig::default()
    })
    .unwrap();
    let handles_before2 = vm2.roots.handles.len();
    let script_a = compile_js(
        r#"
        queueMicrotask(() => { [1].map(() => { while (true) {} }); });
        queueMicrotask(() => { globalThis.leakedFromA = 999; });
        "#,
    );
    let err2 = vm2.run_module_stepped(script_a).unwrap_err();
    assert!(matches!(err2, VmError::BudgetExceeded));
    assert!(
        vm2.roots.microtasks.is_empty(),
        "terminal BudgetExceeded must clear stranded microtasks"
    );
    assert_eq!(vm2.roots.handles.len(), handles_before2);

    // Unrelated script B runs cleanly without seeing script A's stranded microtask!
    vm2.set_fuel_budget(u64::MAX);
    let script_b = compile_js("globalThis.scriptB = 42;");
    vm2.run_module(script_b).unwrap();
    assert_eq!(vm2.get_global("scriptB").as_f64(), Some(42.0));
    assert_eq!(vm2.get_global("leakedFromA"), Value::UNDEFINED);
}

/// @ref LLP 0007.003#32-zero-gc-nursery-fast-allocation--single-invocation-stash-on-overflow — string-returning CapFast leaves
#[test]
fn fast_host_str_returns_and_single_invocation_overflow() {
    use std::collections::HashMap;

    struct StrHost {
        kv: HashMap<String, String>,
        calls: u64,
    }

    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // 1. Stateless string-returning leaves (&'static str, Option<&'static str>, String, Option<String>)
    let (s_stat, _) = vm
        .mint_fast_host_cap("staticStr", |k: &str| -> &'static str {
            if k == "a" { "alpha" } else { "other" }
        })
        .unwrap();
    vm.set_global("staticStr", s_stat).unwrap();
    let (s_owned, _) = vm
        .mint_fast_host_cap("fmtPair", |k: &str, n: f64| -> String {
            format!("{k}={}", n as i64)
        })
        .unwrap();
    vm.set_global("fmtPair", s_owned).unwrap();
    let (s_opt, _) = vm
        .mint_fast_host_cap("optStr", |n: f64| -> Option<&'static str> {
            if n > 0.0 { Some("Z") } else { None }
        })
        .unwrap();
    vm.set_global("optStr", s_opt).unwrap();

    let mut host = StrHost {
        kv: HashMap::from([
            ("empty".into(), "".into()),
            ("one".into(), "Q".into()),
            ("ascii".into(), "https://origin-7.internal:8443".into()),
            ("utf8".into(), "café 🚀 東京".into()),
            ("huge".into(), "x".repeat(8192)),
        ]),
        calls: 0,
    };

    let res = vm
        .with_fast_host_ctx(
            &mut host,
            |b| {
                b.bind_global_opt_str("kvGet", |st, key| {
                    st.calls += 1;
                    st.kv.get(key).map(String::as_str)
                })?;
                b.bind_global_str("kvOrDefault", |st, key| {
                    st.calls += 1;
                    st.kv.get(key).map(String::as_str).unwrap_or("fallback")
                })?;
                b.bind_global("ownedTag", |st: &mut StrHost, key: &str| -> Option<String> {
                    st.calls += 1;
                    st.kv.get(key).map(|v| format!("own:{v}"))
                })?;
                Ok(())
            },
            |vm| {
                let script = compile_js(
                    r#"
                    const parts = [
                        staticStr("a"),
                        fmtPair("id", 42),
                        optStr(1),
                        String(optStr(0)),
                        kvGet("empty"),
                        kvGet("one"),
                        kvGet("ascii"),
                        kvGet("utf8"),
                        String(kvGet("huge").length),
                        String(kvGet("missing")),
                        kvOrDefault("missing"),
                        ownedTag("one"),
                        // ES2024 toString() coercion fallback:
                        kvOrDefault({ toString() { return "ascii"; } }),
                    ];
                    globalThis.__strOut = parts.join("|");
                    "#,
                );
                vm.run_module(script).unwrap();

                // Force nursery nearly full (only 8 bytes left!) so ASCII return MUST stash & fall back!
                let calls_before_overflow = vm.get_global("__strOut");
                let _ = calls_before_overflow;
                vm.sync_heap_from_state();
                vm.heap.nursery_ptr = vm.heap.nursery_end.saturating_sub(8);
                vm.sync_state_from_heap();

                let overflow_script = compile_js(
                    r#"
                    globalThis.__ov1 = kvGet("ascii");
                    globalThis.__ov2 = ownedTag("ascii");
                    "#,
                );
                vm.run_module(overflow_script).unwrap();

                // Exercise gc_stress = true (must also invoke user closure exactly once!)
                vm.heap.gc_stress = true;
                vm.state.gc_stress = 1;
                let stress_script = compile_js(r#"globalThis.__st1 = kvGet("ascii");"#);
                vm.run_module(stress_script).unwrap();
                vm.heap.gc_stress = false;
                vm.state.gc_stress = 0;

                let out = vm.get_global("__strOut");
                let ov1 = vm.get_global("__ov1");
                let ov2 = vm.get_global("__ov2");
                let st1 = vm.get_global("__st1");
                (
                    unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, out.as_ptr().unwrap()) },
                    unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, ov1.as_ptr().unwrap()) },
                    unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, ov2.as_ptr().unwrap()) },
                    unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, st1.as_ptr().unwrap()) },
                )
            },
        )
        .unwrap();

    assert_eq!(
        res.0,
        "alpha|id=42|Z|undefined||Q|https://origin-7.internal:8443|café 🚀 東京|8192|undefined|fallback|own:Q|https://origin-7.internal:8443"
    );
    assert_eq!(res.1, "https://origin-7.internal:8443");
    assert_eq!(res.2, "own:https://origin-7.internal:8443");
    assert_eq!(res.3, "https://origin-7.internal:8443");
    // Exact single invocation check:
    // 9 stateful calls in first script + 2 forced nursery-overflow calls + 1 gc_stress call = 12!
    assert_eq!(
        host.calls, 12,
        "every string-returning CapFast call (including utf8, >4KiB, nursery overflow, and gc_stress) MUST invoke host closure exactly once"
    );

    // Post-scope revocation check: calling kvGet after with_fast_host_ctx returns MUST throw!
    let revoked_script = compile_js(
        r#"
        let threw = false;
        try { kvGet("ascii"); } catch (e) { threw = true; }
        globalThis.__revokedThrew = threw;
        "#,
    );
    vm.run_module(revoked_script).unwrap();
    assert_eq!(vm.get_global("__revokedThrew"), Value::TRUE);
}
