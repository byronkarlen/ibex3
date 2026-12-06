//! Integration tests for LLP 0014.000, 0014.001, and 0014.003 §2.2 VM primitives:
//! - ThrownReport & StopContext (with OOM-safe `CallFrame.mod_id`)
//! - Cross-thread `InterruptHandle` (`Pause` + `resume_with_fuel` & uncatchable `Abort`)
//! - Bounded deterministic unhandled Promise rejections
//! - Complete `console.*`, inert `inspect_fmt`, `summarize_value_shape`, and raw `print()` parity
//! - `Vm::describe_realm`
//! - `oom_latched` in-place `RealmTemplate` recovery, `Vm::from_template`, & `host_ext` preservation
//! - `IBS0` v10 rebindable prelude-cap snapshots (fail-closed on unbound / mismatched caps)

use ibex_compile::{CompileOptions, compile_source};
use ibex_value::Value;
use ibex_vm::{
    CapSlot, ConsoleLevel, HostClock, HostConsole, HostEnv, InterruptHandle,
    MAX_TRACKED_UNHANDLED_REJECTIONS, PauseReason, RunOutcome, StopReason, Vm, VmConfig, VmError,
    restore_snapshot, restore_snapshot_with_caps, save_snapshot, save_snapshot_with_prelude_caps,
    summarize_value_shape,
};
use std::sync::{Arc, Mutex};

fn compile(src: &str, filename: &str) -> Vec<u8> {
    compile_source(
        src,
        &CompileOptions {
            filename: filename.to_owned(),
            is_script: true,
            ..CompileOptions::default()
        },
    )
    .expect("compile")
}

#[test]
fn thrown_report_preserves_immutable_vm_frames_against_tampered_stack() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let src = r#"
        function inner() {
            const e = new TypeError("bad input");
            e.stack = "spoofed by guest";
            throw e;
        }
        function outer() {
            return inner();
        }
        outer();
    "#;
    let err = vm.run_module(compile(src, "tamper.js")).unwrap_err();
    assert!(matches!(err, VmError::Thrown(_)));
    let report = vm.inspect_pending_exception();
    assert_eq!(report.name.as_deref(), Some("TypeError"));
    assert_eq!(report.message.as_deref(), Some("bad input"));
    assert_eq!(report.guest_stack.as_deref(), Some("spoofed by guest"));
    assert!(
        report.vm_frames.iter().any(|f| f.fn_name == "inner" && f.source_file == "tamper.js"),
        "expected immutable inner frame, got {:?}",
        report.vm_frames
    );
    assert!(
        report.vm_frames.iter().any(|f| f.fn_name == "outer"),
        "expected immutable outer frame, got {:?}",
        report.vm_frames
    );
    // Because guest_stack lacks `\n    at `, format_with_stack falls back to immutable VM frames!
    let rendered = report.format_with_stack();
    assert!(rendered.contains("TypeError: bad input"), "rendered: {rendered}");
    assert!(rendered.contains("at inner (tamper.js:"), "rendered: {rendered}");
}

#[test]
fn thrown_report_detects_frozen_cap_denied() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let (cap_fn, _slot) = vm
        .mint_host_cap(
            "secretTool",
            Box::new(|vm, _slot, _args| {
                Err(vm.make_cap_denied_error("policy_denied", "secretTool", "blocked by policy"))
            }),
        )
        .unwrap();
    vm.set_global("secretTool", cap_fn).unwrap();
    let err = vm
        .run_module(compile("secretTool();", "cap.js"))
        .unwrap_err();
    assert!(matches!(err, VmError::Thrown(_)));
    let report = vm.inspect_pending_exception();
    assert!(report.is_cap_denied(), "expected CAP_DENIED, got {report:?}");
    assert_eq!(report.cap_name.as_deref(), Some("secretTool"));
    assert_eq!(report.cap_reason.as_deref(), Some("policy_denied"));
}

#[test]
fn interrupt_handle_pause_resumes_and_abort_is_uncatchable() {
    // 1. Cross-thread Pause -> inspect stack -> clear -> resume_with_fuel -> exact result!
    let handle = InterruptHandle::new();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.set_interrupt_handle(Some(handle.clone()));

    let src = r#"
        function spinThenFinish() {
            let acc = 0;
            for (let i = 0; i < 400000; i++) {
                acc += 1;
            }
            return acc;
        }
        globalThis.spinResult = spinThenFinish();
    "#;
    let ibc = compile(src, "spin.js");
    // Request pause right away so the first slice boundary pauses deterministically.
    let h_bg = handle.clone();
    let t = std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_millis(1));
        h_bg.request_pause();
    });
    // Also trigger pause synchronously on first check via stepped fuel? Better: let thread fire or
    // use a modest loop; to keep the test 100% deterministic even on fast CPUs, request_pause before
    // running a second time as well.
    let _ = t.join();
    handle.request_pause();

    let out = vm.run_module_stepped(ibc).unwrap();
    assert!(matches!(out, RunOutcome::OutOfFuel));
    assert_eq!(vm.last_pause_reason(), Some(PauseReason::Interrupt));

    handle.clear();
    let final_out = vm.resume_with_fuel(u64::MAX).unwrap();
    assert!(matches!(final_out, RunOutcome::Completed(_)));
    assert_eq!(vm.get_global("spinResult").as_f64(), Some(400_000.0));

    // 2. Cross-thread Abort terminates an infinite loop inside try/catch uncatchably!
    let abort_handle = InterruptHandle::new();
    let mut vm2 = Vm::new(VmConfig::default()).unwrap();
    vm2.set_interrupt_handle(Some(abort_handle.clone()));
    let inf_ibc = compile(
        r#"
        function trapped() {
            let escaped = false;
            try {
                while (true) {}
            } catch (e) {
                escaped = true;
            }
            return escaped;
        }
        trapped();
        "#,
        "abort.js",
    );
    let h_abort = abort_handle.clone();
    let stopper = std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_millis(5));
        h_abort.request_abort();
    });
    let err = vm2.run_module(inf_ibc).unwrap_err();
    stopper.join().unwrap();
    assert!(matches!(err, VmError::BudgetExceeded));
    let ctx = vm2.last_stop_context().expect("StopContext recorded");
    assert_eq!(ctx.reason, StopReason::Interrupted);
    assert!(
        ctx.frames.iter().any(|f| f.fn_name == "trapped" && f.source_file == "abort.js"),
        "expected active frame in StopContext: {:?}",
        ctx.frames
    );
}

#[test]
fn bounded_unhandled_promise_rejections_and_late_catch() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    // 1. Handled rejection (both immediate and late-attached before turn drain) -> 0 unhandled.
    vm.run_module(compile(
        r#"
        const p1 = Promise.reject(new Error("handled immediately"));
        p1.catch(() => {});
        const p2 = Promise.reject("handled via then");
        p2.then(null, () => {});
        "#,
        "handled.js",
    ))
    .unwrap();
    let (rejs, overflow) = vm.take_unhandled_rejections();
    assert!(rejs.is_empty(), "expected 0 unhandled, got {}", rejs.len());
    assert_eq!(overflow, 0);

    // 2. Single unhandled rejection captured accurately.
    vm.run_module(compile(
        r#"Promise.reject(new RangeError("missed rejection"));"#,
        "unhandled.js",
    ))
    .unwrap();
    let (rejs, overflow) = vm.take_unhandled_rejections();
    assert_eq!(rejs.len(), 1);
    assert_eq!(overflow, 0);
    let rep = vm.inspect_thrown(rejs[0]);
    assert_eq!(rep.summary, "RangeError: missed rejection");

    // 3. Overflow > MAX_TRACKED_UNHANDLED_REJECTIONS stays bounded and reports exact overflow!
    let count = MAX_TRACKED_UNHANDLED_REJECTIONS + 17;
    vm.run_module(compile(
        &format!("for (let i = 0; i < {count}; i++) Promise.reject(i);"),
        "overflow.js",
    ))
    .unwrap();
    let (rejs, overflow) = vm.take_unhandled_rejections();
    assert_eq!(rejs.len(), MAX_TRACKED_UNHANDLED_REJECTIONS);
    assert_eq!(overflow, 17);
}

#[test]
fn console_completeness_inert_inspect_and_raw_print_parity() {
    let captured: Arc<Mutex<Vec<(ConsoleLevel, String)>>> = Arc::new(Mutex::new(Vec::new()));
    let cap_clone = captured.clone();
    let cfg = VmConfig {
        host_env: HostEnv {
            clock: HostClock::Fixed(1_700_000_000_000),
            console: Some(HostConsole::new(move |lvl, msg| {
                cap_clone.lock().unwrap().push((lvl, msg.to_owned()));
            })),
            ..HostEnv::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).unwrap();

    vm.run_module(compile(
        r#"
        print({ a: 1 });
        console.log({ a: 1, b: [2, 3] });
        const cyc = { name: "loop" };
        cyc.self = cyc;
        console.log(cyc);
        const hostile = { get boom() { throw new Error("must not run"); }, ok: 42 };
        console.log(hostile);
        console.warn("careful");
        console.error("failed");
        console.assert(false, "check", 99);
        console.assert(true, "silent");
        console.count("hit");
        console.count("hit");
        console.countReset("hit");
        console.count("hit");
        console.time("t1");
        console.timeLog("t1", "mid");
        console.timeEnd("t1");
        console.table([{ id: 1, name: "a" }, { id: 2, name: "b" }]);
        console.dir("quoted");
        console.trace("here");
        globalThis.bigArr = Array.from({ length: 100 }, (_, i) => ({ id: i, name: "n" + i }));
        "#,
        "console_test.js",
    ))
    .unwrap();

    let logs = captured.lock().unwrap().clone();
    assert_eq!(logs[0], (ConsoleLevel::Log, "[object Object]".to_owned()));
    assert_eq!(logs[1], (ConsoleLevel::Log, "{ a: 1, b: [ 2, 3 ] }".to_owned()));
    assert!(logs[2].1.contains("[Circular]"), "got: {}", logs[2].1);
    assert!(logs[3].1.contains("[Getter]") && logs[3].1.contains("ok: 42"), "got: {}", logs[3].1);
    assert_eq!(logs[4], (ConsoleLevel::Warn, "careful".to_owned()));
    assert_eq!(logs[5], (ConsoleLevel::Error, "failed".to_owned()));
    assert_eq!(logs[6], (ConsoleLevel::Error, "Assertion failed: check 99".to_owned()));
    assert_eq!(logs[7], (ConsoleLevel::Log, "hit: 1".to_owned()));
    assert_eq!(logs[8], (ConsoleLevel::Log, "hit: 2".to_owned()));
    assert_eq!(logs[9], (ConsoleLevel::Log, "hit: 1".to_owned()));
    assert!(logs[10].1.starts_with("t1: ") && logs[10].1.ends_with(" mid"), "got: {}", logs[10].1);
    assert!(logs[11].1.starts_with("t1: ") && logs[11].1.ends_with("ms"), "got: {}", logs[11].1);
    assert!(logs[12].1.contains("| (index) | id | name |"), "got: {}", logs[12].1);
    assert_eq!(logs[13], (ConsoleLevel::Log, "'quoted'".to_owned()));
    assert!(logs[14].1.contains("Trace: here") && logs[14].1.contains("console_test.js"), "got: {}", logs[14].1);

    let big_arr = vm.get_global("bigArr");
    let sketch = summarize_value_shape(&vm, big_arr, 512);
    assert!(
        sketch.starts_with("Array(100) of { id: number, name: string } [sample:"),
        "unexpected shape sketch: {sketch}"
    );
}

#[test]
fn describe_realm_reflects_live_globals() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.set_global("customAgentTool", Value::from_f64(1.0)).unwrap();
    let desc = vm.describe_realm();
    assert!(desc.locked_down);
    assert!(desc.globals.iter().any(|g| g == "Object"));
    assert!(desc.globals.iter().any(|g| g == "console"));
    assert!(desc.globals.iter().any(|g| g == "print"));
    assert!(desc.globals.iter().any(|g| g == "customAgentTool"));
}

#[test]
fn oom_latched_in_place_template_recovery_and_from_template() {
    let make_cfg = || VmConfig {
        max_heap_bytes: 2 * 1024 * 1024,
        ..VmConfig::default()
    };
    let mut vm = Vm::new(make_cfg()).unwrap();
    // Register a persistent host_ext entry to verify reset_from_template preserves it!
    vm.abort_hooks.set_host_ext(Some(Arc::new(42u32)));
    let tmpl = Arc::new(vm.capture_realm_template().unwrap());
    assert!(tmpl.approx_bytes() > 0);

    // Exhaust heap via unbounded array allocation -> triggers oom_latched (NOT corrupt!).
    let oom_ibc = compile(
        r#"
        function blowUp() {
            const a = [];
            while (true) {
                a.push(new Uint8Array(65536));
            }
        }
        blowUp();
        "#,
        "oom.js",
    );
    let err = vm.run_module(oom_ibc).unwrap_err();
    assert!(matches!(err, VmError::OutOfMemory));
    assert!(vm.heap.is_oom_latched(), "expected oom_latched");
    assert!(!vm.heap.is_corrupt(), "ordinary OOM must not mark heap corrupt");
    let ctx = vm.last_stop_context().expect("OOM StopContext recorded");
    assert!(matches!(ctx.reason, StopReason::Oom(_)));
    assert!(!ctx.heap_corrupt);

    // In-place template reset recovers cleanly AND clears oom_latched AND keeps host_ext!
    vm.reset_from_template(&tmpl).expect("in-place recovery after oom_latched");
    assert!(!vm.heap.is_oom_latched());
    assert!(!vm.heap.is_poisoned());
    assert_eq!(
        vm.abort_hooks
            .host_ext()
            .and_then(|e| e.downcast_ref::<u32>().copied()),
        Some(42u32)
    );

    vm.run_module(compile("globalThis.okVal = new Uint8Array(1024).length + 7;", "ok.js")).unwrap();
    assert_eq!(vm.get_global("okVal").as_f64(), Some(1031.0));

    // Fresh shell construction via Vm::from_template from another thread (Arc<RealmTemplate>: Send+Sync).
    let tmpl2 = Arc::clone(&tmpl);
    let handle = std::thread::spawn(move || {
        let mut fresh = Vm::from_template(&tmpl2, make_cfg()).unwrap();
        fresh.run_module(compile("globalThis.w = 20 + 22;", "worker.js")).unwrap();
        fresh.get_global("w").as_f64()
    });
    assert_eq!(handle.join().unwrap(), Some(42.0));
}

#[test]
fn ibs0_v10_rebindable_prelude_caps_roundtrip_and_fail_closed() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let (cap_fn, slot) = vm
        .mint_rebindable_cap(
            "addBias",
            Box::new(|_vm, _slot, args| {
                let x = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
                Ok(Value::from_f64(x + 10.0))
            }),
        )
        .unwrap();
    vm.set_global("addBias", cap_fn).unwrap();
    vm.run_module(compile("globalThis.saved = addBias(5);", "t1.js")).unwrap();
    assert_eq!(vm.get_global("saved").as_f64(), Some(15.0));

    // Plain save_snapshot MUST reject realms holding live HostCap handles!
    assert!(save_snapshot(&mut vm).is_err());

    // save_snapshot_with_prelude_caps succeeds for declared slots!
    let snap = save_snapshot_with_prelude_caps(&mut vm, &[slot]).expect("save v10 prelude-cap snapshot");

    // Plain restore_snapshot MUST fail closed!
    assert!(restore_snapshot(&snap, VmConfig::default()).is_err());

    // Wrong generation MUST fail closed!
    let wrong_slot = CapSlot {
        slot: slot.slot,
        generation: slot.generation + 1,
    };
    assert!(
        restore_snapshot_with_caps(
            &snap,
            VmConfig::default(),
            vec![(wrong_slot, Box::new(|_, _, _| Ok(Value::UNDEFINED)))],
        )
        .is_err()
    );

    // Matching slot rebinds cleanly to a NEW host callback and preserves heap state!
    let mut vm2 = restore_snapshot_with_caps(
        &snap,
        VmConfig::default(),
        vec![(
            slot,
            Box::new(|_vm, _slot, args| {
                let x = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
                Ok(Value::from_f64(x + 100.0))
            }),
        )],
    )
    .expect("restore v10 snapshot with rebound cap");

    assert_eq!(vm2.get_global("saved").as_f64(), Some(15.0));
    vm2.run_module(compile("globalThis.v2 = addBias(saved);", "t2.js")).unwrap();
    assert_eq!(vm2.get_global("v2").as_f64(), Some(115.0));
}

#[test]
fn inspect_fmt_dag_deep_promise_hostile_timelog_and_overflow_rejection_handling() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let src = r#"
        // 1. Deeply chained rejected Promises + wide DAG must not overflow stack or OOM in inspect_fmt
        let p = Promise.reject(1);
        for (let i = 0; i < 400; i++) {
            const next = Promise.reject(p);
            p.catch(() => {});
            p = next;
        }
        p.catch(() => {});
        globalThis.deepPromise = p;

        let d = [1, 2, 3, 4];
        for (let i = 0; i < 12; i++) d = [d, d, d, d];
        globalThis.dag = d;

        // 2. Hostile label in console.timeLog must stay inert (zero GC UAF)
        const hostile = { toString() { return "x".repeat(10000); } };
        console.time(hostile);
        console.timeLog(hostile, { a: 1, b: [2, 3] });
        console.timeEnd(hostile);

        // 3. 100 rejected promises all handled via Promise.allSettled must clear overflow back to 0!
        const ps = Array.from({ length: 100 }, (_, i) => Promise.reject(i));
        Promise.allSettled(ps);
    "#;
    vm.run_module(compile(src, "stress_diag.js")).unwrap();

    let dp = vm.get_global("deepPromise");
    let s_p = ibex_vm::format_inspect(&vm, dp, &ibex_vm::InspectFormatOptions::console());
    assert!(s_p.contains("Promise { <rejected>"), "got: {s_p}");

    let dag_val = vm.get_global("dag");
    let s_dag = ibex_vm::format_inspect(&vm, dag_val, &ibex_vm::InspectFormatOptions::console());
    assert!(s_dag.len() <= 8192, "DAG inspect output blew budget: {}", s_dag.len());

    let (unhandled, overflow) = vm.take_unhandled_rejections();
    assert!(unhandled.is_empty(), "expected 0 unhandled, got {}", unhandled.len());
    assert_eq!(overflow, 0, "overflow must decrement back to 0 when all 100 rejections are handled");

    // 4. Plain object with code: "CAP_DENIED" must NOT spoof is_cap_denied()!
    let err = vm
        .run_module(compile(
            r#"throw Object.freeze({ code: "CAP_DENIED", cap: "fake", reason: "spoof" });"#,
            "spoof.js",
        ))
        .unwrap_err();
    assert!(matches!(err, VmError::Thrown(_)));
    let rep = vm.inspect_pending_exception();
    assert!(!rep.is_cap_denied(), "spoofed plain object must NOT be classified as CAP_DENIED");
}
