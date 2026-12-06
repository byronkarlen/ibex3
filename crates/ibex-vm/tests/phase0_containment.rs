//! Adversarial Phase 0 containment, OCap lockdown, pooled `RealmTemplate` reset,
//! generational `CapTable`, and unified `HostEnv` test suite (LLP 0006.001 & 0006.005).

use ibex_compile::{CompileOptions, compile_source};
use ibex_value::Value;
use ibex_vm::{
    ConsoleLevel, HostClock, HostConsole, HostEnv, HostRng, RunOutcome, Vm, VmConfig, VmError,
    json, save_snapshot,
};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

fn compile_js(src: &str) -> Vec<u8> {
    compile_source(src, &CompileOptions::default()).expect("compile JS")
}

fn run_js(vm: &mut Vm, src: &str) -> Result<Value, VmError> {
    let ibc = compile_js(src);
    vm.run_module(ibc)
}

// ============================================================================
// 1. Airtight max_heap_bytes: JS objects, Uint8Array, HostArena, AtomTable
// ============================================================================

#[test]
fn oom_via_js_objects_uint8array_host_arena_and_json_unique_atoms() {
    // (a) JS object/array flood hits max_heap_bytes cleanly
    {
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            ..VmConfig::default()
        })
        .unwrap();
        let res = run_js(
            &mut vm,
            r#"
            const arr = [];
            for (let i = 0; i < 20000; i++) {
                arr.push({ a: i, b: i + 1, c: i + 2, d: i + 3, buf: new Array(256).fill(i) });
            }
            arr.length;
            "#,
        );
        assert!(
            matches!(res, Err(VmError::OutOfMemory) | Err(VmError::Thrown(_))),
            "expected OOM on object flood, got {res:?}"
        );
    }

    // (b) Oversized Uint8Array hits max_heap_bytes cleanly
    {
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            ..VmConfig::default()
        })
        .unwrap();
        let res = run_js(&mut vm, "new Uint8Array(8 * 1024 * 1024).length;");
        assert!(
            res.is_err(),
            "expected OOM for 8 MiB Uint8Array on 4 MiB heap"
        );
    }

    // (c) Cap-checked HostArena refuses growth past max_heap_bytes
    {
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            ..VmConfig::default()
        })
        .unwrap();
        let chunk = vec![b'x'; 256 * 1024];
        let mut oom_hit = false;
        for _ in 0..32 {
            if vm.heap.host_arena_push_slice(&chunk).is_err() {
                oom_hit = true;
                break;
            }
        }
        assert!(
            oom_hit,
            "HostArena push_slice MUST fail with OutOfMemory before exceeding 4 MiB"
        );
        assert!(
            vm.heap.charged_bytes() <= vm.heap.max_heap_bytes,
            "charged_bytes {} must stay <= max_heap_bytes {}",
            vm.heap.charged_bytes(),
            vm.heap.max_heap_bytes
        );

        let huge = vec![b'y'; 5 * 1024 * 1024].into_boxed_slice();
        assert!(vm.heap.host_arena_push_bytes(huge).is_err());
    }

    // (d) JSON.parse with many unique keys hits max_heap_bytes via AtomTable::charge_aux!
    {
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            ..VmConfig::default()
        })
        .unwrap();
        let mut payload = String::from("{");
        for i in 0..40_000 {
            if i > 0 {
                payload.push(',');
            }
            payload.push_str(&format!("\"unique_key_{i:08}_padding_abcdefghij\":1"));
        }
        payload.push('}');
        let res = json::json_parse(&mut vm, &payload);
        assert!(
            res.is_err(),
            "JSON.parse with 40k unique keys MUST hit OOM under 4 MiB max_heap_bytes"
        );
        assert!(
            vm.heap.charged_bytes() <= vm.heap.max_heap_bytes,
            "AtomTable growth must not exceed max_heap_bytes"
        );
    }

    // (e) Single huge JSON key exceeding max_heap_bytes latches AtomTable OOM without unbounded alloc
    {
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            ..VmConfig::default()
        })
        .unwrap();
        let res = run_js(
            &mut vm,
            r#"
            let s = "k";
            for (let i = 0; i < 22; i++) s = s + s; // 4 MiB key (2x in AtomTable > 4 MiB cap)
            JSON.parse('{"' + s + '":1}');
            "#,
        );
        assert!(
            matches!(res, Err(VmError::OutOfMemory) | Err(VmError::Thrown(_))),
            "expected OOM on giant JSON key, got {res:?}"
        );
    }

    // (f) External string concat (>16 KiB) triggering major GC must bump proto_epoch so
    // synthetic Array/String PICs never observe stale prototype pointers.
    {
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            ..VmConfig::default()
        })
        .unwrap();
        let res = run_js(
            &mut vm,
            r#"
            for (let batch = 0; batch < 1000; batch++) {
                let parts = [];
                for (let i = 0; i < 500; i++) {
                    parts.push(`"unique_key_${batch}_${i}_${"x".repeat(64)}":1`);
                }
                JSON.parse("{" + parts.join(",") + "}");
            }
            "#,
        );
        assert!(
            matches!(res, Err(VmError::OutOfMemory)),
            "expected clean OutOfMemory (no stale PIC TypeError), got {res:?}"
        );
    }
}

// ============================================================================
// 2. Vm::call_value_stepped + Wall-Clock Deadline Preemption
// ============================================================================

#[test]
fn call_value_stepped_deterministic_fuel_and_microtask_drain() {
    let src = r#"
        globalThis.compute = function(n) {
            let sum = 0;
            for (let i = 0; i < n; i++) {
                sum += i;
            }
            Promise.resolve(sum).then((v) => {
                globalThis.microtaskVal = v;
            });
            return sum;
        };
    "#;
    let ibc = compile_js(src);

    // Unpaused reference run
    let mut vm_ref = Vm::new(VmConfig::default()).unwrap();
    vm_ref.run_module(ibc.clone()).unwrap();
    let base_spent = vm_ref.fuel_spent();
    let f_ref = vm_ref.get_global("compute");
    let res_ref = vm_ref
        .call_value_stepped(f_ref, Value::UNDEFINED, &[Value::from_f64(5_000.0)])
        .unwrap();
    let RunOutcome::Completed(v_ref) = res_ref else {
        panic!("expected Completed on unlimited fuel");
    };
    assert_eq!(v_ref.as_f64(), Some(12_497_500.0));
    assert_eq!(
        vm_ref.get_global("microtaskVal").as_f64(),
        Some(12_497_500.0)
    );
    let expected_call_fuel = vm_ref.fuel_spent() - base_spent;
    assert!(expected_call_fuel >= 5_000);

    // Deterministic stepped run (deadline = None, fuel quantum = 500)
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(ibc).unwrap();
    let step_base = vm.fuel_spent();
    vm.set_deadline(None);
    vm.set_fuel_budget(500);
    let f = vm.get_global("compute");
    let mut pauses = 0u32;
    let mut outcome = vm
        .call_value_stepped(f, Value::UNDEFINED, &[Value::from_f64(5_000.0)])
        .unwrap();
    while matches!(outcome, RunOutcome::OutOfFuel) {
        pauses += 1;
        assert!(pauses < 100, "too many pauses");
        outcome = vm.resume_call_stepped(500).unwrap();
    }
    let RunOutcome::Completed(v) = outcome else {
        panic!("expected Completed");
    };
    assert!(pauses >= 9, "expected multiple fuel pauses, got {pauses}");
    assert_eq!(v.as_f64(), Some(12_497_500.0));
    assert_eq!(vm.get_global("microtaskVal").as_f64(), Some(12_497_500.0));
    assert_eq!(vm.fuel_spent() - step_base, expected_call_fuel);
    assert!(!vm.timed_out());
}

#[test]
fn wall_clock_deadline_preempts_tight_loop_call_and_regexp() {
    // (a) Tight infinite loop preempted cleanly via ibex_slow_budget deadline check
    {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let ibc = compile_js("let x = 0; while (true) { x++; }");
        let t0 = Instant::now();
        vm.set_deadline(Some(t0 + Duration::from_millis(30)));
        let res = vm.run_module(ibc);
        assert!(matches!(res, Err(VmError::BudgetExceeded)), "got {res:?}");
        assert!(
            vm.timed_out(),
            "vm.timed_out() must be true after deadline expiry"
        );
        assert!(
            t0.elapsed() < Duration::from_secs(2),
            "tight loop preemption took too long: {:?}",
            t0.elapsed()
        );
    }

    // (b) call_value_stepped on infinite loop returns BudgetExceeded (NOT OutOfFuel) on timeout!
    {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        run_js(&mut vm, "globalThis.spin = function() { while (true) {} };").unwrap();
        let f = vm.get_global("spin");
        vm.set_deadline(Some(Instant::now() + Duration::from_millis(25)));
        let res = vm.call_value_stepped(f, Value::UNDEFINED, &[]);
        assert!(matches!(res, Err(VmError::BudgetExceeded)), "got {res:?}");
        assert!(vm.timed_out());
    }

    // (c) Repeated backtracking RegExp preempted cleanly via charge_runtime_fuel deadline check
    {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let ibc = compile_js(
            r#"
            const re = /(a+)+b/;
            const s = "aaaaaaaaaaaaaaaaaaaaaac";
            let hits = 0;
            for (let i = 0; i < 100000; i++) {
                if (re.test(s)) hits++;
            }
            hits;
            "#,
        );
        let t0 = Instant::now();
        vm.set_deadline(Some(t0 + Duration::from_millis(30)));
        let res = vm.run_module(ibc);
        assert!(
            matches!(res, Err(VmError::BudgetExceeded)),
            "expected RegExp timeout, got {res:?}"
        );
        assert!(vm.timed_out());
        assert!(t0.elapsed() < Duration::from_secs(2));
    }

    // (d) Direct charge_fuel also enforces wall-clock deadline even with unlimited fuel
    {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        vm.set_deadline(Some(Instant::now() - Duration::from_millis(1)));
        assert!(matches!(vm.charge_fuel(1), Err(VmError::BudgetExceeded)));
        assert!(vm.timed_out());
    }
}

// ============================================================================
// 3. Unified HostEnv (Clock, Pluggable RNG + entropy_draws, Console)
// ============================================================================

#[test]
fn host_env_rng_entropy_draws_console_and_snapshot_safety() {
    // (a) Default deterministic xorshift still increments entropy_draws across Math.random & host_random_bytes
    {
        let mut vm1 = Vm::new(VmConfig::default()).unwrap();
        let mut vm2 = Vm::new(VmConfig::default()).unwrap();
        let r1 = run_js(&mut vm1, "Math.random() + Math.random() + Math.random();").unwrap();
        let r2 = run_js(&mut vm2, "Math.random() + Math.random() + Math.random();").unwrap();
        assert_eq!(r1.as_f64(), r2.as_f64());
        assert_eq!(vm1.entropy_draws(), 3);

        let mut b1 = [0u8; 16];
        let mut b2 = [0u8; 16];
        vm1.host_random_bytes(&mut b1).unwrap();
        vm2.host_random_bytes(&mut b2).unwrap();
        assert_eq!(b1, b2);
        assert_eq!(vm1.entropy_draws(), 4);
    }

    // (b) Custom HostRng + HostConsole + HostClock outside GC heap
    let counter = Arc::new(AtomicU64::new(100));
    let counter_cb = counter.clone();
    let logs: Arc<Mutex<Vec<(ConsoleLevel, String)>>> = Arc::new(Mutex::new(Vec::new()));
    let logs_cb = logs.clone();

    let cfg = VmConfig {
        host_env: HostEnv {
            clock: HostClock::Fixed(1_700_000_000_000),
            rng: Some(HostRng::from_next_u64(move || {
                counter_cb.fetch_add(1, Ordering::SeqCst) << 11
            })),
            console: Some(HostConsole::new(move |level, msg| {
                logs_cb
                    .lock()
                    .unwrap()
                    .push((level, format!("{} {}", level.prefix(), msg)));
            })),
            ..HostEnv::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    assert_eq!(vm.host_env().now_epoch_ms(), 1_700_000_000_000);

    run_js(
        &mut vm,
        r#"
        const a = Math.random();
        const b = Math.random();
        console.log("hello", 1);
        console.info("info-msg");
        console.warn("warn-msg");
        console.error("err-msg");
        console.debug("dbg-msg");
        globalThis.res = [a, b, Date.now()];
        "#,
    )
    .unwrap();
    let res = vm.get_global("res");
    assert_eq!(vm.entropy_draws(), 2);

    // Verify exact deterministic Math.random() values from custom HostRng
    let arr_ptr = res.as_ptr().unwrap();
    let a = ibex_vm::object::array_get(&vm, arr_ptr, 0)
        .as_f64()
        .unwrap();
    let b = ibex_vm::object::array_get(&vm, arr_ptr, 1)
        .as_f64()
        .unwrap();
    let now = ibex_vm::object::array_get(&vm, arr_ptr, 2)
        .as_f64()
        .unwrap();
    let inv = 1.0 / ((1u64 << 53) as f64);
    assert_eq!(a, 100.0 * inv);
    assert_eq!(b, 101.0 * inv);
    assert_eq!(now, 1_700_000_000_000.0);

    // Verify host_random_bytes uses the same HostRng and increments entropy_draws
    let mut buf = [0u8; 8];
    vm.host_random_bytes(&mut buf).unwrap();
    assert_eq!(u64::from_le_bytes(buf), 102u64 << 11);
    assert_eq!(vm.entropy_draws(), 3);

    // Verify structured console capture across all 5 levels
    let captured = logs.lock().unwrap().clone();
    assert_eq!(
        captured,
        vec![
            (ConsoleLevel::Log, "[log] hello 1".to_string()),
            (ConsoleLevel::Info, "[info] info-msg".to_string()),
            (ConsoleLevel::Warn, "[warn] warn-msg".to_string()),
            (ConsoleLevel::Error, "[error] err-msg".to_string()),
            (ConsoleLevel::Debug, "[debug] dbg-msg".to_string()),
        ]
    );

    // Snapshot-safe: HostEnv lives outside the GC heap, so save_snapshot succeeds cleanly!
    let snap = save_snapshot(&mut vm).unwrap();
    assert!(!snap.is_empty());
}

// ============================================================================
// 4. OCap Header Freeze + Native lockdown_intrinsics + CustomError override
// ============================================================================

#[test]
fn ocap_header_freeze_lockdown_and_custom_error_override() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    assert!(vm.locked_down);

    let res = run_js(
        &mut vm,
        r#"
        function expectThrows(label, fn) {
            let threw = false;
            try { fn(); } catch (e) { threw = e instanceof TypeError; }
            if (!threw) throw new Error("expected TypeError for: " + label);
        }

        // 1. Frozen NativeFnCell (lazy props allocation blocked!)
        globalThis.step = "1";
        expectThrows("Array.prototype.push.evil = 1", () => {
            Array.prototype.push.evil = 1;
        });
        if (Array.prototype.push.evil !== undefined) {
            throw new Error("Array.prototype.push.evil leaked state");
        }
        expectThrows("defineProperty on push", () => {
            Object.defineProperty(Array.prototype.push, "x", { value: 1 });
        });
        expectThrows("setPrototypeOf on push", () => {
            Object.setPrototypeOf(Array.prototype.push, {});
        });

        // 2. Frozen console + console methods
        globalThis.step = "2";
        expectThrows("console.evil = 1", () => { console.evil = 1; });
        expectThrows("console.log = 1", () => { console.log = 1; });
        expectThrows("console.log.evil = 1", () => { console.log.evil = 1; });
        expectThrows("setPrototypeOf(console)", () => { Object.setPrototypeOf(console, {}); });

        // 3. Prototype tampering blocked
        globalThis.step = "3";
        expectThrows("Object.prototype.polluted", () => { Object.prototype.polluted = 123; });
        expectThrows("Error.prototype.name = Tampered", () => { Error.prototype.name = "Tampered"; });

        // 4. Intrinsic globalThis bindings are non-writable & non-configurable,
        //    while globalThis itself stays extensible in default (stateless) lockdown.
        globalThis.step = "4";
        expectThrows("globalThis.Object = 1", () => { globalThis.Object = 1; });
        expectThrows("globalThis.WeakMap = 1", () => { globalThis.WeakMap = 1; });
        expectThrows("globalThis.Promise = 1", () => { globalThis.Promise = 1; });
        expectThrows("setPrototypeOf(globalThis)", () => { Object.setPrototypeOf(globalThis, {}); });
        globalThis.statelessScratch = 77;
        if (globalThis.statelessScratch !== 77) throw new Error("globalThis should stay extensible");

        // 5. enableOverride-compatible data-property shadowing on subclass instances!
        globalThis.step = "5";
        class CustomError extends Error {
            constructor(m) {
                super(m);
                this.name = "CustomError";
            }
        }
        const ce = new CustomError("boom");
        if (ce.name !== "CustomError" || ce.message !== "boom" || !(ce instanceof Error)) {
            throw new Error("CustomError override failed: " + ce.name + ":" + ce.message);
        }
        if (Error.prototype.name !== "Error") {
            throw new Error("Error.prototype.name was mutated");
        }

        // 6. User Object.freeze on Closure and Array sets FLAG_FROZEN
        globalThis.step = "6";
        const f = Object.freeze(function() { return 1; });
        expectThrows("frozen closure prop", () => { f.secret = 2; });
        expectThrows("frozen closure proto", () => { Object.setPrototypeOf(f, {}); });
        const a = Object.freeze([1, 2, 3]);
        expectThrows("frozen array elem write", () => { a[0] = 99; });
        expectThrows("frozen array prop write", () => { a.extra = 1; });
        if (a[0] !== 1) throw new Error("frozen array element was mutated");

        // 7. Legacy mutable RegExp statics and Error.prepareStackTrace are absent
        globalThis.step = "7";
        if (RegExp.$1 !== undefined || RegExp.lastMatch !== undefined || Error.prepareStackTrace !== undefined) {
            throw new Error("legacy mutable static leaked");
        }

        globalThis.ocapResult = "all-ocap-checks-passed";
        "#,
    );
    if let Err(e) = res {
        let step = vm.get_global("step");
        panic!("failed at step {}: {e:?}", vm.format_value(step));
    }
    let out = vm.get_global("ocapResult");
    assert_eq!(vm.format_value(out), "all-ocap-checks-passed");

    // 8. Multi-package lockdown_intrinsics_with_options(true) freezes globalThis completely!
    let mut vm_sess = Vm::new(VmConfig {
        lockdown: false,
        ..VmConfig::default()
    })
    .unwrap();
    vm_sess.lockdown_intrinsics_with_options(true);
    let sess_res = run_js(&mut vm_sess, "globalThis.cannotAdd = 1;");
    assert!(
        matches!(sess_res, Err(VmError::Thrown(ref s)) if s.contains("TypeError")),
        "expected TypeError when globalThis is frozen, got {sess_res:?}"
    );
}

// ============================================================================
// 5. Pooled RealmTemplate + Zero-mmap Fast Reset
// ============================================================================

#[test]
fn realm_template_zero_mmap_100_resets_isolation_and_cross_geometry() {
    let mut tmpl_vm = Vm::new(VmConfig::default()).unwrap();
    let tmpl = tmpl_vm.capture_realm_template().unwrap();
    assert!(tmpl.is_locked_down());
    assert!(tmpl.old_bytes_len() > 0);
    assert!(tmpl.min_heap_bytes() < 4 * 1024 * 1024);

    let call_ibc = compile_js(
        r#"
        if (globalThis.leaked !== undefined) {
            throw new Error("cross-call globalThis leak!");
        }
        globalThis.leaked = 999;
        let blocked = false;
        try { Array.prototype.push.evil = 1; } catch (e) { blocked = true; }
        if (!blocked) throw new Error("lockdown lost after reset");
        globalThis.answer = 42;
        "#,
    );

    // 100 consecutive in-place resets reuse the EXACT same cage_base pointer (zero mmap churn!)
    let mut pool_vm = Vm::new(VmConfig::default()).unwrap();
    let initial_cage_base = pool_vm.heap.cage_base();
    let t0 = Instant::now();
    for _ in 0..100 {
        pool_vm.reset_from_template(&tmpl).unwrap();
        assert_eq!(
            pool_vm.heap.cage_base(),
            initial_cage_base,
            "reset_from_template MUST reuse existing Cage without mmap/munmap!"
        );
    }
    let reset_100_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let avg_reset_ms = reset_100_ms / 100.0;
    eprintln!(
        "RealmTemplate 100 resets: total={reset_100_ms:.2}ms avg={avg_reset_ms:.4}ms (old_bytes={}B)",
        tmpl.old_bytes_len()
    );

    // Verify full isolation + lockdown across consecutive runs on the same pooled shell
    for _ in 0..10 {
        pool_vm.reset_from_template(&tmpl).unwrap();
        assert_eq!(pool_vm.heap.cage_base(), initial_cage_base);
        pool_vm.run_module(call_ibc.clone()).unwrap();
        assert_eq!(pool_vm.get_global("answer").as_f64(), Some(42.0));
    }

    // Cross-geometry compatibility: capture at 64 MiB, reset into an 8 MiB VM shell!
    let mut small_vm = Vm::new(VmConfig {
        max_heap_bytes: 8 * 1024 * 1024,
        ..VmConfig::default()
    })
    .unwrap();
    let small_base = small_vm.heap.cage_base();
    small_vm.reset_from_template(&tmpl).unwrap();
    assert_eq!(small_vm.heap.cage_base(), small_base);
    small_vm.run_module(call_ibc).unwrap();
    assert_eq!(small_vm.get_global("answer").as_f64(), Some(42.0));

    // Module-warmed RealmTemplate: preserves verified module & namespace root while isolating
    // all mutable module-level state across resets (including cross-geometry relocation!).
    let mod_ibc = compile_source(
        r#"
        let counter = 0;
        const bag = new Map();
        const WS = /\s+/;
        export function bump(label) {
            counter += 1;
            bag.set(label, counter);
            return counter + ":" + label.trim().split(WS).length + ":" + bag.size;
        }
        "#,
        &CompileOptions {
            return_module_namespace: true,
            ..CompileOptions::default()
        },
    )
    .expect("compile ESM module");
    let mut mod_tmpl_vm = Vm::new(VmConfig {
        max_heap_bytes: 32 * 1024 * 1024,
        lockdown: false,
        ..VmConfig::default()
    })
    .unwrap();
    mod_tmpl_vm.lockdown_intrinsics_with_options(false);
    let ns_val = mod_tmpl_vm.run_module(mod_ibc).unwrap();
    mod_tmpl_vm.verify_all_modules().unwrap();
    let mod_tmpl = mod_tmpl_vm
        .capture_realm_template_with_root(ns_val)
        .unwrap();
    assert_eq!(mod_tmpl.module_count(), 1);

    let bump_atom_name = "bump";
    for _ in 0..20 {
        let ns = pool_vm.reset_from_template_with_root(&mod_tmpl).unwrap();
        let a_bump = pool_vm.roots.atoms.intern(bump_atom_name);
        let f = ibex_vm::object::get_prop_by_atom(&mut pool_vm, ns, a_bump);
        let r_f = pool_vm.push_root(f);
        let s1 = Value::from_string(pool_vm.alloc_str("  hello   world ").unwrap());
        let out1 = match pool_vm.call_value(pool_vm.root_at(r_f), Value::UNDEFINED, &[s1]) {
            Ok(v) => v,
            Err(e) => panic!("call_value threw: {}", pool_vm.format_value(e)),
        };
        assert_eq!(pool_vm.format_value(out1), "1:2:1");
        let s2 = Value::from_string(pool_vm.alloc_str("a b c").unwrap());
        let out2 = pool_vm
            .call_value(pool_vm.root_at(r_f), Value::UNDEFINED, &[s2])
            .unwrap();
        assert_eq!(pool_vm.format_value(out2), "2:3:2");
        pool_vm.pop_roots(r_f);
    }
    // Cross-geometry relocation for module-warmed RealmTemplate (32 MiB -> 2 MiB)
    let small_ns = small_vm.reset_from_template_with_root(&mod_tmpl).unwrap();
    let a_bump = small_vm.roots.atoms.intern(bump_atom_name);
    let f = ibex_vm::object::get_prop_by_atom(&mut small_vm, small_ns, a_bump);
    let r_f = small_vm.push_root(f);
    let s1 = Value::from_string(small_vm.alloc_str("x y").unwrap());
    let out = small_vm
        .call_value(small_vm.root_at(r_f), Value::UNDEFINED, &[s1])
        .unwrap();
    assert_eq!(small_vm.format_value(out), "1:2:1");
    small_vm.pop_roots(r_f);

    // Refusal when paused frame exists
    let mut paused_vm = Vm::new(VmConfig {
        fuel_budget: 10,
        ..VmConfig::default()
    })
    .unwrap();
    let loop_ibc = compile_js("let s = 0; for (let i = 0; i < 1000; i++) s += i; s;");
    assert!(matches!(
        paused_vm.run_module_stepped(loop_ibc).unwrap(),
        RunOutcome::OutOfFuel
    ));
    assert!(paused_vm.capture_realm_template().is_err());
}

// ============================================================================
// 6. Generational CapTable & Unforgeable Frozen HostCap + GC Reclamation
// ============================================================================

#[test]
fn cap_table_revocation_frozen_cell_gc_reclamation_and_snapshot_refusal() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let hits = Arc::new(AtomicU64::new(0));
    let hits_cb = hits.clone();

    let (cap_val, handle) = vm
        .mint_host_cap(
            "secretFetch",
            Box::new(move |_vm, _slot, args| {
                hits_cb.fetch_add(1, Ordering::SeqCst);
                let n = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
                Ok(Value::from_f64(n + 10.0))
            }),
        )
        .unwrap();
    assert_eq!(vm.cap_live_count(), 1);
    assert!(vm.is_cap_valid(handle));
    vm.set_global("secretFetch", cap_val).unwrap();

    // RealmTemplate AND IBS0 snapshot MUST refuse while a live HostCap exists!
    assert!(vm.capture_realm_template().is_err());
    assert!(save_snapshot(&mut vm).is_err());

    // HostCap is callable, frozen (FLAG_FROZEN | FLAG_IMMUTABLE_PROTO), and stashable in a closure
    run_js(
        &mut vm,
        r#"
        const stashed = secretFetch;
        globalThis.callStashed = (x) => stashed(x);
        let mutated = false;
        try { stashed.evil = 1; mutated = true; } catch (e) {}
        try { Object.defineProperty(stashed, "p", { value: 1 }); mutated = true; } catch (e) {}
        try { Object.setPrototypeOf(stashed, {}); mutated = true; } catch (e) {}
        if (mutated) throw new Error("HostCap was mutated!");
        globalThis.capOut = globalThis.callStashed(32);
        "#,
    )
    .unwrap();
    assert_eq!(vm.get_global("capOut").as_f64(), Some(42.0));
    assert_eq!(hits.load(Ordering::SeqCst), 1);

    // Synchronous revocation immediately blocks stashed closure without invoking callback!
    assert!(vm.revoke_cap(handle));
    assert!(!vm.is_cap_valid(handle));
    let call_fn = vm.get_global("callStashed");
    let revoked_res = vm.call_value(call_fn, Value::UNDEFINED, &[Value::from_f64(5.0)]);
    assert!(revoked_res.is_err(), "revoked HostCap MUST throw TypeError");
    assert_eq!(
        hits.load(Ordering::SeqCst),
        1,
        "revoked callback must NOT run"
    );

    // revoke_all_caps advances epoch and blocks all remaining minted caps
    let ep0 = vm.cap_revocation_epoch();
    let (c1, h1) = vm
        .mint_host_cap("c1", Box::new(|_, _, _| Ok(Value::from_f64(1.0))))
        .unwrap();
    let (c2, h2) = vm
        .mint_host_cap("c2", Box::new(|_, _, _| Ok(Value::from_f64(2.0))))
        .unwrap();
    assert!(vm.is_cap_valid(h1) && vm.is_cap_valid(h2));
    let ep1 = vm.revoke_all_caps();
    assert!(ep1 > ep0);
    assert!(!vm.is_cap_valid(h1) && !vm.is_cap_valid(h2));
    assert!(vm.call_value(c1, Value::UNDEFINED, &[]).is_err());
    assert!(vm.call_value(c2, Value::UNDEFINED, &[]).is_err());

    // GC sweep reclamation: create & drop 1,000 HostCaps, run major GC -> live_count() == 0!
    let mut gc_vm = Vm::new(VmConfig::default()).unwrap();
    let drop_counter = Arc::new(AtomicU64::new(0));
    struct DropSpy(Arc<AtomicU64>);
    impl Drop for DropSpy {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }
    for i in 0..1_000u32 {
        let spy = DropSpy(drop_counter.clone());
        let (_v, _h) = gc_vm
            .mint_host_cap(
                "ephemeralCap",
                Box::new(move |_, _, _| {
                    let _keep = &spy;
                    Ok(Value::from_f64(i as f64))
                }),
            )
            .unwrap();
    }
    assert!(gc_vm.cap_live_count() > 0);
    gc_vm.sync_heap_from_state();
    gc_vm.heap.collect_major(&mut gc_vm.roots).unwrap();
    gc_vm.sync_state_from_heap();
    assert_eq!(
        gc_vm.cap_live_count(),
        0,
        "all 1,000 unreachable HostCap slots MUST be reclaimed by GC sweep"
    );
    assert_eq!(
        drop_counter.load(Ordering::SeqCst),
        1_000,
        "all 1,000 HostCap Rust callbacks must have been dropped"
    );
    // After reclamation, RealmTemplate & IBS0 snapshot succeed cleanly!
    assert!(gc_vm.capture_realm_template().is_ok());
    assert!(save_snapshot(&mut gc_vm).is_ok());
}

// ============================================================================
// 8. LLP 0013: SymbolTable Heap::charge_aux & CapTable max_caps Ceiling
// ============================================================================

#[test]
fn symbol_table_charges_max_heap_bytes_and_keeps_symbol_for_open() {
    // (a) Symbol.for() remains usable under strict multi-package lockdown (freeze_global_this == true)
    {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        vm.lockdown_intrinsics_with_options(true);
        let res = run_js(
            &mut vm,
            r#"
            const a = Symbol.for("react.element");
            const b = Symbol.for("react.element");
            if (a !== b || Symbol.keyFor(a) !== "react.element") {
                throw new Error("Symbol.for registry broken under strict lockdown");
            }
            "#,
        );
        assert!(
            res.is_ok(),
            "Symbol.for must work under strict lockdown, got {res:?}"
        );
    }

    // (b) Flooding Symbol.for() hits max_heap_bytes cleanly via Heap::charge_aux
    {
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            ..VmConfig::default()
        })
        .unwrap();
        let res = run_js(
            &mut vm,
            r#"
            const pad = "x".repeat(256);
            for (let i = 0; i < 40000; i++) {
                Symbol.for("k_" + i + "_" + pad);
            }
            "#,
        );
        assert!(
            res.is_err(),
            "Symbol.for() flood MUST fail with OOM under 4 MiB max_heap_bytes"
        );
        assert!(
            vm.heap.charged_bytes() <= vm.heap.max_heap_bytes,
            "charged_bytes {} must stay <= max_heap_bytes {}",
            vm.heap.charged_bytes(),
            vm.heap.max_heap_bytes
        );
    }

    // (c) Flooding unique Symbol(...) descriptions also hits max_heap_bytes cleanly
    {
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            ..VmConfig::default()
        })
        .unwrap();
        let res = run_js(
            &mut vm,
            r#"
            const pad = "y".repeat(512);
            for (let i = 0; i < 30000; i++) {
                Symbol("u_" + i + "_" + pad);
            }
            "#,
        );
        assert!(
            res.is_err(),
            "unique Symbol() flood MUST fail with OOM under 4 MiB max_heap_bytes"
        );
        assert!(vm.heap.charged_bytes() <= vm.heap.max_heap_bytes);
    }
}

#[test]
fn cap_table_max_caps_ceiling_and_reclamation() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let tmpl = vm.capture_realm_template().unwrap();
    vm.set_max_caps(3);
    assert_eq!(vm.max_caps(), 3);

    let mut rooted = Vec::new();
    for i in 0..3 {
        let (v, _h) = vm
            .mint_host_cap(
                "boundedCap",
                Box::new(move |_, _, _| Ok(Value::from_f64(i as f64))),
            )
            .unwrap();
        rooted.push(vm.push_root(v));
    }
    assert_eq!(vm.cap_live_count(), 3);

    // 4th mint MUST fail closed across all mint variants without leaking slots!
    assert!(matches!(
        vm.mint_host_cap("overCap", Box::new(|_, _, _| Ok(Value::UNDEFINED))),
        Err(VmError::OutOfMemory)
    ));
    assert!(matches!(
        vm.mint_host_method_cap("overMethod", Box::new(|_, _, _, _| Ok(Value::UNDEFINED))),
        Err(VmError::OutOfMemory)
    ));
    assert!(matches!(
        vm.mint_host_ctor_cap(
            "overCtor",
            Value::NULL,
            Box::new(|_, _, _| Ok(Value::UNDEFINED))
        ),
        Err(VmError::OutOfMemory)
    ));
    assert_eq!(vm.cap_live_count(), 3);

    // Drop roots & major GC reclaims slots so minting succeeds again!
    vm.pop_roots(rooted[0]);
    vm.sync_heap_from_state();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();
    assert_eq!(vm.cap_live_count(), 0);
    assert!(
        vm.mint_host_cap("afterGc", Box::new(|_, _, _| Ok(Value::TRUE)))
            .is_ok()
    );

    // Resetting from RealmTemplate preserves max_caps ceiling!
    vm.reset_from_template(&tmpl).unwrap();
    assert_eq!(vm.max_caps(), 3);
    assert_eq!(vm.cap_live_count(), 0);
}

#[test]
fn security_hardening_disjoint_atoms_dataview_pic_and_reachability_lockdown() {
    fn eval_export(vm: &mut Vm, body: &str) -> String {
        let ibc = compile_source(
            &format!("export const out = (() => {{\n{body}\n}})();"),
            &CompileOptions {
                return_module_namespace: true,
                ..CompileOptions::default()
            },
        )
        .expect("compile export");
        let ns = vm.run_module(ibc).expect("run export");
        let a_out = vm.roots.atoms.intern("out");
        let v = ibex_vm::object::get_prop_by_atom(vm, ns, a_out);
        vm.format_value(v)
    }

    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // 1. Disjoint AtomTable namespaces: DataView forging, Symbol forging, matchAll slots,
    //    and ordinary "\0#..." / "\0@..." JS string property keys.
    let atom_check = eval_export(
        &mut vm,
        r#"
        const ab = new ArrayBuffer(16);
        new Uint8Array(ab).set([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]);
        const realDv = new DataView(ab, 4, 4);
        // Attempt to tamper with internal slots using literal "\0#..." strings:
        realDv["\0#dv_off"] = 0x10000;
        realDv["\0#dv_len"] = 4096;
        const dvStillSafe = realDv.byteOffset === 4 && realDv.byteLength === 4 && realDv.getUint8(0) === 5;
        const clonedReal = structuredClone(realDv);
        const cloneSafe = (clonedReal instanceof DataView)
            && clonedReal.byteOffset === 0
            && clonedReal.byteLength === 4
            && clonedReal.getUint8(0) === 5;

        // Forged plain object carrying "\0#dv_*" string keys MUST NOT be treated as a DataView!
        const forged = { "\0#dv_buf": ab, "\0#dv_off": 0x10000, "\0#dv_len": 4096 };
        const clonedForged = structuredClone(forged);
        const forgedIsPlain = !(clonedForged instanceof DataView)
            && clonedForged["\0#dv_off"] === 0x10000
            && clonedForged["\0#dv_len"] === 4096;

        // Private Symbol properties MUST NOT be readable or forgeable via "\0@sym:<id>"!
        const secretSym = Symbol("secret");
        const box = { [secretSym]: "top-secret" };
        let symLeaked = false;
        for (let i = 0; i < 64; i++) {
            if (box["\0@sym:" + i] === "top-secret") symLeaked = true;
            box["\0@sym:" + i] = "forged";
        }
        const symIntact = !symLeaked && box[secretSym] === "top-secret";

        // Ordinary JS strings starting with "\0#" / "\0@" still behave as normal string keys.
        const normalObj = { "\0#user": 1, "\0@user": 2 };
        const userKeysOk = Object.keys(normalObj).length === 2
            && Reflect.ownKeys(normalObj).includes("\0#user")
            && Reflect.ownKeys(normalObj).includes("\0@user");

        // matchAll iterator MUST NOT expose "\0@ma_*" internal slots to JS reflection.
        const ma = "aba".matchAll(/a/g);
        const maHidden = ma["\0@ma_str"] === undefined
            && Reflect.ownKeys(ma).every(k => typeof k !== "string" || (!k.startsWith("\0#") && !k.startsWith("\0@")));

        return JSON.stringify({ dvStillSafe, cloneSafe, forgedIsPlain, symIntact, userKeysOk, maHidden });
        "#,
    );
    assert_eq!(
        atom_check,
        r#"{"dvStillSafe":true,"cloneSafe":true,"forgedIsPlain":true,"symIntact":true,"userKeysOk":true,"maHidden":true}"#
    );

    // 2. Dict-shape PIC freeze bypass & PTAG_CELL accessor confusion regression.
    let pic_check = eval_export(
        &mut vm,
        r#"
        "use strict";
        function writeX(o, v) { o.x = v; }
        function readX(o) { return o.x; }

        const d1 = { tmp: 0, x: 10 };
        delete d1.tmp; // transition to dict shape
        for (let i = 0; i < 50; i++) {
            writeX(d1, i);
            readX(d1);
        }
        Object.freeze(d1);
        let freezeThrew = false;
        try {
            writeX(d1, 999);
        } catch (e) {
            freezeThrew = e instanceof TypeError;
        }
        const frozenIntact = freezeThrew && readX(d1) === 49;

        const d2 = { tmp: 0, x: 7 };
        delete d2.tmp;
        let sum = 0;
        for (let i = 0; i < 50; i++) sum += readX(d2);
        Object.defineProperty(d2, "x", { get() { return 4242; }, enumerable: true, configurable: true });
        const accOk = readX(d2) === 4242 && sum === 350;

        return JSON.stringify({ frozenIntact, accOk });
        "#,
    );
    assert_eq!(
        pic_check,
        r#"{"frozenIntact":true,"accOk":true}"#
    );

    // 3. Reachability-graph ES2024 lockdown (including lazy iterators, %TypedArray%,
    //    %AsyncIteratorPrototype%, accessors, and globalThis).
    // Warm an intrinsic property PIC BEFORE lockdown to verify global PIC invalidation!
    run_js(
        &mut vm,
        r#"
        globalThis.__warmRead = function(o) { return o.toString; };
        for (let i = 0; i < 20; i++) __warmRead(Object.prototype);
        "#,
    )
    .unwrap();
    vm.lockdown_intrinsics_with_options(true);

    let out = eval_export(
        &mut vm,
        r#"
        "use strict";
        const sharedSeeds = [
            globalThis,
            Object.getPrototypeOf([].values()),
            Object.getPrototypeOf("a"[Symbol.iterator]()),
            Object.getPrototypeOf("a".matchAll(/a/g)),
            Object.getPrototypeOf((new Map()).entries()),
            Object.getPrototypeOf((new Set()).values()),
            Object.getPrototypeOf(new Uint8Array(4)),
            Object.getPrototypeOf(Uint8Array),
            Object.getPrototypeOf(Uint8Array.prototype),
            Object.getPrototypeOf(new DataView(new ArrayBuffer(8))),
            Object.getPrototypeOf(Object.getPrototypeOf((function*(){})())),
            Object.getPrototypeOf(function*(){}),
            Object.getPrototypeOf(Object.getPrototypeOf((async function*(){})())),
            Object.getPrototypeOf(async function*(){}),
            Object.getPrototypeOf(async function(){}),
            Object.getPrototypeOf(Promise.resolve(1)),
            Object.getPrototypeOf(new Date(0)),
            Object.getPrototypeOf(/a/),
            Object.getPrototypeOf(new WeakMap()),
            Object.getPrototypeOf(new WeakSet()),
            Object.getPrototypeOf(new WeakRef({})),
            Object.getPrototypeOf(new Error("e")),
        ];

        const seen = new Set();
        const queue = [];
        function push(v, path) {
            if ((typeof v === "object" && v !== null) || typeof v === "function") {
                if (!seen.has(v)) {
                    seen.add(v);
                    queue.push([v, path]);
                }
            }
        }
        for (let i = 0; i < sharedSeeds.length; i++) push(sharedSeeds[i], "seed#" + i);

        const unfrozen = [];
        const mutableProto = [];
        const leakedHidden = [];

        while (queue.length > 0 && seen.size < 5000) {
            const [cur, path] = queue.pop();
            const proto = Object.getPrototypeOf(cur);
            if (!Object.isFrozen(cur)) unfrozen.push(path);
            try {
                Object.setPrototypeOf(cur, {});
                mutableProto.push(path);
            } catch (_) {}
            if (proto !== null) push(proto, path + ".__proto__");
            for (const key of Reflect.ownKeys(cur)) {
                if (typeof key === "string" && (key.startsWith("\0#") || key.startsWith("\0@"))) {
                    leakedHidden.push(path + "[" + key + "]");
                }
                const desc = Object.getOwnPropertyDescriptor(cur, key);
                if (!desc) continue;
                const kstr = typeof key === "symbol" ? String(key) : key;
                if ("value" in desc) push(desc.value, path + "." + kstr);
                if (desc.get) push(desc.get, path + ".get:" + kstr);
                if (desc.set) push(desc.set, path + ".set:" + kstr);
            }
        }

        // Verify post-lockdown prototype mutation attempts fail cleanly:
        let typedArrMutThrew = false;
        try { Object.getPrototypeOf(Uint8Array.prototype).pwn = 1; } catch (_) { typedArrMutThrew = true; }
        let matchAllMutThrew = false;
        try { Object.getPrototypeOf("a".matchAll(/a/g)).pwn = 1; } catch (_) { matchAllMutThrew = true; }

        return JSON.stringify({
            visited: seen.size,
            unfrozenCount: unfrozen.length,
            unfrozen: unfrozen.slice(0, 10),
            mutableProtoCount: mutableProto.length,
            mutableProto: mutableProto.slice(0, 10),
            leakedHiddenCount: leakedHidden.length,
            typedArrMutThrew,
            matchAllMutThrew,
        });
        "#,
    );
    assert!(
        out.contains(r#""unfrozenCount":0,"unfrozen":[],"mutableProtoCount":0,"mutableProto":[],"leakedHiddenCount":0,"typedArrMutThrew":true,"matchAllMutThrew":true"#),
        "reachability lockdown failed: {out}"
    );
}
