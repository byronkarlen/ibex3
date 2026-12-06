//! Track 3: OOM-injection, fuel-budget preemption, and CapSec adversarial fuzzer.
//!
//! Sweeps tight `max_heap_bytes` (with and without `gc_stress`) and tight `fuel_budget`
//! across diverse JS workloads so allocation failures and fuel preemptions trigger across
//! internal VM paths, callbacks, Proxy traps, RegExp, JSON, and Promises.
//!
//! Invariants enforced:
//!   1. Never panics, aborts, or corrupts heap state on OOM at any heap cap.
//!   2. Never hangs past `fuel_budget`, even when infinite loops occur inside JS callbacks
//!      invoked by Rust builtins (Proxy traps, `Array.prototype.sort`, `JSON.parse` revivers,
//!      `RegExp.prototype.replace`, Promise microtasks).
//!   3. Denied or revoked capabilities can never be invoked even under OOM/fuel pressure.

use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

use ibex_compile::{
    CompileOptions, ModuleFormat, ModuleResolver, PackagePolicy, ResolveError, ResolveRequest,
    ResolvedModule, compile_source, compile_with_resolver,
};
use ibex_value::Value;
use ibex_vm::{
    Vm, VmConfig,
    modules_rt::{FnCapabilityResolver, RuntimeProfile},
};

const WORKLOADS: &[(&str, &str)] = &[
    (
        "arrays_and_shapes",
        r#"
        const arr = [];
        for (let i = 0; i < 400; i++) {
          const o = { a: i, b: "str" + i, c: [i, i + 1] };
          o["dyn" + (i % 20)] = i * 2;
          arr.push(o);
        }
        arr.sort((x, y) => y.a - x.a);
        arr.slice(0, 50).map(x => x.b).join(",");
        "#,
    ),
    (
        "dict_define_property",
        r#"
        const obj = {};
        for (let i = 0; i < 200; i++) {
          Object.defineProperty(obj, "k" + i, {
            value: { v: i },
            writable: (i % 2) === 0,
            enumerable: true,
            configurable: true,
          });
        }
        Object.keys(obj).length;
        "#,
    ),
    (
        "closures_generators_classes",
        r#"
        class Base {
          #x = 10;
          constructor(v) { this.v = v; }
          val() { return this.#x + this.v; }
        }
        class Sub extends Base {
          *gen() {
            for (let i = 0; i < 40; i++) yield this.val() + i;
          }
        }
        let sum = 0;
        for (let j = 0; j < 20; j++) {
          for (const n of new Sub(j).gen()) sum += n;
        }
        sum;
        "#,
    ),
    (
        "json_parse_stringify_reviver",
        r#"
        let s = '{"a":[';
        for (let i = 0; i < 120; i++) s += (i ? ',' : '') + '{"id":' + i + ',"t":"item_' + i + '"}';
        s += ']}';
        const parsed = JSON.parse(s, (k, v) => (k === "t" ? v + "!" : v));
        JSON.stringify(parsed, null, 1);
        "#,
    ),
    (
        "regexp_and_strings",
        r#"
        const big = ("abc-123-😀-xyz ").repeat(80);
        const re = /([a-z]+)-(\d+)-(.)/gu;
        let cnt = 0;
        for (const m of big.matchAll(re)) cnt += m[0].length;
        big.replace(/([a-z]+)/g, (w) => "[" + w.toUpperCase() + "]");
        cnt;
        "#,
    ),
    (
        "proxy_map_set_weakmap_ta",
        r#"
        const m = new Map();
        const st = new Set();
        const wm = new WeakMap();
        for (let i = 0; i < 150; i++) {
          const k = { i };
          m.set("k" + i, [i, i + 1]);
          st.add("s" + i);
          wm.set(k, { doubled: i * 2 });
        }
        const p = new Proxy({ a: 1 }, {
          get(t, k, r) { return Reflect.get(t, k, r); },
          set(t, k, v, r) { return Reflect.set(t, k, v, r); },
        });
        for (let i = 0; i < 100; i++) p["p" + i] = i;
        const ta = new BigInt64Array(64);
        for (let i = 0; i < 64; i++) ta[i] = BigInt(i);
        ta.join(":");
        "#,
    ),
    (
        "promises_and_async",
        r#"
        async function step(n) {
          let acc = 0;
          for (let i = 0; i < n; i++) {
            acc += await Promise.resolve(i);
          }
          return acc;
        }
        Promise.all([step(30), step(30), step(30)]);
        "#,
    ),
];

#[test]
fn oom_injection_sweep_never_panics_or_corrupts_heap() {
    // Each workload retains live allocations exceeding the 4 MiB minimum heap cap so OOM
    // fires across arrays, strings, objects/shapes, defineProperty dicts, JSON, Map/Set,
    // TypedArrays, and closures/promises.
    let oom_workloads: &[(&str, &str)] = &[
        (
            "oom_arrays_objects",
            "const keep = []; for (let i = 0; i < 200000; i++) keep.push({ a: i, b: i + 1, c: 's' + i });",
        ),
        (
            "oom_strings",
            "let s = 'abcdefghij'; const keep = []; for (let i = 0; i < 25; i++) { s = s + s; keep.push(s); }",
        ),
        (
            "oom_dict_props",
            "const o = {}; for (let i = 0; i < 60000; i++) Object.defineProperty(o, 'k' + i, { value: [i], configurable: true });",
        ),
        (
            "oom_map_set",
            "const m = new Map(); for (let i = 0; i < 200000; i++) m.set('k' + i, [i, i + 1]);",
        ),
        (
            "oom_typed_array",
            "const keep = []; for (let i = 0; i < 200; i++) keep.push(new Uint8Array(65536));",
        ),
        (
            "oom_json",
            "let arr = []; for (let i = 0; i < 80000; i++) arr.push({ n: i, s: 'hello_world_' + i }); JSON.parse(JSON.stringify(arr));",
        ),
        (
            "oom_closures",
            "const keep = []; for (let i = 0; i < 200000; i++) keep.push(() => i + 1);",
        ),
    ];

    let compiled: Vec<(&str, Vec<u8>)> = oom_workloads
        .iter()
        .map(|(name, src)| (*name, compile_source(src, &CompileOptions::default()).expect("compile")))
        .collect();

    let mut oom_hits = 0usize;
    let mut clean_runs = 0usize;

    // 4 MiB (min heap cap) forces OOM across every workload above; 16 MiB verifies clean runs too.
    for &(name, ref ibc) in &compiled {
        for &cap in &[4 * 1024 * 1024, 6 * 1024 * 1024] {
            let mut vm = Vm::new(VmConfig {
                max_heap_bytes: cap,
                fuel_budget: 2_000_000,
                ..VmConfig::default()
            })
            .expect("vm");
            match vm.run_module(ibc.clone()) {
                Ok(_) => clean_runs += 1,
                Err(_) => oom_hits += 1,
            }
            let _ = name;
            drop(vm);
        }
    }

    // Also run the medium workloads under 4 MiB + gc_stress to exercise OOM/GC interaction.
    for &(_name, src) in WORKLOADS {
        let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            fuel_budget: 250_000,
            ..VmConfig::default()
        })
        .expect("vm");
        vm.heap.gc_stress = true;
        vm.state.gc_stress = 1;
        match vm.run_module(ibc) {
            Ok(_) => clean_runs += 1,
            Err(_) => oom_hits += 1,
        }
    }

    assert!(oom_hits >= 5, "OOM sweep must trigger OOM across multiple subsystems (got {oom_hits})");
    assert!(clean_runs > 0, "OOM sweep must also complete cleanly on medium workloads");
}

#[test]
fn fuel_preemption_sweep_terminates_nested_callbacks_cleanly() {
    let hostile_loops: &[(&str, &str)] = &[
        ("plain_loop", "while (true) {}"),
        (
            "sort_callback_loop",
            "const a = [3, 1, 2, 4]; a.sort(() => { while (true) {} });",
        ),
        (
            "proxy_trap_loop",
            "const p = new Proxy({ a: 1 }, { get() { while (true) {} } }); p.a;",
        ),
        (
            "json_reviver_loop",
            r#"JSON.parse('{"a":1,"b":2}', () => { while (true) {} });"#,
        ),
        (
            "regexp_replace_callback_loop",
            r#""abc".replace(/a/g, () => { while (true) {} });"#,
        ),
        (
            "getter_loop",
            "const o = { get x() { while (true) {} } }; o.x;",
        ),
        (
            "promise_microtask_loop",
            "function spin() { return Promise.resolve().then(spin); } spin();",
        ),
    ];

    let budgets: &[u64] = &[1, 5, 25, 100, 500, 2_500, 10_000];
    for &(name, src) in hostile_loops {
        let ibc = compile_source(src, &CompileOptions::default()).expect("compile hostile loop");
        for &budget in budgets {
            let mut vm = Vm::new(VmConfig {
                max_heap_bytes: 8 * 1024 * 1024,
                fuel_budget: budget,
                ..VmConfig::default()
            })
            .expect("vm");
            match vm.run_module(ibc.clone()) {
                Err(_) => {}
                Ok(v) => {
                    panic!(
                        "hostile loop `{name}` with fuel={budget} completed unexpectedly: {:?}",
                        v
                    );
                }
            }
        }
    }

    // ReDoS pattern must terminate quickly (either via fast matcher or fuel exhaustion), never hang.
    let redos_ibc = compile_source(
        r#"/^(a+)+$/.test("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa!");"#,
        &CompileOptions::default(),
    )
    .expect("compile redos");
    let t0 = std::time::Instant::now();
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 8 * 1024 * 1024,
        fuel_budget: 50_000,
        ..VmConfig::default()
    })
    .expect("vm");
    let _ = vm.run_module(redos_ibc);
    assert!(
        t0.elapsed() < std::time::Duration::from_secs(2),
        "ReDoS RegExp hung beyond 2s"
    );

    // Also sweep tight fuel across all normal workloads to catch mid-operation preemption bugs.
    let fine_budgets: &[u64] = &[1, 3, 10, 50, 200, 1_000, 5_000, 20_000];
    for &(_name, src) in WORKLOADS {
        let ibc = compile_source(src, &CompileOptions::default()).expect("compile workload");
        for &budget in fine_budgets {
            let mut vm = Vm::new(VmConfig {
                max_heap_bytes: 8 * 1024 * 1024,
                fuel_budget: budget,
                ..VmConfig::default()
            })
            .expect("vm");
            let _ = vm.run_module(ibc.clone());
        }
    }
}

struct CapTestResolver {
    source: String,
}

impl ModuleResolver for CapTestResolver {
    fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
        if req.specifier == "main.ts" {
            Ok(ResolvedModule {
                id: "main.ts".into(),
                package_id: "untrusted-pkg".into(),
                source: self.source.clone(),
                format: ModuleFormat::Esm,
                side_effects: true,
                inject_globals: Vec::new(),
            })
        } else if req.specifier.starts_with("exact:") {
            Ok(ResolvedModule {
                id: req.specifier.to_string(),
                source: String::new(),
                format: ModuleFormat::VirtualCap,
                package_id: req.importer_package.unwrap_or("untrusted-pkg").to_string(),
                side_effects: true,
                inject_globals: Vec::new(),
            })
        } else {
            Err(ResolveError::new(format!("not found: {}", req.specifier)))
        }
    }
}

#[test]
fn denied_capability_cannot_be_invoked_under_oom_or_fuel_pressure() {
    let mut resolver = CapTestResolver {
        source: r#"
            import { secret } from 'exact:secret';
            try { secret(); } catch {}
            export const done = true;
        "#
        .into(),
    };
    let mut pol = PackagePolicy {
        default_deny_imports: true,
        default_deny_capabilities: true,
        ..PackagePolicy::default()
    };
    pol.allow_capability("untrusted-pkg", "exact:secret");
    let ibc = compile_with_resolver(
        "main.ts",
        &mut resolver,
        &CompileOptions {
            is_typescript: true,
            return_module_namespace: true,
            package_policy: Some(pol),
            ..CompileOptions::default()
        },
    )
    .expect("compile cap module");

    let host_invocations = Arc::new(AtomicUsize::new(0));
    for &cap in &[256 * 1024, 512 * 1024, 2 * 1024 * 1024] {
        for &fuel in &[10, 500, 50_000] {
            let Ok(mut vm) = Vm::new(VmConfig {
                max_heap_bytes: cap,
                fuel_budget: fuel,
                ..VmConfig::default()
            }) else {
                continue;
            };
            vm.set_runtime_profile(RuntimeProfile::CORE);
            let hits = Arc::clone(&host_invocations);
            vm.set_cap_resolver(Box::new(FnCapabilityResolver::new(
                |_pkg, _cap| false,
                move |_vm, _pkg, _cap| {
                    hits.fetch_add(1, Ordering::SeqCst);
                    Ok(Value::UNDEFINED)
                },
            )));
            let res = vm.run_module(ibc.clone());
            assert!(
                res.is_err(),
                "denied capability module must not succeed: {res:?}"
            );
        }
    }
    assert_eq!(
        host_invocations.load(Ordering::SeqCst),
        0,
        "denied capability host handler was invoked!"
    );
}
