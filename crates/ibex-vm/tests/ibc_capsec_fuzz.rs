//! Mutation fuzzer for untrusted `.ibc` bytecode + `CapManifest` verification & execution.
//!
//! Takes real compiled `.ibc` modules (including ones with `CapManifest` + `HostCapResolve`),
//! applies deterministic byte-level mutations (bitflips, truncations, bogus section sizes,
//! spliced/tampered manifest regions, random opcodes), and verifies:
//!   1. `ibex_bc::verify_module_header` + `verify_function` never panic or trigger UB.
//!   2. `Vm::run_module` under tight fuel/heap caps and a deny-all `CapResolver` never panics,
//!      hangs, or invokes an ungranted host capability binder.

use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

use ibex_bc::{verify_function, verify_module_header};
use ibex_compile::{
    CompileOptions, ModuleFormat, ModuleResolver, PackagePolicy, ResolveError, ResolveRequest,
    ResolvedModule, compile_source, compile_with_resolver,
};
use ibex_value::Value;
use ibex_vm::{
    Vm, VmConfig,
    modules_rt::{FnCapabilityResolver, RuntimeProfile},
};

struct XorShift64(u64);

impl XorShift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn usize(&mut self, max: usize) -> usize {
        if max == 0 {
            0
        } else {
            (self.next() as usize) % max
        }
    }
}

struct SingleModResolver {
    source: String,
}

impl ModuleResolver for SingleModResolver {
    fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
        if req.specifier == "main.ts" {
            Ok(ResolvedModule {
                id: "main.ts".into(),
                package_id: "app".into(),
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
                package_id: req.importer_package.unwrap_or("app").to_string(),
                side_effects: true,
                inject_globals: Vec::new(),
            })
        } else {
            Err(ResolveError::new(format!("not found: {}", req.specifier)))
        }
    }
}

fn build_seed_corpus() -> Vec<Vec<u8>> {
    let sources = [
        "const a = [1, 2, 3]; let s = 0; for (let i = 0; i < a.length; i++) s += a[i]; s;",
        "function f(n) { return n <= 1 ? 1 : f(n - 1) + 1; } f(5);",
        "try { throw new TypeError('x'); } catch (e) { e.message.length; } finally { 1; }",
        "class C { #x = 1; get() { return this.#x; } } new C().get();",
        "const o = { a: 1, b: 2 }; Object.keys(o).length;",
    ];
    let mut seeds = Vec::new();
    for src in sources {
        let ibc = compile_source(src, &CompileOptions::default()).expect("compile seed");
        seeds.push(ibc);
    }
    // Also include a CapManifest-bearing module requesting `exact:http` under package "app".
    let mut resolver = SingleModResolver {
        source: "import { fetch } from 'exact:http'; export const k = typeof fetch;".into(),
    };
    let mut pol = PackagePolicy {
        default_deny_imports: true,
        default_deny_capabilities: true,
        ..PackagePolicy::default()
    };
    pol.allow_capability("app", "exact:http");
    let opts = CompileOptions {
        is_typescript: true,
        return_module_namespace: true,
        package_policy: Some(pol),
        ..CompileOptions::default()
    };
    let cap_ibc = compile_with_resolver("main.ts", &mut resolver, &opts).expect("compile cap seed");
    seeds.push(cap_ibc);
    seeds
}

fn mutate(seed: &[u8], rng: &mut XorShift64) -> Vec<u8> {
    let mut buf = seed.to_vec();
    match rng.usize(7) {
        0 => {
            let flips = 1 + rng.usize(6);
            for _ in 0..flips {
                if !buf.is_empty() {
                    let pos = rng.usize(buf.len());
                    buf[pos] ^= 1u8 << rng.usize(8);
                }
            }
        }
        1 => {
            let vals = [0x00u8, 0x01, 0x7F, 0x80, 0xFE, 0xFF];
            let n = 1 + rng.usize(8);
            for _ in 0..n {
                if !buf.is_empty() {
                    let pos = rng.usize(buf.len());
                    buf[pos] = vals[rng.usize(vals.len())];
                }
            }
        }
        2 => {
            if !buf.is_empty() {
                let new_len = rng.usize(buf.len());
                buf.truncate(new_len);
            }
        }
        3 => {
            if buf.len() >= 8 {
                let pos = rng.usize(buf.len() - 4);
                let interesting = [
                    0u32,
                    1,
                    0x7FFF_FFFF,
                    0x8000_0000,
                    0xFFFF_FFFE,
                    0xFFFF_FFFF,
                    buf.len() as u32 + 16,
                ];
                let v = interesting[rng.usize(interesting.len())].to_le_bytes();
                buf[pos..pos + 4].copy_from_slice(&v);
            }
        }
        4 => {
            if buf.len() >= 16 {
                let a = rng.usize(buf.len() - 8);
                let b = rng.usize(buf.len() - 8);
                let len = 1 + rng.usize(8);
                let chunk = buf[a..a + len].to_vec();
                buf[b..b + len].copy_from_slice(&chunk);
            }
        }
        5 => {
            let extra = 1 + rng.usize(32);
            for _ in 0..extra {
                buf.push((rng.next() & 0xFF) as u8);
            }
        }
        _ => {
            if buf.len() >= 12 {
                let tail_start = buf.len().saturating_sub(64);
                for _ in 0..(1 + rng.usize(5)) {
                    let pos = tail_start + rng.usize(buf.len() - tail_start);
                    buf[pos] = (rng.next() & 0xFF) as u8;
                }
            }
        }
    }
    buf
}

fn new_locked_vm(denied_invocations: &Arc<AtomicUsize>) -> Vm {
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 8 * 1024 * 1024,
        lockdown: true,
        ..VmConfig::default()
    })
    .expect("vm init");
    vm.set_runtime_profile(RuntimeProfile::CORE);
    let dc = Arc::clone(denied_invocations);
    vm.set_cap_resolver(Box::new(FnCapabilityResolver::new(
        |_pkg, _cap| false,
        move |_vm, _pkg, _cap| {
            dc.fetch_add(1, Ordering::SeqCst);
            Ok(Value::UNDEFINED)
        },
    )));
    vm
}

#[test]
fn fuzz_ibc_decoder_verifier_and_capsec_load_no_panic_or_bypass() {
    let seeds = build_seed_corpus();
    assert_eq!(seeds.len(), 6, "expected 5 compute + 1 capsec seed");
    let mut rng = XorShift64(0x1BE3_CAFE_F00D_1337);
    let mut accepted_and_ran = 0usize;
    let denied_invocations = Arc::new(AtomicUsize::new(0));
    let mut vm = new_locked_vm(&denied_invocations);

    for _ in 0..4_000 {
        let seed = &seeds[rng.usize(seeds.len())];
        let mutated = mutate(seed, &mut rng);

        if let Ok(view) = verify_module_header(&mutated) {
            let mut all_ok = true;
            for fid in 0..view.header.num_functions {
                if verify_function(&view, fid).is_err() {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                vm.set_fuel_budget(5_000);
                if vm.run_module(mutated).is_ok() {
                    accepted_and_ran += 1;
                }
                if vm.heap.is_poisoned() {
                    vm = new_locked_vm(&denied_invocations);
                }
            }
        }
    }

    assert_eq!(
        denied_invocations.load(Ordering::SeqCst),
        0,
        "mutated .ibc MUST NEVER invoke capability binder under deny-all policy"
    );
    assert!(
        accepted_and_ran > 0,
        "fuzzer should exercise at least some valid mutated modules"
    );
}
