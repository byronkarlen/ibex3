# ibex3

**Small. Fast. Secure.**

**The fastest small JavaScript & TypeScript VM — written in Rust for embedding and agent-built software.**

If you are building a Rust project and want to script it with TypeScript or JavaScript — or share live data between Rust and TS/JS without JSON serialization — `ibex3` is built for that. It ships both a tiny, fast AOT bytecode interpreter and an **optional native AOT compiler (`ibex3c --aot`)** that compiles whole modules or auto-selected hot functions to native machine code (no JIT, iOS-safe), with capability security, deterministic fuel, agent sandboxing, and Lean 4 verification built in from the ground up. *(Pre-1.0: `.ibc` bytecode, `IBS0` snapshots, and crate APIs break freely.)*

---

## Core Highlights

- **Agent-Native:** Built for both AI agents *executing* code and AI agents *building* software:
  - **`ibex-agent` & `ibex3-agent` (Code Mode sandbox):** Stateful `AgentSession` with quiescent `checkpoint`/`rollback`/`fork`, JSON Schema tool registry & live `.d.ts` generator, taint-tracked capability policy, deterministic virtual-time `TurnDriver`, async-event-complete lossless `ReplayBundle`, thread-pinned `VmPool`, and an NDJSON stdio worker.
  - **Fast, inspectable, deterministic turns:** **20–25 µs** isolated `RealmTemplate` resets, native `.ts`/`.tsx` compilation with exact `file:line:col` stack traces, pipeable CLI with `--json` envelopes, `--describe --json` live capability introspection, semantic exit codes (`0..=6`), and relocatable `IBS0` snapshots.
  - **Built for agent-authored codebases:** Clean modular Rust workspace, zero C++/CMake build glue, linked design specs, and diffable capability policies.
- **Capability Security Built In:** Zero ambient authority by default (`eval`, `new Function`, `fs`, `fetch`, `process`, and `node:*` do not exist unless explicitly granted). Natively frozen, override-safe built-in intrinsics (`0%` hot-path overhead), unforgeable `#private` storage, compile-time per-package lexical capability injection with fail-closed `.ibc` `CapManifest` verification, and a generational, GC-reclaimed, synchronously revocable `CapTable` (`RevocationEpoch`) that revokes even stashed closures.
- **Deterministic, Resumable Fuel:** Easily constrain untrusted or agent-generated execution with cross-platform deterministic fuel (`--fuel`, `set_fuel_budget`, `run_module_stepped`, `resume_with_fuel`) that meters backward branches, calls, allocations, `RegExp` steps, and microtasks identically on x86-64 and arm64 — alongside optional wall-clock deadlines (`--timeout-ms`), synchronous host interrupts, and an uncatchable `max_heap_bytes` cap (covering JS heap, external `ArrayBuffer`s, host strings, `SymbolTable`, and atoms) that guest `try/catch` cannot swallow.
- **Selective Native AOT Compilation (`ibex3c --aot`):** Compile whole TS/JS modules — or profile/heuristic-selected hot functions (`--aot-select auto`, bounded by `--aot-text-budget-kb`) — ahead of time to C11 native machine code with exact `--step-fuel` interpreter parity and zero JIT. Reaches JIT-class speed (beating both Node and Bun on app-shaped JS kernels geomean on x86-64) at ~1/50 the binary size while staying 100% iOS-compliant.
- **Verified (with receipts):**
  - **Continuously built Lean 4 semantic oracle ([`formal/IbexFormal/`](./formal/IbexFormal/)):** Machine-checked proofs (`0 sorry`) covering NaN-boxed `Value`/`SmallValue` tag disjointness & `HostCap` unforgeability, bytecode verifier, GC, Shape/PIC, and CapSec, differentially tested against the live VM.
  - **98.91% raw strict ES2024 on upstream `tc39/test262`:** 33,801 / 34,172 passing tests (all 371 remaining edge cases tracked in [`scripts/test262-known-issues.json`](./scripts/test262-known-issues.json) and mapped to open issues), verified under both normal execution and a full **33,801-test `IBEX_GC_STRESS=1` sweep** (moving GC on every allocation).
  - **Continuous sanitizers, parity & fuzzing:** GitHub CI runs Linux x86-64 + macOS arm64 tests, C **ASan + UBSan**, AOT+UBSan, `IBEX_GC_STRESS=1`, differential `--step-fuel 1` AOT == interpreter parity, and a 3-track fuzzing suite covering malformed `.ibc`, `IBS0` snapshots, and CapSec boundaries ([`.github/workflows/ci.yml`](./.github/workflows/ci.yml), [`scripts/verify-async.sh`](./scripts/verify-async.sh)).
  - **Archived Harmonic Aristotle binary audits ([`formal/aristotle/`](./formal/aristotle/README.md)):** Point-in-time x86-64 release-binary code-level audits (pinned to `4aad5cc`) on `ibex-value`, `ibex-bc`, and `ibex-aot` whose refuted counterexamples were fixed and regression-tested on `main`.
- **Zero-Copy Rust ↔ TS/JS Data Sharing (`ibex-seam`):** Pass pre-shaped record batches, refcounted `SharedBytes`, 8-byte-aligned `TypedSlab` tables, single-writer ping-pong `FrameBuffer`s, and generational `OpaqueHandle`s directly across Rust and JS/TS without serializing through JSON (`185–234 µs` for a full 256-row typed turn including `URL` + `TextEncoder`/`TextDecoder`), plus an opt-in `serde` bridge (`features = ["serde"]`).
- **Small, Fast, Zero-JIT, Pay-for-What-You-Use:** Stripped runtime is **1.15–1.60 MiB** on macOS arm64 (**1.61–1.95 MiB** on Linux x86-64) with **3.8–4.3 MiB** cold-boot RSS, 64-bit NaN-boxed registers, 32-bit compressed heap cage, generational copying GC, hidden-class shapes with 4-entry PICs, and a register-pinned C computed-goto dispatch kernel. Optional crates (`ibex-agent`, `ibex-web-core`, `ibex-intl`, `ibex-seam`, `ibex-inspect`, `ibex-native-abi`, `ibex-compile`) link **0 bytes** when omitted.

---

## Great For

- **Embedding JS/TS in Rust applications:** Add plugin systems, user-authored business logic, scripting, or UI/data transforms to any Rust binary with pure `Cargo` dependencies — no multi-megabyte C++/CMake/ICU engine or manual refcounting glue.
- **Sharing rich data between Rust and TypeScript/JavaScript:** When `serde_json` at the host boundary becomes your bottleneck, `ibex-seam` lets Rust and TS share structured records, byte buffers, and typed numeric frames directly without copying or parsing JSON.
- **AI agent code execution & tool sandboxes:** Run agent-generated TypeScript directly with hard fuel budgets, uncatchable memory caps, synchronously revocable host tool capabilities, **20–25 µs** clean realm resets, or full `ibex-agent` checkpoint/rollback/replay sessions.
- **Mobile, desktop, and edge runtimes:** Zero-JIT execution (iOS-compliant), OTA-shippable `.ibc` bytecode, relocatable `IBS0` launch snapshots (`~366–411 µs` boot), and opt-in zero-Rust-glue Swift 6 / Kotlin native module bindings (`ibex-native-abi`). *(Originally created as the JS/TS VM for Exact3 (`expo/exact3`), `ibex3` is built as a standalone general-purpose Rust crate workspace.)*

---

## Why `ibex3` Instead of QuickJS or Hermes?

For Rust hosts and agent-built software, `ibex3` is designed to replace both **QuickJS / QuickJS-ng** and **Hermes** without forcing their usual tradeoffs:

| Capability | `ibex3` | QuickJS / QuickJS-ng | Hermes | V8 / JSC (Node / Bun) |
|---|---|---|---|---|
| **Speed (21-workload geomean vs. Hermes)** | **1.75× faster** interp / **4.0× faster** AOT | 2.15× slower than Hermes (**3.8× slower** than `ibex3`) | 1.00× baseline | 4.8–5.6× faster (JIT) |
| **Runtime binary size (stripped)** | **1.15–1.95 MiB** (`2.19 MiB` PGO) | ~1.37 MiB | ~7.2 MiB | ~59–115 MiB |
| **Cold-boot peak RSS** | **3.8–4.3 MiB** | ~3.4 MiB | ~9.5 MiB | ~28–44 MiB |
| **Works on iOS (zero JIT)** | Yes (interp + native AOT) | Yes | Yes | No (JITless loses perf) |
| **First-class TypeScript & JSX** | Yes (Oxc AOT compiler, exact `.ts` traces) | No | Partial / Flow-oriented | Bun yes / Node strip-only |
| **Rust embedding & zero-copy data seam** | Native Rust crates + `ibex-seam` | C API / wrapper crate, no seam | C++ / JSI / CMake + ICU | Heavy C++ bindings |
| **Built-in capability security (`CapTable` + lockdown)** | Yes (0% hot-path overhead) | No | No | No |
| **Deterministic resumable fuel & replay** | Yes (cross-platform pause/resume + `ReplayBundle`) | No (interrupt callback only) | No | No |
| **Formal verification (Lean 4)** | Yes (`0 sorry` oracle + Aristotle audits) | No | No | No |
| **Production battle-testing** | Pre-1.0 (young; pair w/ OS sandbox) | Mature (years in prod) | Mature (Meta / React Native) | Mature |

In short: compared to **QuickJS**, `ibex3` is **3.8× faster overall (4.5× on app-shaped kernels, up to 11× on allocations)** while adding native TypeScript, selective native AOT, capability security, deterministic fuel, and zero-copy Rust data sharing at a comparable ~1.2–1.9 MiB footprint. Compared to **Hermes**, `ibex3` sweeps **21/21 workloads (1.75× faster interpreter, 4.0× faster with selective AOT)** at **~1/4 the binary size** and **less than half the RSS**, with zero C++/JSI/CMake build friction.

---

## Benchmarks

### Linux x86-64 — 7-Engine Comparison (committed [`bench/results-7engine-zen5-pgo.json`](./bench/results-7engine-zen5-pgo.json))

AMD Ryzen AI 9 HX 370 (Zen 5, idle, CPU 2, 5 samples), `ibex3` built with Clang 21.1.8 + Rust PGO. Relative execution time normalized to `hermes = 1.00×` (lower is faster):

| Metric | `ibex3` (PGO interp) | `ibex3-aot` | `quickjs-ng` | `hermes` | `bun` | `bun-aot` | `node` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Binary size (stripped)** | **2.19 MiB** (`1.61 MiB` size / `1.95 MiB` std) | **1.85–2.06 MiB/prog†** | 1.37 MiB | 7.23 MiB | 95.86 MiB | 95.86 MiB | 114.61 MiB |
| **`boot-empty` peak RSS** | **4.3 MiB** | **3.8 MiB** | 3.4 MiB | 9.5 MiB | 30.7 MiB | 26.1 MiB | 42.1 MiB |
| **Boot (3)** | **0.79×** | 0.96× | 0.90× | 1.00× | 1.46× | 1.57× | 3.36× |
| **App-shaped `J` kernels (8)** | **0.43×** | **0.13×** | 1.95× | 1.00× | 0.25× | 0.25× | 0.14× |
| **Microbenchmarks (10)** | **0.65×** | **0.28×** | 3.00× | 1.00× | 0.10× | 0.10× | 0.09× |
| **All 21 geomean** | **0.57×** | **0.25×** | 2.15× | 1.00× | 0.21× | 0.21× | 0.18× |
| **Head-to-head wins vs. Hermes** | **21 / 21** | **21 / 21** | 2 / 21 | — | 18 / 21 | 18 / 21 | 18 / 21 |

*† `ibex3-aot` emits standalone per-program native executables linking `libibex_aot_rt.a` (`1.85–2.06 MiB` per workload), not a shared runtime binary. Standard Linux x86-64 `ibex3` sizes: `1.61 MiB` (`--profile release-size`), `1.95 MiB` (`--release`), `2.19 MiB` (`./scripts/build-pgo.sh`, used in the column above).*

### macOS arm64 (Apple M5 Ultra) & Android arm64 (Pixel 5)

- **Apple M5 Ultra** (committed [`bench/results-m5ultra-pgo.json`](./bench/results-m5ultra-pgo.json), Apple Clang 21 + Rust PGO, 5 samples):
  - Stripped binary: **`1.15 MiB`** (`release-size`) · **`1.60 MiB`** (`release`) · **`1.81 MiB`** (PGO) vs. Bun `59.02 MiB`.
  - Cold boot (`boot-empty`): **`6.99 ms` / `3.8 MiB` RSS** vs. Node `39.03 ms` (`43.6 MiB`) and Bun `55.01 ms` (`28.1 MiB`).
  - `ibex3-aot` on the 8 `J` kernels: **`1.11×` Node / `1.06×` Bun** (winning 9/21 workloads vs. Node and 7/21 vs. Bun, including `j7-u8-16m` at **`1.24 ms`** vs. Bun `5.15 ms` and Node `7.06 ms`).
- **Android arm64** (Pixel 5, Kryo 475 Prime — committed [`bench/results-android-pixel5.json`](./bench/results-android-pixel5.json), 5 samples): `ibex3` ran **2.15× faster overall** (`0.47×`), **2.99× faster** on the 8 `J` kernels (`0.33×`), and **1.63× faster** on cold boot (`0.61×`) with **3.6 MiB** peak RSS vs. 5.5 MiB for the lean arm64 bytecode baseline.
- **Seam & isolation latency** (`cargo test --release -p ibex-seam --test exact3_fullstack_e2e -- --nocapture`):
  - Pooled zero-`mmap` `RealmTemplate` reset: **`20 µs`** (M5 Ultra) / **`25 µs`** (Zen 5).
  - `IBS0` launch snapshot cold boot (`133 KiB` snapshot): **`411 µs`** (M5 Ultra) / **`366 µs`** (Zen 5).
  - 256-row zero-copy `ibex-seam` turn (incl. `URL` + `TextEncoder`/`TextDecoder`): **`234 µs`** (M5 Ultra) / **`185 µs`** (Zen 5).

*Notes:* The 8 `J` workloads in [`bench/workloads.mjs`](./bench/workloads.mjs) are compact application-shaped JS kernels (10–40 lines each, 1–2 warmup iterations), not full npm applications. Both `ibex3` and `ibex3-aot` trail full JIT runtimes (Bun/Node) on numeric microbenchmarks and long-running JIT-warmed compute; `ibex3-aot` beats both Bun and Node on the 8 `J` kernels geomean on Zen 5 (`0.13×` vs. `0.14×` Node / `0.25×` Bun). Reproduce locally with `node bench/run.mjs --engines ibex3,ibex3-aot,node` (set `QJS_BIN`, `HERMES_BIN`/`HERMESC_BIN`, or `BUN_BIN` as available), or build the PGO binary with `./scripts/build-pgo.sh`.

---

## Try It in 30 Seconds

### 1. CLI (Bytecode + Deterministic Fuel, or Selective Native AOT)

```bash
# Build the compiler (ibex3c) and minimal runtime (ibex3)
cargo build --release -p ibex-compiler-cli -p ibex-cli

# Write TypeScript, compile to verified .ibc bytecode, and run with memory + fuel caps
cat <<'EOF' > /tmp/hello.ts
const greet = (name: string): string => `hello, ${name}!`;
console.log(greet("ibex3"));
EOF

./target/release/ibex3c /tmp/hello.ts -o /tmp/hello.ibc
./target/release/ibex3 --max-heap-mb 32 --fuel 100000 --print-fuel /tmp/hello.ibc
# stdout: hello, ibex3!
# stderr: fuel_spent=1

# Or compile hot functions / whole modules straight to a native executable (zero JIT):
cargo build --release -p ibex-aot-rt
./target/release/ibex3c --aot --aot-select auto /tmp/hello.ts -o /tmp/hello-aot
/tmp/hello-aot
```

There is also an optional interactive TS/JS/TSX REPL (`cargo run --release -p ibex-repl`) supporting top-level `await`, ESM imports, `Ctrl-C` synchronous interruption, `.profile`, `.heap`, and `.snapshot`.

### 2. Embedding in Rust (Capability Security + Resumable Fuel + ~25 µs Resets)

Keep your production binary tiny by compiling `.ts`/`.js` to `.ibc` at build time (via `ibex3c` or a build script pinned to the **exact same `ibex3` git revision**) and linking only `ibex-vm` + `ibex-value` (plus `ibex-seam` if sharing structured data):

```toml
# Runtime Cargo.toml — links 0 bytes of Oxc / ibex-compile / web-core / intl
[dependencies]
ibex-vm = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
ibex-value = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
# Optional zero-cost-when-omitted crates:
# ibex-seam = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
# ibex-web-core = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
# ibex-agent = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
```

```rust
use ibex_value::Value;
use ibex_vm::{RunOutcome, Vm, VmConfig};
use std::time::{Duration, Instant};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let ibc = std::fs::read("app.ibc")?;

    // 1. Build a locked-down realm template ONCE.
    // Install opt-in globals while `lockdown: false`, then lock down before capturing.
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 32 * 1024 * 1024,
        lockdown: false,
        ..Default::default()
    })?;
    // ibex_web_core::install(&mut vm)?;
    vm.lockdown_intrinsics();
    let template = vm.capture_realm_template()?;

    // 2. Per-turn isolated reset (~20–25 us, zero mmap) with fuel, deadline, and revocable cap.
    vm.reset_from_template(&template)?;
    vm.set_deadline(Some(Instant::now() + Duration::from_millis(500)));
    vm.set_fuel_budget(50_000);

    let (cap_fn, cap_slot) = vm.mint_host_cap(
        "hostLog",
        Box::new(|vm, _slot, args| {
            let msg = args.first().copied().map(|v| vm.format_value(v)).unwrap_or_default();
            println!("[host] {msg}");
            Ok(Value::UNDEFINED)
        }),
    )?;
    vm.set_global("hostLog", cap_fn)?;

    // 3. Cooperative resumable execution: pause & resume cleanly on fuel boundaries.
    let mut outcome = vm.run_module_stepped(ibc)?;
    while matches!(outcome, RunOutcome::OutOfFuel) {
        outcome = vm.resume_with_fuel(50_000)?;
    }

    // 4. GC-safe JS invocation using RootScope:
    {
        let mut scope = vm.root_scope();
        let f = scope.vm().get_global("greet");
        let h_f = scope.root(f);
        let arg = scope.vm().alloc_str("world").map_err(|_| "oom")?;
        let callee = scope.get(h_f);
        let out = scope
            .vm()
            .call_value(callee, Value::UNDEFINED, &[Value::from_string(arg)])
            .map_err(|exc| scope.vm().format_value(exc))?;
        println!("{} (fuel={})", scope.vm().format_value(out), scope.vm().fuel_spent());
    }

    // 5. Synchronously revoke capability (even if guest code stashed a closure):
    vm.revoke_cap(cap_slot);
    Ok(())
}
```

### 3. Zero-Copy Rust ↔ TS/JS Data Sharing (`ibex-seam`)

Register a record shape once per realm and stream pre-shaped rows directly into JS objects — and read typed results and `Uint8Array` bytes straight back into Rust with zero JSON encoding:

```rust
use ibex_seam::{
    ContractShape, as_bytes, end_seam_turn, push_rows_array_with, read_record_row,
    register_record_shape,
};
use ibex_value::Value;

let row_shape = register_record_shape(&mut vm, &[
    ("id".into(), ContractShape::Number),
    ("tag".into(), ContractShape::String),
    ("active".into(), ContractShape::Bool),
]);

let batch = push_rows_array_with(&mut vm, &row_shape, 1024, |i, w| {
    w.set_f64(0, i as f64)?;
    w.set_str_copied(1, "release")?;
    w.set_bool(2, (i & 1) == 0);
    Ok(())
})?;

let res = {
    let mut scope = vm.root_scope();
    let h_batch = scope.root(batch);
    let handler = scope.vm().get_global("processBatch");
    let live_batch = scope.get(h_batch);
    scope.vm().call_value(handler, Value::UNDEFINED, &[live_batch])?
};
end_seam_turn(&mut vm)?;
let first_row = read_record_row(&mut vm, &row_shape, res)?;
let raw_bytes: &[u8] = as_bytes(&vm, digest_uint8array_val)?;
```

Beyond pre-shaped records and opt-in `serde` bridging (`features = ["serde"]`), `ibex-seam` provides four universal cross-language native-memory primitives ([`LLP 0007`](./llp/0007-cross-language-data-seam.rfc.md)): `SharedBytes` (refcounted immutable buffers), `TypedSlab` (8-byte-aligned record tables with row revisions and O(visible)/O(changed) updates), `FrameBuffer` / `RingSlab` (single-writer ping-pong numeric/command arenas with detach-on-publish), and `OpaqueHandle` (generational capability-gated native handles).

---

## Modular Crates ("Only Pay For What You Use")

| Crate / Feature | How to enable | What it adds | Cost when omitted |
|---|---|---|---|
| `ibex-vm` (default) | default dependency | ES2024 core VM, GC, `RealmTemplate`, `CapTable`, fuel/deadlines, `IBS0` snapshots | Core runtime |
| `ibex-vm` feature `intl` | `features = ["intl"]` | Pure-Rust `icu4x` `Intl.NumberFormat` / `Intl.DateTimeFormat` | 0 bytes |
| `ibex-seam` | optional crate (`features = ["serde"]` opt-in) | Pre-shaped records, `SharedBytes`, `TypedSlab`, `FrameBuffer`, `OpaqueHandle`, `DetachedBufferScope`, opt-in `serde` bridge | 0 bytes |
| `ibex-web-core` / `ibex-web-data` | optional crates (or `ibex-cli --features web-core`) | Pure-Rust Web Core Tiers 1–3 (`DOMException`, `TextEncoder`/`Decoder`, `atob`/`btoa`, `URL`, `AbortController`, `fetch`, Streams, `CompressionStream`, `SubtleCrypto`, `EventTarget`, `WebSocket`) | 0 bytes |
| `ibex-agent` | optional crate (`ibex3-agent` binary) | Agent Code Mode sandbox, `VmPool`, `AgentSession` checkpoint/rollback/fork, `TurnDriver`, `ReplayBundle`, NDJSON stdio worker | 0 bytes |
| `ibex-native-abi` | optional crate | Zero-Rust-glue JS ↔ Swift 6 / Kotlin native module ABI and AOT codegen | 0 bytes |
| `ibex-inspect` | optional crate (or `ibex-cli --features inspect`) | Chrome DevTools `.cpuprofile`, folded fuel flamegraphs, `.heapsnapshot` | 0 bytes |
| `ibex-compile` / `ibex-aot` | build/dev-only crates | Oxc TS/JSX compiler & C11 selective AOT emitter (`--aot`, `--aot-select auto`) | 0 bytes in runtime |
| `ibex-repl` | optional crate (`ibex3-repl` binary) | Interactive TS/JS/TSX REPL with top-level `await`, timers, `Ctrl-C` interrupts, `.profile`, `.heap` | 0 bytes in runtime |
| `ibex-cli` features `intl`, `inspect`, `eval`, `web-core` | `cargo build -p ibex-cli --features ...` | CLI opt-ins (**note:** `eval` links `ibex-compile` / Oxc into `ibex3`) | 0 bytes |

---

## Using `ibex3` from AI & Coding Agents

### Running JS/TS as a bounded tool (CLI recipe)
- **Pipe or two-step compile + run:** `ibex3c` supports stdin (`-`) and stdout (`-o -`), and `ibex3` supports stdin (`-`), `--json`, `--describe`, `--timeout-ms`, `--now-ms`, `--seed`, and `--tz`:
  ```bash
  echo 'console.log({ answer: 21 * 2 })' \
    | ./target/release/ibex3c - -o - --typescript \
    | ./target/release/ibex3 --max-heap-mb 32 --fuel 500000 --timeout-ms 1000 --json -
  ```
- **Inspect live capabilities before writing code:** `./target/release/ibex3 --describe --json` emits the exact `globals`, `runtimeProfiles`, and limits available in the realm.
- **Output & semantic exit codes (mirrored in `--json` as `exitCode`):**
  - In human mode, `console.log`/`info`/`debug`/`print` write to `stdout`; `console.warn`/`error` and full stack traces write to `stderr`. In `--json` mode, guest logs are captured into bounded `logs` so `stdout` is strictly a single JSON envelope.
  - Exit codes: `0` = ok, `1` = uncaught JS exception or unhandled Promise rejection, `2` = CLI usage / I/O / bytecode verification error, `3` = fuel budget exceeded, `4` = wall-clock timeout or interrupt, `5` = out of memory, `6` = capability denied (`CAP_DENIED`).
  - For multi-turn agent tool loops with persistent heap state, checkpoints/rollback, and bidirectional `tool_call` RPC, use `ibex-agent` / `ibex3-agent` (NDJSON stdio worker).
- **Intentionally absent by default:** `fetch`, `setTimeout`/`setInterval`, `fs`, `process`, `window`/`document`, `node:*`, and `eval`/`new Function`. Pure computation and ES2024 builtins work out of the box (enable `ibex-web-core` or `ibex-agent`'s `TurnDriver` when Web APIs or deterministic timers are needed).

### Integration checklist for agents embedding `ibex3` in Rust
- **Pin matching git revisions** across `ibex-compile` and `ibex-vm` (`.ibc` format is unstable pre-1.0).
- **Never link `ibex-compile` into production/mobile runtimes** — keep it in a build script or separate compiler CLI.
- **Never hold raw `Value` or `HeapPtr32` across allocating VM calls** — moving GC relocates nursery objects; wrap multi-step calls in `vm.root_scope()` (`scope.root(...)` / `scope.get(...)`).
- **Lockdown ordering matters:** Construct `Vm` with `lockdown: false`, install `ibex_web_core::install(&mut vm)?` and any frozen host globals, then call `vm.lockdown_intrinsics()` before `vm.capture_realm_template()?`.
- **Grant host I/O only via `CapTable` (`vm.mint_host_cap`) or per-package `CapabilityResolver`** — never attach ambient host powers to `globalThis`.

---

## Project Status as of 2026-12-05

- **Maturity:** `ibex3` is young (initial commits 2026-12-02) and pre-1.0, with **no external production deployments and no independent third-party security audit yet**.
- **Security caveat:** Because `ibex3` combines `unsafe` Rust with a C dispatch kernel and has not yet undergone an external audit, **do not rely on the VM as your sole boundary against hostile code** — pair it with an OS or process sandbox for untrusted inputs.
- **ES2024 conformance:** **98.91% raw strict ES2024** on upstream `tc39/test262` (33,801 / 34,172 passing tests, plus 33,799/33,801 passing under `IBEX_GC_STRESS=1` with 0 real failures; 371 remaining edge cases tracked in [`scripts/test262-known-issues.json`](./scripts/test262-known-issues.json) across 9 open issues in [`issues/`](./issues/)), alongside full differential conformance, `test262-core`, and real-library suites passing in interpreter, AOT+GC-stress, and AOT+UBSan modes.
- **Not built / deferred:** Annex B sloppy-mode quirks, `with`, legacy `RegExp.$1`–`$9`, and opt-in `SharedArrayBuffer`/`Atomics` (designed in [`LLP 0012`](./llp/0012-opt-in-shared-memory-and-atomics.rfc.md)).
- **Deliberate non-goals ([`rules/NOT-DOING.md`](./rules/NOT-DOING.md)):** No JIT; no built-in event loop, `fetch`, `node:*` runtime, or ambient filesystem access; no pre-1.0 backwards compatibility for `.ibc`, `IBS0`, or Rust APIs.

---

## Prerequisites & Contributing

- **Prerequisites:** Rust `1.99+` (edition 2024; see [`rust-toolchain.toml`](./rust-toolchain.toml)) and **Clang** (recommended for optimal computed-goto register allocation on `crates/ibex-vm/src/dispatch.c` and required for `--aot` / `./scripts/build-pgo.sh`).
- **Developing `ibex3`:** Start with [`AGENTS.md`](./AGENTS.md), [`rules/RULES.md`](./rules/RULES.md), [`rules/NOT-DOING.md`](./rules/NOT-DOING.md), and the root explainer [`llp/0000-ibex3.explainer.md`](./llp/0000-ibex3.explainer.md). Never use `git stash` across worktrees; run `cargo test --workspace`, `cargo clippy --workspace --all-targets -- -D warnings`, `node scripts/caps.mjs`, `./ref-check`, and `node scripts/issue.mjs check` before landing (and `./scripts/verify-async.sh` for full GC-stress, UBSan, and differential verification).

---

## License

MIT (declared in [`Cargo.toml`](./Cargo.toml)).
