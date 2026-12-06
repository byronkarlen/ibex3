# ibex3

**Small. Fast. Secure.**

**An embeddable, AOT-compilable, fuel-metered JavaScript & TypeScript VM — written in Rust (with a small C dispatch kernel) for Rust hosts and agent-built software.**

`ibex3` lets you write the performance-critical core of your app in **Rust** and the rest — business logic, plugins, user scripts, or AI-generated tools — in **TypeScript**, while keeping both fast and sharing data directly between them without JSON serialization overhead. You get sub-millisecond TypeScript compilation for a tight dev loop, a tiny runtime footprint with no JIT (works on iOS and mobile), optional ahead-of-time native compilation (`ibex3c --aot`) when you want even more speed, and built-in sandboxing controls for running untrusted or agent-written code.

---

## Core Highlights

- **Write the hot core in Rust, the rest in fast TypeScript (`ibex-seam`):** Pass structured records, strings, and binary buffers straight between Rust and TypeScript without `serde_json` encode/decode overhead — plus an opt-in `serde` bridge when you want convenience.
- **Fast dev loop, tiny footprint, no JIT:** Compile `.ts`/`.tsx`/`.js` directly in a single fast pass (no `tsc` or bundler step, exact original `.ts` line numbers in stack traces, `ibex3c --emit-dts` prelude declarations) to compact `.ibc` bytecode. The runtime stays small (~1.2–2.67 MiB stripped, ~4 MiB cold RAM), needs no JIT (iOS-compliant), and links **0 bytes** for any optional crate you don't use.
- **Optional native AOT compilation (`ibex3c --aot`):** Need even more speed? Compile whole TypeScript/JS modules — or let `--aot-select auto` pick the hot functions within a size budget — straight to native C11 machine code ahead of time with exact fuel parity and zero JIT. *(Build-time native AOT is for compiled binaries; iOS OTA updates ship `.ibc` bytecode.)*
- **Built for AI agents running code (`ibex-agent`):** Spin up a fresh, isolated TypeScript sandbox for every tool call in **~20–25 microseconds** (instead of containers or subprocesses), inspect live realm capabilities with `--describe --json`, get clean structured JSON envelopes and exit codes (`0..=6`), and checkpoint, fork, or roll back heap state (`IBXC` v2, `plan`/`commitPlan`, `artifacts.jsonOutline`/`jsonSelect`, Linux `x86_64`/`aarch64` seccomp-bpf, Python/TS SDKs) if an agent's attempt fails.
- **Locked down by default (Capability Security):** Scripts cannot touch your filesystem, network, env vars, or `eval` unless you explicitly hand them a Rust capability — built-ins are frozen by default, packages only get the capabilities you allow, and you can revoke any host function synchronously even if a script stashed a closure.
- **No infinite loops or runaway RAM (Deterministic Fuel):** Give any script a hard step budget (`--fuel`, `set_fuel_budget`) and memory cap (`max_heap_bytes`) that `try/catch` can't swallow, plus wall-clock timeouts (`--timeout-ms`) and clean pause/resume stepping across x86-64 and arm64.

### Good Fit / Not a Fit

- **Great fit today (pre-1.0):** Rust apps that want fast TypeScript scripting or plugins without pulling in a huge C++ engine; Rust ↔ TypeScript apps moving lots of structured rows or binary data across the boundary; AI-agent tool runners (inside an OS sandbox) that want microsecond resets, fuel limits, revocable tools, and rollback; mobile/edge apps shipping compact `.ibc` bytecode without a JIT.
- **Not a fit:** React Native apps (no JSI or React Native integration); drop-in Node/Bun/browser replacements (no built-in event loop, `node:*`, DOM, or sloppy-mode Annex B quirks); a sole security boundary against hostile code without an outer OS/process sandbox.

---

## Verification & Trust Boundary

Instead of claiming "fully verified," `ibex3` tracks an explicit machine-readable proof ledger ([`VERIFICATION.json`](./VERIFICATION.json)) and trusted computing base ([`TCB.md`](./TCB.md)), reproduced offline via `./scripts/verify-proofs.sh` and enforced with `--check-ledger` on every push/PR in CI:

| Layer | What Is Covered |
|---|---|
| **Machine-Checked Proofs** *(offline + CI, `0 sorry`, `0` assumes/admits)* | **Verus** (274 obligations directly compiling and verifying all 5 shared production Rust security cores via single-source `#[path]` inclusion: `value_core`, `ept_core`, `verify_core`, `package_policy_core`, `cap_table_core`, plus the rooting/re-entry protocol model) · **CBMC** (10/10 symbolic harnesses directly over unmodified [`dispatch_abi.h`](./crates/ibex-vm/src/dispatch_abi.h): `ept_resolve*`, `str_raw_view`, `pack_sv_noalloc`, `unpack_sv`, `inline_ta_get`/`put`, `inline_str_strict_eq`, `inline_read_own_slot` with bounds/pointer/overflow/shift/unwinding assertions) · **Z3 `QF_FPBV`** (5/5 IEEE-754 NaN-boxing proofs) · **Lean 4** (20 audited headline theorems + executable ISA oracle differentially tested against `ibex-vm`). |
| **Empirical Testing, Sanitizers & Continuous Fuzzing** *(CI + nightly)* | **99.98%** raw strict ES2024 on upstream `tc39/test262` (34,164 / 34,172 passing; 100.00% of all in-scope tests, with only 8 out-of-scope/obsolete/non-goal cases tracked in [`scripts/test262-known-issues.json`](./scripts/test262-known-issues.json)), plus `IBEX_GC_STRESS=1` sweeps; Linux x86-64 + macOS arm64 CI with Clang **ASan + UBSan** across all 8 runtime crates, **Miri** (Stacked + Tree Borrows) on `ibex-value`, `ibex-bc`, `ibex-heap` EPT, and C↔Rust re-entry aliasing, C↔Rust `c_abi_parity` lockstep tests, **9 libFuzzer + ASan targets** with checked-in regression seeds (`fuzz/seeds/`) enforced on every PR (`fuzz-smoke`) and daily via [`.github/workflows/fuzz-nightly.yml`](./.github/workflows/fuzz-nightly.yml) (`.ibc`, compiler/verifier, RegExp, JSON, `IBS0` snapshots, `ibex-web-core`/seam, native ABI, AOT verifier, and `ibex-agent` `IBXC`/`ReplayBundle`/sandbox protocol), RustSec dependency auditing, `--step-fuel 1` AOT == interpreter parity, SDK E2E + pre-flight oracle (`tests/agent-sdk-{py,ts}`), and archived point-in-time Harmonic Aristotle runs ([`formal/aristotle/`](./formal/aristotle/README.md) — automated tooling, not a human security audit). |
| **Unproved TCB** *(explicitly trusted — see [`TCB.md`](./TCB.md))* | C dispatch loops (`dispatch*.c` beyond the 10 CBMC-verified `dispatch_abi.h` inline helpers), moving copying GC (`gc.rs`), AOT C11 codegen (`ibex-aot`), Oxc TS compiler (`ibex-compile`), Rust/C compilers, OS `mmap`/`mprotect` guard pages, and CPU microarchitectural side channels (Spectre/timing). **Always pair with an OS/process sandbox for hostile inputs — including around `ibex3c` compilation.** |

---

## How `ibex3` Compares

`ibex3` is **not** a React Native engine or a drop-in Hermes replacement. It targets Rust hosts and OS-sandboxed agent runtimes weighing embedded JS/TS engines:

| Engine | Primary Niche | Speed vs. Hermes (21-kernel suite) | TypeScript | Rust Data Seam | Built-in CapSec & Resumable Fuel | iOS (No JIT) | Maturity |
|---|---|---|---|---|---|---|---|
| **`ibex3`** | Rust embedding, data seam, agent turns | **1.75× faster** (PGO interp) / **4.0×** (AOT) | Yes (Oxc AOT, `.ts` traces) | Native (`ibex-seam`) | Yes (`CapTable`, fuel, rollback) | Yes (`.ibc` OTA + build-time AOT) | Pre-1.0, unaudited |
| **`rquickjs` / QuickJS-ng** | Tiny general C/Rust embedding | 2.15× slower than Hermes (**3.8× slower** than `ibex3`) | No | C API / wrapper crate | Interrupt callback only | Yes | Mature |
| **`boa_engine`** | Pure-Rust JS embedding | Slower than QuickJS/Hermes | No | Pure Rust | No | Yes | Mature (0.x) |
| **Hermes / Static Hermes** | React Native & mobile JS | 1.00× (Hermes) / **1.30× faster** (`shermes`\*) | Partial / Flow-oriented | C++ / JSI / CMake + ICU | No | Yes (HBC + build-time AOT) | Production (Meta) |
| **`deno_core` / V8 / JSC** | Full JIT server/desktop JS | 4.8–5.6× faster on this suite (faster still once JIT-warmed) | Deno/Bun yes | Heavy C++ bindings | No (process/isolate level) | Yes, JITless (lower perf) | Production |
| **QuickJS in Wasmtime** | Hardened Wasm-sandboxed JS | Slower than native QuickJS | No | Wasm linear memory | Wasm fuel + mature Wasm boundary | Yes (Wasm interp/AOT) | Production |

*\* Static Hermes (`0.77×` Hermes, i.e., `1.30×` faster) was measured on the same 21-kernel suite in an earlier Ryzen 5 3600 run ([`bench/results-8engine-aot-450a.json`](./bench/results-8engine-aot-450a.json), where `ibex3` interp ran `0.50×` and `ibex3-aot` ran `0.25×`).*

---

## Performance & Footprint

### Why It's Fast
`ibex3` compiles JS/TS ahead of time to register-based bytecode (`ibex-bc`), keeps 64-bit NaN-boxed values in registers and 32-bit compressed slots inside a 4 GiB heap cage, allocates into a bump-allocated generational copying nursery, dispatches property access through hidden-class shapes + 4-entry polymorphic inline caches, and runs a register-pinned C computed-goto dispatch kernel (`crates/ibex-vm/src/dispatch.c`) — with optional C11 native AOT (`ibex-aot`) for hot loops and compute kernels.

### Linux x86-64 — 21-Kernel Comparison (committed [`bench/results-7engine-zen5-pgo.json`](./bench/results-7engine-zen5-pgo.json))

Measured on AMD Ryzen AI 9 HX 370 (Zen 5, idle, CPU 2, 5 samples, commit `a3efde5`). `ibex3` built with Clang 21.1.8 + Rust PGO (`./scripts/build-pgo.sh`); other engines are stock release binaries (`quickjs-ng`, `hermes`, `bun`, `node v22.14`). Relative execution time normalized to `hermes = 1.00×` (lower is faster):

| Metric | `ibex3` (Clang+Rust PGO) | `ibex3-aot` (per-prog C11) | `quickjs-ng` | `hermes` | `bun` | `bun build --compile` | `node` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Measured binary size (stripped)** | **2.19 MiB** | **1.85–2.06 MiB/prog** | 1.37 MiB | 7.23 MiB | 95.86 MiB | 95.86 MiB | 114.61 MiB |
| **`boot-empty` peak RSS** | **4.3 MiB** | **3.8 MiB** | 3.4 MiB | 9.5 MiB | 30.7 MiB | 26.1 MiB | 42.1 MiB |
| **Boot (3)** | **0.79×** | 0.96× | 0.90× | 1.00× | 1.46× | 1.57× | 3.36× |
| **App-shaped `J` kernels (8)** | **0.43×** | **0.13×** | 1.95× | 1.00× | 0.25× | 0.25× | 0.14× |
| **Microbenchmarks (10)** | **0.65×** | **0.28×** | 3.00× | 1.00× | 0.10× | 0.10× | 0.09× |
| **All 21 geomean** | **0.57×** | **0.25×** | 2.15× | 1.00× | 0.21× | 0.21× | 0.18× |
| **Wins vs. Hermes** | **21 / 21** | **21 / 21** | 2 / 21 | — | 18 / 21 | 18 / 21 | 18 / 21 |

### Additional Platforms & Isolation Latency

- **macOS arm64 — Apple M5 Ultra** ([`bench/results-m5ultra-pgo.json`](./bench/results-m5ultra-pgo.json), Apple Clang 21 + Rust PGO, 5 samples, `a3efde5`): PGO `ibex3` (`1.81 MiB` stripped; `1.15 MiB` `release-size`, `1.60 MiB` `release`) boots in **`6.99 ms` / `3.8 MiB` RSS** vs. Node `39.03 ms` (`43.6 MiB`) and Bun `55.01 ms` (`28.1 MiB`). On the 8 `J` kernels, `ibex3-aot` lands within 6–11% of Bun and Node (`1.06×` Bun / `1.11×` Node execution time).
- **Android arm64 — Pixel 5** ([`bench/results-android-pixel5.json`](./bench/results-android-pixel5.json), Kryo 475 Prime, 5 samples, `ce00904`): `ibex3` vs. `hermes-v260318099.0.4` (`libhermesvmlean_a`, `5.25 MiB` stripped) ran **2.15× faster overall** (`0.47×`), **2.99× faster** on the 8 `J` kernels (`0.33×`), and **1.63× faster** on cold boot (`0.61×`) with **3.6 MiB** peak RSS vs. 5.5 MiB.
- **Seam & isolation latency** (`cargo test --release -p ibex-seam --test exact3_fullstack_e2e -- --nocapture`):
  - Pooled zero-`mmap` `RealmTemplate` reset: **`20 µs`** (M5 Ultra) / **`25 µs`** (Zen 5).
  - `IBS0` launch snapshot cold boot (`133 KiB` snapshot): **`411 µs`** (M5 Ultra) / **`366 µs`** (Zen 5).
  - 256-row typed `ibex-seam` turn (incl. `URL` + `TextEncoder`/`TextDecoder`): **`234 µs`** (M5 Ultra) / **`185 µs`** (Zen 5).

### Footprint by Configuration (Linux x86-64 `--release`, stripped, `HEAD`)

Because runtime compilation (`ibex-compile` / Oxc) is strictly separate from the bytecode VM, binary size depends on what you link *(current `HEAD` is ~0.4 MiB larger than the `a3efde5` benchmark build above after adding `--json`/`--describe` diagnostics, `IBS0` v10 snapshot validation, and EPT hardening)*:

| Binary / Configuration | What's Linked | Stripped Size (Linux x86-64 `--release`) |
|---|---|---:|
| `ibex3` (bytecode VM only) | `ibex-vm` + `ibex-bc` + `ibex-heap` + `ibex-value` (0 bytes of Oxc) | **2.67 MiB** *(1.15–1.60 MiB on macOS arm64 `release-size`/`release`)* |
| `ibex3c` (build-time compiler) | Oxc TS/JSX frontend + `ibex-compile` (`--emit-dts`) + `ibex-aot` C11 emitter | **3.52 MiB** |
| `ibex3-agent` (full agent worker) | `ibex-vm` + `ibex-compile` + `ibex-seam` + `ibex-agent` + `web-core,subtle-crypto,compression` | **7.01 MiB** |

*Methodological notes:* The 21 workloads in [`bench/workloads.mjs`](./bench/workloads.mjs) are self-authored 10–40 line kernels with 1–2 warmup iterations, not an external suite like JetStream or Octane. With 1–2 warmups, Node and Bun's JITs barely warm up — on long-running JIT-warmed compute and numeric microbenchmarks, V8 and JSC remain significantly faster than both `ibex3` and `ibex3-aot`. Reproduce locally with `node bench/run.mjs --engines ibex3,ibex3-aot,node` (set `QJS_BIN`, `HERMES_BIN`/`HERMESC_BIN`, `SHERMES_BIN`, or `BUN_BIN` as available).

---

## Quickstart

*Prerequisites:* Rust `1.99+` (edition 2024; see [`rust-toolchain.toml`](./rust-toolchain.toml)) and a C compiler — **Clang** is recommended for computed-goto register allocation on `dispatch.c` and required for `--aot` and `./scripts/build-pgo.sh` (GCC builds the interpreter with lower throughput).

### 1. CLI (Bytecode + Deterministic Fuel, or Selective Native AOT)

```bash
# Build the compiler (ibex3c) and bytecode runtime (ibex3)
cargo build --release -p ibex-compiler-cli -p ibex-cli

# Compile TypeScript to verified .ibc bytecode and run with memory + fuel caps
cat <<'EOF' > /tmp/hello.ts
const greet = (name: string): string => `hello, ${name}!`;
console.log(greet("ibex3"));
EOF

./target/release/ibex3c /tmp/hello.ts -o /tmp/hello.ibc
./target/release/ibex3 --max-heap-mb 32 --fuel 100000 --print-fuel /tmp/hello.ibc
# stdout: hello, ibex3!
# stderr: fuel_spent=1   (1 fuel unit = 1 JS call, loop backward branch, microtask, or metered op)

# Or compile whole modules / auto-selected hot functions to a native executable (zero JIT):
cargo build --release -p ibex-aot-rt
./target/release/ibex3c --aot --aot-select auto /tmp/hello.ts -o /tmp/hello-aot
/tmp/hello-aot
```

There is also an optional interactive TS/JS/TSX REPL (`cargo run --release -p ibex-repl`) supporting top-level `await`, ESM imports, `Ctrl-C` synchronous interruption, `.profile`, `.heap`, and `.snapshot`.

### 2. Embed in Rust (10 lines to start)

Compile `.ts`/`.js` to `.ibc` at build time (via `ibex3c` or a build script pinned to the **exact same `ibex3` git revision**) and link only `ibex-vm` + `ibex-value` into your runtime binary:

```toml
# Runtime Cargo.toml — links 0 bytes of Oxc / ibex-compile / web-core / intl
[dependencies]
ibex-vm = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
ibex-value = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
# Optional zero-cost-when-omitted crates:
# ibex-seam = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
# ibex-agent = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
# ibex-web-core = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
```

```rust
use ibex_vm::{Vm, VmConfig};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let ibc = std::fs::read("app.ibc")?;
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 32 * 1024 * 1024, // hard, uncatchable memory cap
        ..Default::default()              // lockdown = true, zero ambient authority
    })?;
    vm.set_fuel_budget(100_000);          // deterministic cross-platform fuel limit

    let result = vm.run_module(ibc)?;
    println!("{} (fuel={})", vm.format_value(result), vm.fuel_spent());
    Ok(())
}
```

<details>
<summary><strong>Full host example: ~25 µs pooled realm resets, revocable capabilities, and resumable fuel</strong></summary>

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

</details>

### 3. Stateful Agent Sandbox (`ibex-agent`: Tools, `.d.ts`, Checkpoints & Rollback)

Register JSON-Schema-validated host tools, hand the generated `.d.ts` straight to your model, and run agent turns with shared budgets and instant heap rollback *(run inside an OS/process sandbox for untrusted code)*:

```rust
use ibex_agent::{
    AgentSandboxConfig, AgentSession, JsonValue, TaskBudget, ToolMeta, ToolOutcome, ToolRegistry,
};
use std::sync::Arc;

let mut tools = ToolRegistry::new();
tools.register(
    ToolMeta::new("double", "Doubles n", JsonValue::object([("type", JsonValue::String("object".into()))])),
    Arc::new(|_vm, args| {
        let n = args.get("n").and_then(JsonValue::as_f64).unwrap_or(0.0);
        Ok(ToolOutcome::Sync(JsonValue::Number(n * 2.0)))
    }),
)?;

let budget = Arc::new(TaskBudget::new(500_000, 10)); // 500k fuel, max 10 tool calls
let mut session = AgentSession::new(tools, AgentSandboxConfig::default(), budget)?;
let _prompt_dts = session.emit_dts(); // Live TypeScript declarations for the agent prompt

session.eval("let total = tools.double({ n: 21 });", "turn1.ts");
let ckpt = session.checkpoint()?;
session.eval("total = 999;", "turn2.ts");
session.rollback(&ckpt)?; // Heap restored to 42; spent fuel & tool calls are never refunded
```

### 4. Direct Rust ↔ TS/JS Data Sharing (`ibex-seam`)

Register a record shape once per realm and stream pre-shaped rows directly into JS objects — keeping GC-managed values rooted in `RootScope` across allocating calls (`end_seam_turn`, `read_record_row`, `get_plain_prop`):

```rust
use ibex_seam::{
    ContractShape, as_bytes, end_seam_turn, get_plain_prop, push_rows_array_with, read_record_row,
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
    w.set_str_copied(1, "release")?; // or `intern_borrowed_ascii` for zero-copy ASCII slices
    w.set_bool(2, (i & 1) == 0);
    Ok(())
})?;

let mut scope = vm.root_scope();
let h_batch = scope.root(batch);
let handler = scope.vm().get_global("processBatch");
let live_batch = scope.get(h_batch);
let res = scope.vm().call_value(handler, Value::UNDEFINED, &[live_batch])?;
let h_res = scope.root(res);
end_seam_turn(scope.vm())?;

let res_live = scope.get(h_res);
let first_row = read_record_row(scope.vm(), &row_shape, res_live)?;
let res_live = scope.get(h_res);
let digest_val = get_plain_prop(scope.vm(), res_live, "digest")?;
let raw_bytes: &[u8] = as_bytes(scope.vm(), digest_val)?;
```

Beyond pre-shaped records and opt-in `serde` bridging (`features = ["serde"]`), `ibex-seam` provides four universal native-memory primitives ([`LLP 0007`](./llp/0007-cross-language-data-seam.rfc.md)): `SharedBytes` (refcounted immutable buffers), `TypedSlab` (8-byte-aligned record tables with row revisions), `FrameBuffer` / `RingSlab` (single-writer ping-pong numeric/command arenas with detach-on-publish), and `OpaqueHandle` (generational capability-gated native handles).

---

## Modular Crates ("Only Pay For What You Use")

| Crate / Feature | Tier | What It Adds | Cost When Omitted |
|---|---|---|---|
| `ibex-vm` (default) | Core | ES2024 core VM, GC, `RealmTemplate`, `CapTable`, fuel/deadlines, `IBS0` snapshots | Core runtime |
| `ibex-seam` (`features = ["serde"]` opt-in) | Core | Pre-shaped records, `SharedBytes`, `TypedSlab`, `FrameBuffer`, `OpaqueHandle`, `serde` bridge | 0 bytes |
| `ibex-compile` / `ibex-aot` | Core (build/dev) | Oxc TS/JSX compiler & C11 selective AOT emitter (`--aot`, `--aot-select auto`) | 0 bytes in runtime |
| `ibex-agent` (`ibex3-agent` + `sdk/`) | Preview | Code Mode sandbox, `VmPool`, `AgentSession` `IBXC` v2 checkpoint/rollback/fork, `plan`/`commitPlan`, streaming `artifacts.jsonOutline`/`jsonSelect`, `TurnDriver`, `ReplayBundle`, NDJSON stdio worker (`--sandbox-os=strict` on Linux `x86_64`/`aarch64`), Python & TS SDKs | 0 bytes |
| `ibex-web-core` / `ibex-web-data` | Preview | Pure-Rust Web Core (`DOMException`, `TextEncoder`/`Decoder`, `atob`/`btoa`, `URL`, `AbortController`, `fetch`, Streams, `CompressionStream`, `SubtleCrypto`, `WebSocket`) | 0 bytes |
| `ibex-vm` feature `intl` | Preview | Pure-Rust `icu4x` `Intl.NumberFormat` / `Intl.DateTimeFormat` | 0 bytes |
| `ibex-inspect` (`ibex-cli --features inspect`) | Preview | Chrome DevTools `.cpuprofile`, folded fuel flamegraphs, `.heapsnapshot` | 0 bytes |
| `ibex-verify` (`ibex3-verify` binary) | Preview | Deterministic verification suite: witness replay, retention/fuel `audit`, fault/schedule/clock `sim`, behavioral `diff`, `canary` leak checks, schema `explore` | 0 bytes |
| `ibex-repl` (`ibex3-repl` binary) | Preview | Interactive TS/JS/TSX REPL with top-level `await`, timers, `Ctrl-C`, `.profile`, `.heap` | 0 bytes in runtime |
| `ibex-native-abi` | Experimental | Zero-Rust-glue JS ↔ Swift 6 / Kotlin native module ABI and AOT codegen | 0 bytes |

---

## Using `ibex3` from AI & Coding Agents

### Why `ibex3` Is Agent-Native (Plain-English Guide)

Most JavaScript runtimes were built for humans watching a terminal or clicking around in a browser. AI coding agents — and developers vibecoding with them — work differently: they run tight **write → run → read structured output → fix** loops. Every time an agent has to guess what APIs exist, parse messy terminal text, or chase a flaky bug it can't reproduce, it burns turns and tokens.

`ibex3` ships opt-in tooling built specifically for that agent loop (each crate links **0 bytes** into production builds when you don't need it):

- **No guessing what the runtime supports:** `ibex3 --describe --json` prints the exact globals, profiles, and limits in the sandbox, and `ibex-agent`'s `session.emit_dts()` hands the model live TypeScript `.d.ts` declarations for every registered host tool.
- **One structured answer per run:** `ibex3c --diagnostics-json` and `ibex3 --json` return a single JSON object with the result, captured `console.*` logs, exact TypeScript `file:line:col` stack traces, fuel spent, heap usage, and a semantic exit code (`0..=6`) that tells the agent *why* the run stopped (bug, infinite loop, timeout, OOM, or denied permission).
- **Catch mistakes before running code:** `ibex3c --check-boundaries --boundary-report-json` flags unsafe TypeScript casts/boundaries at compile time, and `ibex-agent`'s preflight `check` catches misspelled tool names, bad argument shapes, and missing globals (with "did you mean?" hints) before spending fuel or triggering side effects.
- **Deterministic replay & instant undo:** Pin the clock, RNG seed, and timezone (`--now-ms`, `--seed`, `--tz`) so a bug reproduces identically every single time. In `ibex-agent` / `ibex3-agent`, an agent can `checkpoint` and `rollback` the VM heap in microseconds (`~20–25 µs` `RealmTemplate` resets), preview side effects with `plan`/`commitPlan`, read bounded `TurnTrace`/`StateDiff` summaries (what variables changed, which loop burned fuel, what filled the heap), and replay failed turns offline from a `ReplayBundle`.
- **Automated bug-hunting (`ibex3-verify`):** Instead of hoping a quick smoke test caught everything, `ibex3-verify` (`audit`, `sim`, `diff`, `canary`, `explore`, `replay`) runs fast deterministic checks for memory leaks, fuel/scaling blowups, adversarial clocks/timezones, simulated tool failures, secret leaks, and unintended behavior diffs — and turns failures into minimal reproducible regression witnesses.

### Why `ibex3` Doesn't Implement Chrome DevTools Protocol (CDP) — and Why That's Better for Agents

A common first question is: *"Can I (or my AI agent) attach Chrome DevTools / CDP, set breakpoints, and step through code?"*

`ibex3` intentionally does **not** implement live CDP stepping/breakpoints — and for agent-driven development, that's a feature, not a missing piece.

**CDP was designed for humans clicking in a browser GUI.** To debug with CDP, a client opens a stateful WebSocket, enables debugger domains, sets breakpoints, waits for the app to pause, and sends back-and-forth RPCs to inspect variables and click "Step Over." For an AI agent, that workflow is slow, fragile, and expensive: every pause-and-inspect round-trip eats LLM turns and context, live sessions time out or drift, and stepping a live process still can't rewind a bad state mutation or replay yesterday's flaky race condition. Shipping a live CDP server and deoptimization hooks inside the VM would also bloat an embedded runtime designed to stay **~1.2–2.6 MiB**.

Instead, `ibex3` gives agents **one-shot, deterministic, structured tools**:

| What you're trying to do | With CDP (built for humans in a browser) | With `ibex3` (built for AI agents & fast loops) |
|---|---|---|
| **Find out why code crashed** | Open WebSocket, set breakpoint, trigger run, pause, send multiple RPCs to inspect scopes | One run (`ibex3 --json` or `ibex3-agent`) returns the exact `.ts` `file:line:col` stack trace, logs, `StateDiff`, and exit code in one JSON payload |
| **Reproduce a flaky bug** | Re-run live and hope `Date.now()`, `Math.random()`, and async timing line up | Pin `--now-ms`, `--seed`, `--tz`; replay a `ReplayBundle` offline; or stress schedules/clocks with `ibex3-verify sim` |
| **Try an experiment safely** | Mutate live state, break the session, restart from scratch | `checkpoint` → try code → `rollback` in microseconds, or dry-run with `plan` before `commitPlan` |
| **Find slow code or memory leaks** | Attach a live profiler session over DevTools | Export `.cpuprofile`, deterministic `.folded` fuel flamegraphs, or `.heapsnapshot` (`ibex-inspect`), or run `ibex3-verify audit` |
| **Production binary overhead** | Live debugger protocol & hooks ride along in the runtime | **0 bytes** in production — `ibex-agent`, `ibex-inspect`, and `ibex-verify` are separate opt-in crates |

**What about humans?** You don't lose visual tools when you want them: opt-in `ibex-inspect` (`ibex3 --cpu-profile` and `--heap-snapshot`) exports standard `.cpuprofile` and `.heapsnapshot` files you can drag straight into Chrome DevTools, `ibex3-repl` gives you an interactive TS/JS REPL (`.stats`, `.profile`, `.heap`, `.bytecode`), and browser targets still have native browser DevTools.

### Running JS/TS as a bounded tool (CLI recipe)
- **Pipe or two-step compile + run:** `ibex3c` supports stdin (`-`) and stdout (`-o -`), and `ibex3` supports stdin (`-`), `--json`, `--describe`, `--timeout-ms`, `--now-ms`, `--seed`, and `--tz`. *(Note: for untrusted guest input, wrap **both** `ibex3c` and `ibex3` in your OS/process sandbox — `ibex3c` parses and compiles source before the VM's fuel, heap, and timeout limits apply.)*
  ```bash
  echo 'console.log({ answer: 21 * 2, now: Date.now(), r: Math.random() })' \
    | ./target/release/ibex3c - -o - --typescript --diagnostics-json \
    | ./target/release/ibex3 --max-heap-mb 32 --fuel 500000 --timeout-ms 1000 \
        --now-ms 1700000000000 --seed 42 --tz 0 --json -
  ```
- **Static TS boundary checks & verification CLI:**
  ```bash
  # Check TypeScript cast/boundary safety at compile time (machine-readable JSON)
  ./target/release/ibex3c app.ts --check-boundaries --boundary-report-json

  # Run deterministic memory, fuel, fault, or behavioral-diff checks (opt-in ibex-verify crate)
  cargo run --release -p ibex-verify --bin ibex3-verify -- audit app.ts --max-fuel 500000 --json
  ```
- **Inspect live capabilities before writing code:** `./target/release/ibex3 --describe --json` emits the exact `globals`, `runtimeProfiles`, and limits available in the realm.
- **Output & semantic exit codes (mirrored in `--json` as `exitCode`):**
  - Human mode writes `console.log`/`info`/`debug`/`print` to `stdout` and `console.warn`/`error` + stack traces to `stderr`. `--json` mode captures guest logs into bounded `logs` so `stdout` is strictly a single JSON envelope.
  - Exit codes: `0` = ok, `1` = uncaught JS exception or unhandled Promise rejection, `2` = CLI usage / I/O / bytecode verification error, `3` = fuel budget exceeded, `4` = wall-clock timeout or interrupt, `5` = out of memory, `6` = capability denied (`CAP_DENIED`).
  - For multi-turn agent tool loops with persistent heap state, portable `IBXC` v2 checkpoints/rollback, `plan`/`commitPlan`, zero-DOM `artifacts.jsonOutline`/`jsonSelect`, `--prelude-ibc` + `ibex3c --emit-dts` self-describing preludes, and bidirectional `tool_call` RPC inside a Linux `x86_64`/`aarch64` seccomp-bpf allowlist, use `ibex-agent` / `ibex3-agent` (with the zero-dependency Python and Node/TS SDKs in [`sdk/python/ibex3_agent.py`](./sdk/python/ibex3_agent.py) and [`sdk/ts/ibex3_agent.mjs`](./sdk/ts/ibex3_agent.mjs)).
- **Intentionally absent by default:** `fetch`, `setTimeout`/`setInterval`, `fs`, `process`, `window`/`document`, `node:*`, and `eval`/`new Function`. Pure computation and ES2024 builtins work out of the box (enable `ibex-web-core` or `ibex-agent`'s `TurnDriver` when Web APIs or deterministic timers are needed).

### Integration checklist for agents embedding `ibex3` in Rust
- **Pin matching git revisions** across `ibex-compile` and `ibex-vm` (`.ibc` format is unstable pre-1.0).
- **Never link `ibex-compile` into production/mobile bytecode runtimes** — keep it in a build script or compiler CLI unless runtime `eval` / `ibex-agent` is explicitly needed.
- **Keep GC values rooted across allocating VM calls:** `ibex-vm` uses a moving nursery GC; holding an unrooted raw `Value` or `HeapPtr32` across an allocating `&mut vm` call is a **pre-1.0 rooting hazard** (full compile-time `Local<'a>` lifetime branding is piloted in `TCB.md` §3 and planned for Phase 2). Wrap multi-step host calls in `vm.root_scope()` (`scope.root(...)` / `scope.get(...)`).
- **Lockdown ordering matters:** Construct `Vm` with `lockdown: false`, install `ibex_web_core::install(&mut vm)?` and any frozen host globals, then call `vm.lockdown_intrinsics()` before `vm.capture_realm_template()?`.
- **Grant host I/O only via `CapTable` (`vm.mint_host_cap`) or per-package `CapabilityResolver`** — never attach ambient host powers to `globalThis`.

---

## Project Status as of 2026-12-06

- **Origin & maturity:** Pre-1.0 research & engineering VM from Expo (a clean-slate successor to earlier Hermes-based Ibex prototypes for `expo/exact3`; initial repo commits `2026-12-02`, built heavily with autonomous coding agents under human architectural direction and continuous CI/formal checks). It is **not a React Native engine or a drop-in Hermes replacement**, has no `crates.io` release or prebuilt binaries yet, no external production deployments, and no independent third-party human security audit yet — `.ibc` / `IBS0` / Rust APIs break freely before 1.0, and untrusted or hostile code should always run inside an OS/process sandbox.
- **ES2024 conformance:** **99.98% raw strict ES2024** on upstream `tc39/test262` (34,164 / 34,172 passing; **100.00%** of all in-scope tests, with only 8 out-of-scope/obsolete/non-goal edge cases tracked in [`scripts/test262-known-issues.json`](./scripts/test262-known-issues.json) across 3 open issues in [`issues/`](./issues/)), plus differential conformance, `test262-core`, and real-library pattern suites ([`tests/real-libs.mjs`](./tests/real-libs.mjs): Zod-like schema validator, reactive Signals/Proxy store, async Effect pipeline, JSON-query parser, multi-file TS ESM graph) passing in interpreter, AOT+GC-stress, and AOT+UBSan modes.
- **Not built / deferred:** Annex B sloppy-mode quirks, `with`, legacy `RegExp.$1`–`$9`, and opt-in `SharedArrayBuffer`/`Atomics` (designed in [`LLP 0012`](./llp/0012-opt-in-shared-memory-and-atomics.rfc.md)).
- **Deliberate non-goals ([`rules/NOT-DOING.md`](./rules/NOT-DOING.md)):** No JIT; no built-in event loop, `fetch`, `node:*` runtime, or ambient filesystem access; no pre-1.0 backwards compatibility for `.ibc`, `IBS0`, or Rust APIs.

---

## Contributing & License

- **Developing `ibex3`:** See [`AGENTS.md`](./AGENTS.md), [`rules/RULES.md`](./rules/RULES.md), [`rules/NOT-DOING.md`](./rules/NOT-DOING.md), and [`llp/0000-ibex3.explainer.md`](./llp/0000-ibex3.explainer.md).
- **License:** [MIT](./LICENSE).
