# ibex3

**A ~1.4 MiB, zero-JIT JavaScript & TypeScript virtual machine in Rust — beating Hermes on all 21 reference workloads on both Linux x86-64 and Android arm64 at ~5× smaller size and ~3× lower RSS, with ~33 µs isolated resets, capability sandboxing, and zero-copy Rust data sharing.**

`ibex3` is an embeddable, ahead-of-time (AOT) bytecode and native-AOT JS/TS runtime built primarily for Exact3 (`expo/exact3`) and usable by any Rust host that wants mobile-grade cold start, deterministic resource containment, and clean Rust integration without embedding a multi-megabyte C++ engine or serializing JSON across the host boundary. *(Pre-1.0: bytecode, snapshots, and crate APIs break freely.)*

---

## Top 3 Reasons to Care

### 1. Faster than Hermes 21/21 with zero JIT — ~1.4 MiB binary, ~3 MiB RSS
- **Interpreter beats Hermes on all 21 reference workloads** on both Linux x86-64 (`2.01×` faster geomean) and Android Pixel 5 arm64 (`2.15×` faster geomean), while staying **~5× smaller** than Hermes (`1.37 MiB` stripped vs. `6.94 MiB`) and using **~3× less peak RSS** (`3.0 MiB` vs. `9.0 MiB`).
- **No JIT means identical execution on iOS** and locked-down mobile targets, with optional **selective C11 native AOT (`ibex3c --aot`)** that compiles hot functions into standalone native code within a hard `__TEXT` budget — reaching JIT-class speed on application-shaped JS kernels at ~1/60 the binary size of Bun or Node.

### 2. Capability-secure by default, deterministic, and built for ~33 µs isolated resets
- **Zero ambient authority:** No `eval` / `new Function`, no built-in HTTP/TLS stack, and no `std::fs`. Built-in prototypes and functions are natively frozen with override-safe subclassing, `#private` fields use internal VM intrinsics unreachable from `globalThis`, and host functions are granted explicitly via revocable, GC-reclaimed `CapTable` handles.
- **Hard containment & fast reset:** Hard heap limits cover JS objects, external `ArrayBuffer`s, host strings, and property atoms (poisoning the heap on OOM so guest `try/catch` cannot swallow it). Deterministic resumable fuel (`--fuel`, `resume_with_fuel`), wall-clock deadlines, host-controlled clock/RNG, and **pooled zero-`mmap` `RealmTemplate` resets (~33 µs/reset)** let hosts run isolated turns back-to-back without remapping memory.

### 3. First-class TypeScript/JSX, zero-copy Rust sharing, and "only pay for what you use"
- **Single-parse Oxc TypeScript & JSX compiler (`ibex3c`):** Compiles `.ts`, `.tsx`, `.js`, and `.mjs` directly from the Oxc AST to verified `.ibc` bytecode with exact original `file:line:col` stack traces, classic + automatic JSX, strict CJS interop, JSON/text/bytes assets, pluggable module resolution, and static admission (`AdmitPolicy`). Strictly separated from the runtime so production binaries link **0 bytes** of compiler or Oxc.
- **Zero-copy Rust data seam (`ibex-seam`) & opt-in crates:** Share strings, pre-shaped records, and `DetachedOnReturn` byte buffers directly across Rust ↔ JS without JSON serialization (`< 1 ms` for 4,096 rows). Optional Web primitives (`ibex-web-core`), `Intl` (`ibex-intl`), profiling (`ibex-inspect`), and AOT link **0 bytes** when unused.

---

## Try It in 30 Seconds

```bash
# 1. Build the compiler (ibex3c) and minimal runtime (ibex3)
cargo build --release -p ibex-compiler-cli -p ibex-cli

# 2. Write a TypeScript file, compile to verified .ibc bytecode, and run it capped
cat <<'EOF' > /tmp/hello.ts
const greet = (name: string): string => `hello, ${name}!`;
console.log(greet("ibex3"));
EOF

./target/release/ibex3c /tmp/hello.ts -o /tmp/hello.ibc
./target/release/ibex3 --max-heap-mb 32 --fuel 100000 --print-fuel /tmp/hello.ibc
# stdout: hello, ibex3!
# stderr: fuel_spent=1
```

---

## Other Features & Capabilities

- **ES2024 Language & Module Surface:** Classes, `#private` fields/methods, `async`/`await`, generators, static-bundle lazy `import()`, acyclic top-level `await`, `import.meta`, `BigInt`, `Proxy`/`Reflect`, `Map`/`Set`/`WeakMap`/`WeakSet`/`WeakRef` (with deterministic between-turn clearing), `TypedArray`s + `DataView`, `RegExp` (lookbehind, named groups, `/u` & `\p{...}` Unicode properties), `Date`, `JSON` (`replacer`/`reviver`/`space`/`toJSON`), `structuredClone`, `queueMicrotask`.
- **Verification & Hardening Layers:**
  - **Continuously built Lean 4 semantic oracle (`formal/IbexFormal/`):** Independent Lean 4 models (`0 sorry`, built via `cd formal && lake build`) covering core ISA, verifier, GC, Shape/PIC, and CapSec, differentially tested against the live VM on every commit.
  - **Archived Harmonic Aristotle point-in-time audits (`formal/aristotle/`):** Three x86-64 release-binary code-level audits pinned to commit `4aad5cc` (archived historical audits, **not** CI gates and not built by `lake build`): `ibex-bc` verifier (6/6 core safety properties proved; 3 refuted counterexamples fixed & regression-tested in `9887d51`), `ibex-value` encoding (6/7 proved; 1 refuted non-canonical immediate fixed and sealed), and `ibex-aot` loops (3/3 concrete proofs prior to `LLP 0005.006` liveness-spill postcondition changes).
  - **Continuous off-gate assurance (`./scripts/verify-async.sh`):** Full workspace `IBEX_GC_STRESS=1` (moving GC on every allocation), Clang UBSan on AOT binaries (zero `no_sanitize` escapes), deterministic malformed `.ibc`/`IBS0` corpus fuzzing, and differential `--step-fuel 1` AOT == interpreter exact fuel parity.
- **Relocatable Heap Snapshots & PGO:** Offset32 `IBS0` snapshots (`--save-snapshot` / `--load-snapshot`) and a reproducible Clang + Rust PGO release pipeline (`./scripts/build-pgo.sh`).
- **Opt-In Extensions (0 bytes when omitted):**
  - `ibex-web-core`: zero-dependency pure-Rust `DOMException`, `TextEncoder`/`TextDecoder`, `atob`/`btoa`, WHATWG `URL`/`URLSearchParams`, `AbortController`/`AbortSignal` (with synchronous Rust abort hooks).
  - `ibex-intl`: pure-Rust `icu4x` `Intl.NumberFormat` & `Intl.DateTimeFormat`.
  - `ibex-inspect`: Chrome DevTools `.cpuprofile`, folded fuel flamegraphs, and `.heapsnapshot` export.

---

## Benchmarks

### Linux x86-64 (8 Engines — committed [`bench/results-8engine-aot-450a.json`](./bench/results-8engine-aot-450a.json), 5 samples)

Ratios are geometric means relative to Hermes (`< 1.00×` = faster than Hermes):

| Suite | `ibex3` (interp) | `ibex3-aot` | `hermes` | `static-hermes` | `quickjs` | `bun` | `bun-aot` | `node` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Boot (3)** | **0.49× (2.02×)** | **0.49× (2.05×)** | 1.00× | 1.31× | 0.88× | 3.64× | 2.89× | 5.21× |
| **App-shaped `J` kernels (8)** | **0.37× (2.71×)** | **0.20× (5.09×)** | 1.00× | 0.83× | 2.12× | 0.20× | 0.20× | 0.18× |
| **Microbenchmarks (10)** | **0.63× (1.58×)** | **0.26× (3.86×)** | 1.00× | 0.62× | 3.17× | 0.06× | 0.06× | 0.07× |
| **All 21 geomean** | **0.50× (2.01×)** | **0.25× (3.92×)** | 1.00× | 0.77× | 2.27× | 0.17× | 0.17× | 0.19× |
| **Wins vs. Hermes** | **21 / 21** | **21 / 21** | — | 17 / 21 | 3 / 21 | 18 / 21 | 18 / 21 | 17 / 21 |
| **`boot-empty` peak RSS** | **3.0 MiB** | **2.5 MiB** | 9.1 MiB | 10.5 MiB | 3.1 MiB | 31.6 MiB | 28.5 MiB | 43.5 MiB |
| **Binary size (in run)** | 0.90 MiB* | 0.86–1.04 MiB/prog† | 6.94 MiB | 3.54 MiB | 1.37 MiB | 88.5 MiB | 88.5 MiB | 116.9 MiB |

### Android arm64 (Pixel 5, Kryo 475 Prime — committed [`bench/results-android-pixel5.json`](./bench/results-android-pixel5.json), 5 samples)

| Suite | `ibex3` (interp, arm64) | `hermes` (arm64 lean) |
|---|---:|---:|
| **Boot (3)** | **0.61× (1.63× faster)** | 1.00× |
| **App-shaped `J` kernels (8)** | **0.33× (2.99× faster)** | 1.00× |
| **Microbenchmarks (10)** | **0.56× (1.79× faster)** | 1.00× |
| **All 21 geomean** | **0.47× (2.15× faster)** | 1.00× |
| **Wins vs. Hermes** | **21 / 21** | — |
| **`boot-empty` peak RSS** | **3.6 MiB** | 5.5 MiB |

*Honesty notes on the benchmarks:*
- \* The committed 8-engine JSON ran on an earlier `0.90 MiB` (`939,680` B) build; current `HEAD` stripped `target/release/ibex3` is **`1.37 MiB`** (`1,432,512` B) after adding full ES2024 builtins (`DataView`, `JSON` replacer/reviver/space, `Object.groupBy`), `CapTable`, and `RealmTemplate`.
- † `ibex3-aot` emits standalone per-program native executables linking `libibex_aot_rt.a` (`0.86–1.04 MiB` per workload in the committed run), not a shared runtime binary.
- The 8 `J` workloads in [`bench/workloads.mjs`](./bench/workloads.mjs) are **compact application-shaped JS kernels** (10–40 lines each, with 1–2 warmup iterations), not full npm libraries. Both `ibex3` and `ibex3-aot` trail Bun and Node on numeric microbenchmarks, on the all-21 geomean, and on long-running JIT-warmed compute; `ibex3-aot` ties Bun on the 8 `J` kernels while trailing Node there.
- To reproduce locally: `node bench/run.mjs --engines ibex3,ibex3-aot,node` (set `HERMES_BIN` and `HERMESC_BIN` to include Hermes).

---

## Honest Project Status

- **Maturity:** `ibex3` is days old (initial commits 2026-12-02), built primarily for Exact3 (`expo/exact3`, integration underway on a feature branch), with **no external production deployments and no independent third-party security audit yet**.
- **Security caveat:** Because `ibex3` combines `unsafe` Rust with a C dispatch loop and has only deterministic corpus fuzzing (no coverage-guided fuzzing or external audit yet), **do not rely on the VM as your sole boundary against hostile code** — run untrusted workloads inside an OS or process sandbox as well.
- **Conformance evidence (not official Test262):** Official Test262 (~45,000+ tests) has **not been run**. Current evidence is **107/107** hand-written ES2024 differential cases ([`tests/test262-core.mjs`](./tests/test262-core.mjs)), **39/39** feature suites ([`tests/conformance.mjs`](./tests/conformance.mjs)), and **5/5** hand-written library-pattern smoke tests ([`tests/real-libs.mjs`](./tests/real-libs.mjs)), all passing in interpreter, AOT+GC-stress, and AOT+UBSan modes.
- **Not built / deferred:** Obscure ECMAScript corners (exotic `Proxy` invariants, Annex B sloppy quirks, `with`, `SharedArrayBuffer`/`Atomics`, legacy `RegExp.$1`–`$9`), `async function*` / `for await..of`, cyclic static ES module imports (cyclic CJS `require()` works; cyclic static ESM fails at compile time), and `ReadableStream`.
- **Deliberate non-goals ([`rules/NOT-DOING.md`](./rules/NOT-DOING.md)):** No JIT; no built-in event loop, `fetch`, `node:*` runtime, or ambient filesystem access (hosts inject grant-gated capabilities); no pre-1.0 backwards compatibility for `.ibc`, `IBS0`, or Rust APIs.

---

## Embedding `ibex3` in Your Own Rust Project

### Prerequisites
- Rust `1.97+` (edition 2024)
- Clang (compiles `crates/ibex-vm/src/dispatch.c` and optional `--aot` outputs)

### Split build-time compilation from your runtime binary

To keep your production binary free of `ibex-compile` / Oxc, compile `.ts`/`.js` to `.ibc` at build time (via `ibex3c` or a build script pinned to the **exact same `ibex3` git revision**) and link only `ibex-vm` + `ibex-value` into your runtime binary:

```toml
# Runtime Cargo.toml — links 0 bytes of Oxc / ibex-compile / web-core / intl
[dependencies]
ibex-vm = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
ibex-value = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
# Optional zero-cost-when-omitted crates:
# ibex-web-core = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
# ibex-seam = { git = "https://github.com/expo/ibex3.git", rev = "<pinned-rev>" }
```

```rust
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};
use std::time::{Duration, Instant};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // 1. Load verified .ibc bytecode compiled ahead of time with `ibex3c`.
    let ibc = std::fs::read("app.ibc")?;

    // 2. Build a locked-down template ONCE.
    // IMPORTANT: Install any opt-in globals (`ibex_web_core::install(&mut vm)?`, etc.)
    // while `lockdown: false`, THEN call `vm.lockdown_intrinsics()` before capturing.
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 32 * 1024 * 1024,
        lockdown: false,
        ..Default::default()
    })?;
    // ibex_web_core::install(&mut vm)?; // opt-in URL, TextEncoder/Decoder, AbortController, DOMException
    vm.lockdown_intrinsics();
    let template = vm.capture_realm_template()?;

    // 3. Per-request isolated turn (~33 us zero-mmap reset) with explicit host capability.
    vm.reset_from_template(&template)?;
    vm.set_deadline(Some(Instant::now() + Duration::from_millis(500)));

    let (cap_fn, cap_slot) = vm.mint_host_cap(
        "hostLog",
        Box::new(|vm, args| {
            let msg = args.first().copied().map(|v| vm.format_value(v)).unwrap_or_default();
            println!("[host] {msg}");
            Ok(Value::UNDEFINED)
        }),
    )?;
    vm.set_global("hostLog", cap_fn)?; // or pass directly as an argument to an exported function

    let _ = vm.run_module(ibc)?;

    // GC-safe invocation of a JS function using RootScope:
    let mut scope = vm.root_scope();
    let f = scope.vm().get_global("greet");
    let h_f = scope.root(f);
    let arg_ptr = scope.vm().alloc_str("world").map_err(|_| "oom")?;
    let callee = scope.get(h_f);
    let out = scope
        .vm()
        .call_value(callee, Value::UNDEFINED, &[Value::from_string(arg_ptr)])
        .map_err(|exc| scope.vm().format_value(exc))?;
    println!("{}", scope.vm().format_value(out));
    drop(scope);

    // Revoke capability immediately after the turn (even if guest code stashed it):
    vm.revoke_cap(cap_slot);
    Ok(())
}
```

### Crate & Feature Matrix ("Only Pay For What You Use")

| Crate / Feature | How to enable | What it adds | Cost when omitted |
|---|---|---|---|
| `ibex-vm` (default) | default dependency | ES2024 core VM, GC, `RealmTemplate`, `CapTable`, fuel/deadlines | Core runtime |
| `ibex-vm` feature `intl` | `features = ["intl"]` | Pure-Rust `icu4x` `Intl.NumberFormat` / `Intl.DateTimeFormat` | 0 bytes |
| `ibex-seam` | optional crate | Zero-copy strings, pre-shaped records, `DetachedBufferScope` | 0 bytes |
| `ibex-web-core` | optional crate | `DOMException`, `TextEncoder`/`TextDecoder`, `atob`/`btoa`, `URL`, `AbortController` | 0 bytes |
| `ibex-inspect` | optional crate (or `ibex-cli --features inspect`) | `.cpuprofile`, folded fuel flamegraphs, `.heapsnapshot` | 0 bytes |
| `ibex-compile` / `ibex-aot` | build/dev-only crates | Oxc TS/JSX compiler & C11 selective AOT emitter | 0 bytes in runtime |
| `ibex-cli` features `intl`, `inspect`, `eval` | `cargo build -p ibex-cli --features ...` | CLI opt-ins (**note:** `eval` links `ibex-compile` / Oxc into `ibex3`) | 0 bytes |

---

## Using `ibex3` from AI & Coding Agents

### 1. Running JS/TS as a bounded tool (CLI recipe)
- **Always two steps:** `ibex3c <input.ts|tsx|js|mjs> -o <out.ibc>`, then `ibex3 [flags] <out.ibc>` (`ibex3` executes `.ibc` bytecode only, not raw JS/TS source).
- **Put all limit flags *before* the `.ibc` path** (flags after the path are ignored):
  ```bash
  ./target/release/ibex3c script.ts -o script.ibc
  ./target/release/ibex3 --max-heap-mb 32 --fuel 500000 --print-result script.ibc
  ```
- **Output & exit codes:**
  - `console.log(...)` / `print(...)` write to `stdout`; `--print-result` prints the module's final return value to `stdout`; `--print-fuel` and errors write to `stderr`.
  - Exit code `0` = success, `1` = runtime error / OOM / fuel exhausted / verification failure, `2` = CLI usage error.
  - Do **not** build `ibex-cli` with `--features eval` when running untrusted code, and pair with an OS sandbox for hostile inputs.
- **What is intentionally absent by default:** `fetch`, `setTimeout`/`setInterval`, `fs`, `process`, `window`/`document`, `node:*` modules, and `eval`/`new Function`. Pure computation and JSON/string/TypedArray/RegExp/Date/Math transforms work out of the box.

### 2. Agent checklist when integrating `ibex3` into a user's Rust project
- **Pin matching git revisions** across `ibex-compile` and `ibex-vm` (`.ibc` format is unstable pre-1.0).
- **Never link `ibex-compile` into production/mobile runtime targets** — keep it in a build script, dev CLI, or separate compiler crate.
- **Never hold raw `Value` or `HeapPtr32` across allocating VM calls** — moving GC relocates nursery objects; wrap multi-step calls in `vm.root_scope()` (`scope.root(...)` / `scope.get(...)`).
- **Lockdown ordering matters:** Construct `Vm` with `lockdown: false`, install `ibex_web_core::install(&mut vm)?` and any frozen host globals, then call `vm.lockdown_intrinsics()` before `vm.capture_realm_template()?`.
- **Grant host I/O only via `CapTable` (`vm.mint_host_cap`) or per-package `CapabilityResolver`** — never attach ambient host powers to `globalThis`.

---

## Developing & Contributing to `ibex3`

If you are editing `ibex3` itself, start with [`AGENTS.md`](./AGENTS.md), [`rules/RULES.md`](./rules/RULES.md), [`rules/NOT-DOING.md`](./rules/NOT-DOING.md), and the root design explainer [`llp/0000-ibex3.explainer.md`](./llp/0000-ibex3.explainer.md). Never use `git stash` across worktrees; run `cargo test --workspace`, `cargo clippy --workspace --all-targets -- -D warnings`, `node scripts/caps.mjs`, `./ref-check`, and `node scripts/issue.mjs check` before committing (and `./scripts/verify-async.sh` for full GC-stress, UBSan, and differential verification).

---

## License

MIT (declared in [`Cargo.toml`](./Cargo.toml)).
