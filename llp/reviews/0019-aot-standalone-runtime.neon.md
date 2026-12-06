# Panel Review — LLP 0016 (neon)

- **Family:** neon
- **Provider / Runtime:** Gemini / Neon (`agy -p ... --model gemini-4-neon-xhigh --effort xhigh --mode plan --sandbox`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

## Fundamental Issues (Most Serious First)

### 1. Defaulting `ibex build --release` to C11 AOT (`ibex-aot` + Clang) Solves the Wrong Bottleneck

- **The issue:** The RFC positions native C11 AOT compilation (`ibex-aot` + Clang `-O3`) as the default release mechanism for "Go for TypeScript" CLIs, MCP servers, and lightweight services.
- **Why it is fundamental:** Current benchmarks on `main` ([results-7engine-zen5-pgo.json](file:///Users/ccheever/projects/ibex3/bench/results-7engine-zen5-pgo.json), [results-m5ultra-pgo.json](file:///Users/ccheever/projects/ibex3/bench/results-m5ultra-pgo.json)) contradict the assumption that C11 AOT helps this wedge:
  - **Slower cold boot:** `.ibc` interpreter beats `ibex3-aot` on every boot workload (`boot-512str`: `2.96 ms` vs `3.87 ms` on Zen5, `6.17 ms` vs `8.30 ms` on M5 Ultra; `boot-1400str`: `3.13 ms` vs `4.06 ms`), because `register_aot_functions` ([aot_rt.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/aot_rt.rs#L55-L60)) eagerly verifies every AOT'd function at startup instead of lazily verifying on call, and AOT pages in more `.text`.
  - **Neutral or negative speed on CLI/MCP workloads:** On `j6-marked` (Markdown parsing — Phase 0 App #1), `ibex3-aot` is *slower* than the interpreter (`1.30–1.34 ms` vs `1.02 ms`). On `j3-json-1m` (JSON — MCP server hot path), the interpreter (`1.25 ms`) also beats AOT (`1.37 ms`). Large async state machines (`> 8 KiB` bytecode or `> 256` labels) are silently skipped back to the interpreter ([analyze.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-aot/src/analyze.rs#L128-L136)). AOT's `5×–60×` wins are concentrated in tight numeric/TypedArray kernels (`j7-u8-16m`, `m-loop`, `j1-*`), which typical CLIs and MCP servers rarely run.
  - **Larger binaries & severe DX/cross-compile friction:** Because AOT still embeds the full `.ibc` payload alongside native `.text` ([lib.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-aot/src/lib.rs#L218-L234)), AOT binaries are strictly larger than `.ibc`-embedded binaries — while forcing Clang, platform sysroots/`zig cc`, multi-chunk C linking, and multi-second compile latency onto every TypeScript user.
- **What to do instead:** Make `ibex build` default to **packaging verified `.ibc` + embedded VFS onto tiny prebuilt per-target runtime stubs** (no C compiler, `< 300 ms` builds, trivial `--target linux-x86_64` cross-compilation from macOS, smaller binaries, faster cold boot). Keep C11 `--aot` / `--aot-select` strictly as an **opt-in turbo flag** for compute-bound binaries that actually profile hot in numeric/TypedArray loops.

---

### 2. The "Link-Time Tree-Shaken `ibex-std-*` Staticlibs" + Import-Driven DCE Design Breaks on Rust Linking and JS Ambient Globals (with ~2× Stale Size Baselines)

- **The issue:** §3.2 and §4.1 propose compiling each `node:*` module as an isolated Rust feature/crate (`ibex-std-* staticlibs`), recording imported `node:*` modules in `.ibc` `requires`, and generating a minimal Rust/C link shim so Clang + LTO dead-strips everything unused (`0 bytes`) in `< 5 s` to produce `≤ 3.5 MiB` CLIs.
- **Why it is fundamental:** Three load-bearing assumptions fail simultaneously:
  1. **Rust `staticlib` linking impossibility:** `ibex-aot-rt` is a Rust `staticlib` ([Cargo.toml](file:///Users/ccheever/projects/ibex3/crates/ibex-aot-rt/Cargo.toml#L7-L8)) linked directly by `clang` ([lib.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-aot/src/lib.rs#L417-L433)). You cannot link multiple Rust `staticlib` crates (`ibex-std-* staticlibs`) together in Clang because each bundles its own `std`/`core`/`alloc`/allocator/panic shims and shared deps (`ibex-vm`, `tokio`), causing duplicate-symbol failures. Conversely, invoking `cargo`/`rustc` with fat LTO via a generated Rust shim breaks the `< 5 s` build gate and requires every user to install a Rust toolchain and cross targets.
  2. **Import-driven DCE fails on ambient globals and un-shaken barrels:** Real npm and WinterTC packages reference `Buffer`, `process`, `fetch`, `URL`, `crypto`, `setTimeout`, and `WebSocket` as **globals** without static `node:*` imports (false negatives → runtime breakage), while `ibex-compile` has no statement-level tree-shaking ([0006.004](file:///Users/ccheever/projects/ibex3/llp/0006.004-npm-packages-and-module-resolution.rfc.md#L63)), so importing one symbol from a barrel without `"sideEffects": false` either fails closed on an unimplemented `node:*` import or drags in `tokio`/`hyper`/`rustls`. Notably, [LLP 0006.004 §6](file:///Users/ccheever/projects/ibex3/llp/0006.004-npm-packages-and-module-resolution.rfc.md#L65-L80) already rejected inferred stdlib shrinking in favor of **explicit versioned native profiles**.
  3. **~2× stale size baselines:** LLP 0016 cites Dec 2 numbers (`0.87 MiB` runtime, `925–1,077 KiB` AOT). On current `main`, `ibex3` is already **1.81–2.19 MiB** and `boot-empty` `ibex3-aot` is **1.76–1.85 MiB** ([results-7engine-zen5-pgo.json](file:///Users/ccheever/projects/ibex3/bench/results-7engine-zen5-pgo.json#L48-L52), [results-m5ultra-pgo.json](file:///Users/ccheever/projects/ibex3/bench/results-m5ultra-pgo.json#L40-L44)) *before* `ibex-web-core`, `tokio`, `hyper`, `rustls`, or any `node:*` crate — making the `≤ 3.5 MiB` Phase 0 CLI+`fetch` gate unrealistic unless re-baselined and built under `release-size` (`opt-level = "z"`).
- **What to do instead:** Follow [LLP 0006.004](file:///Users/ccheever/projects/ibex3/llp/0006.004-npm-packages-and-module-resolution.rfc.md#L70-L75)/[LLP 0010](file:///Users/ccheever/projects/ibex3/llp/0010-shared-web-platform-architecture.rfc.md#L18-L21) with **3–4 explicit prebuilt profile stubs** (and matching prebuilt `libibex_rt_<profile>.a` archives for opt-in `--aot`): `core` (compute/WinterTC), `cli` (+FS/stdio/process/child_process/buffer/streams, zero TLS/HTTP), `net` (+`tokio`/`hyper`/`rustls`/`fetch`/`ws`), and `full` (+crypto/zlib/sqlite). Re-measure and set honest `release-size` binary caps per profile in Phase 0.

---

### 3. Conflating Two Conflicting Products (Ambient CLI Compiler vs. Capability Sandbox) When the Sandbox Already Exists

- **The issue:** LLP 0016 tries to serve both Wedge 1 ("Go for TypeScript" ambient CLIs/MCP servers running npm libraries) and Wedge 2 (capability-sandboxed multi-tenant edge/agent sandboxes with `grants.json`) from one `node:*` runtime via structural capability bridges (§3.5) and dual profiles (Fork 5A).
- **Why it is fundamental:**
  - **Wedge 2 is already largely built in `ibex3`:** [crates/ibex-agent](file:///Users/ccheever/projects/ibex3/llp/0014.002-code-mode-agent-sandbox-and-worker-protocol.rfc.md) already ships `AgentSandbox`, MCP-compatible JSON-Schema `ToolRegistry`, `EffectClass`, taint latches, `TaskBudget`, deterministic `TurnDriver`, `VmPool`, and the OS-sandboxed `ibex3-agent` NDJSON worker over `ibex-web-core` + `CapTable` + `IBS0` snapshots.
  - **The two wedges pull in opposite directions:** Real npm CLIs (`commander`, `zod`, `@modelcontextprotocol/sdk`, `glob`) expect ambient `Buffer`/`process`/`console`/`setTimeout`, Node stream semantics on `stdin`/`stdout`, V8 `Error.captureStackTrace`, mutable prototypes/polyfills, and CJS idioms — not `grants.json` or per-package `HostCap`s. Conversely, multi-tenant agent/edge sandboxes explicitly reject ambient `node:fs`/`node:child_process`/`node:process` and `tokio` bloat. Designing every `node:*` module around `grants.json` imposes high complexity for zero value to CLI users while giving sandbox users a worse security boundary than `ibex-agent`.
- **What to do instead:** Decouple them cleanly. Keep **Wedge 2 (Capability-Sandboxed Agents/Edge)** on `ibex-agent` + `ibex-web-core` (WinterTC + explicit capability tools, zero `node:*`). Scope **LLP 0016** strictly to **Wedge 1 (Standalone TypeScript CLI / Local Daemon / MCP Binary Builder)**, judged purely on npm compatibility, binary size, cold boot, and build DX. Keep host I/O behind clean Rust traits outside `ibex-vm` without forcing `grants.json` into v1 `node:*` APIs.

---

### 4. Load-Bearing Compiler/Bundler Infrastructure the RFC Claims to "Reuse" Does Not Exist on `main`

- **The issue:** §4.1 assumes `ibex-compile` already provides `oxc_resolver` npm resolution, multi-`.ibc` linkage past the 65K `u16` limit, and `.ibc` `requires` recording for `node:*` modules, scoping Phase 0 to 1–2 weeks.
- **Why it is fundamental:** None of those pieces exist in `ibex3` today:
  - `ibex-compile` has **no `oxc_resolver` dependency** ([Cargo.toml](file:///Users/ccheever/projects/ibex3/crates/ibex-compile/Cargo.toml)) — even `ibex3`'s own [bench/real-apps.mjs](file:///Users/ccheever/projects/ibex3/bench/real-apps.mjs#L55-L58) shells out to `bun` to bundle npm packages.
  - **Multi-`.ibc` graph compilation does not exist:** [resolver.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-compile/src/resolver.rs#L800-L828) lowers the entire graph into a single `.ibc` and hard-errors past 65,536 atoms or functions; `ibex-aot` and [aot_rt.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/aot_rt.rs#L27-L66) only bind one active module.
  - **No statement-level tree-shaking & strict-only CJS:** `ibex-compile` drops only `"sideEffects": false` whole modules and rejects sloppy-mode CJS, so barrel-heavy npm packages (e.g., `@modelcontextprotocol/sdk` pulling server/Express/Ajv deps) will either bloat past limits or fail closed on unreachable `node:*` imports.
  - **Closed `.ibc` profile mask & `Function` ctor under lockdown:** [manifest.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-bc/src/manifest.rs#L21-L36) hardcodes 7 Exact3 bits and rejects unknown bits ([L170-L176](file:///Users/ccheever/projects/ibex3/crates/ibex-bc/src/manifest.rs#L170-L176)); [builtin_function_ctor](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/builtins_extra.rs#L982-L1036) relies on writing `globalThis.__ibex_fn_ctor__`, which breaks when `globalThis` is locked down.
- **What to do instead:** Do not build a custom npm bundler, statement-level tree-shaker, and multi-`.ibc` linker in Phase 0. Front `ibex-compile` with an existing production JS/TS bundler (`rolldown` or `esbuild`) configured with `platform: 'node'`, externalizing the supported `node:*` specifiers, to resolve `node_modules`, lower CJS/ESM interop, and statement-level tree-shake the app into one clean ESM bundle before compiling to `.ibc`. That eliminates 90% of bundler/65K/barrel risk and makes a 1–2 week Phase 0 actually achievable.

---

### 5. "Zero Maintenance Tax on Exact3" via a Separate Repo Is an Organizational & Pre-1.0 Coupling Fiction

- **The issue:** §1, §3.1, and §8 argue that placing the runtime in a separate downstream repo (Fork 1A) imposes "0 maintenance tax" on Exact3 and bypasses `rules/NOT-DOING.md` without a trade, while committing to Tier 2 (`node:http`/`https`/`net`/`tls`/`dns`/`crypto`/`zlib`/`sqlite`/`AsyncLocalStorage`).
- **Why it is fundamental:**
  - **Technical bleed is already in the RFC:** `AsyncLocalStorage` (`async_context: Value` in `Vm` + Promise reactions, §4.2 #4), multi-`.ibc` linkage, `Function` ctor fixes, and `Error.captureStackTrace` / npm compat edge cases all touch `ibex-vm` / `ibex-compile`, contradicting Invariant 1 ("zero bleed into `ibex-vm`"). Worse, an external repo depending on `ibex-vm`/`ibex-compile`/`ibex-aot`/`ibex-web-core` creates immediate friction against [rules/NOT-DOING.md](file:///Users/ccheever/projects/ibex3/rules/NOT-DOING.md#L44-L45)'s rule that internal ABIs and crate APIs break freely pre-1.0.
  - **The "80/20 Node" treadmill:** Deno's history proved that once real npm users adopt a "80/20 Node" runtime — especially with Tier 2 (`node:http`, `node:net`, `node:tls`, `node:stream`) — the remaining 20% (`node:readline`, `node:tty`, `node:worker_threads`, Streams2/3 backpressure, `http.IncomingMessage`/`Agent` quirks, `Buffer` encoding edge cases) becomes a relentless compatibility sink competing directly for the same team's attention as Exact3.
- **What to do instead:** Treat Phase 0 strictly as a **time-boxed 1–2 week spike in a separate repo pinned to an `ibex3` git rev with a hard ban on modifying `ibex3` core crates**. Gate Phase 1 on either dedicated separate ownership *or* an explicit `rules/NOT-DOING.md` trade, and **cut Tier 2 server APIs (`node:http`/`https`/`net`/`tls`/`dns`/`AsyncLocalStorage`) out of the roadmap** unless Phase 1 proves undeniable pull (keep client `fetch`/`WebSocket` via `ibex-web-core` and, if lightweight HTTP serving is ever wanted, expose WinterTC `serve(req => res)` instead of `node:http`).

---

## Architectural Fork Decisions

1. **Fork 1 (Repository & Governance Boundary): Option 1A — Separate downstream repository** (pinned to `ibex3` git revs, with zero core `ibex3` changes during Phase 0 and an explicit ownership/`NOT-DOING.md` decision before Phase 1). Keeps Exact3's workspace compile time, mobile binary size, and 5 blocking checks strictly isolated, even though it does not eliminate opportunity cost. **Confidence: 92%**

2. **Fork 2 (Target API Scope): Narrower alternative between 2A and 2C — WinterTC (Tier 0) + Tier 1 CLI/MCP Core (`fs`, `path`, `os`, `process`, `buffer`, `events`, `url`, `util`, `timers`, `child_process`, `assert`, modern `stream`, client `fetch`), cutting Tier 2 server networking (`node:http`/`https`/`net`/`tls`/`dns`/`AsyncLocalStorage`) from the initial roadmap.** Option 2B is a trap; Option 2C forfeits the CLI/MCP wedge (and overlaps `ibex-agent`); Tier 0+1 captures the "Go for TypeScript" CLI/MCP demand without stepping into the `node:http` server compatibility sink. **Confidence: 85%**

3. **Fork 3 (Async I/O Reactor & Networking Stack): Option 3A — Single-threaded `tokio` (`current_thread`) + `hyper` + `rustls`, isolated behind the `net`/`full` runtime profile stub so `cli`-only binaries pay 0 bytes of networking/TLS.** Rolling a custom cross-platform `polling`/`mio` reactor + HTTP/2 + TLS + DNS + process/signal layer is pure undifferentiated toil. **Confidence: 88%**

4. **Fork 4 (Default Release AOT Strategy): Better alternative (Option 4C) — Default to `.ibc` bytecode packaged into prebuilt target runtime stubs (zero C compiler, `< 300 ms` builds, trivial cross-compilation, faster boot, smaller binaries), with Option 4A (selective C11 AOT via `--aot` / `--aot-select`) as an explicit opt-in mode for CPU-bound binaries.** Current `ibex3` benchmarks show `.ibc` outperforms AOT on boot and JSON/Markdown workloads without Clang/sysroot pain. **Confidence: 90%**

5. **Fork 5 (Default Security & Mutability Profile): Better alternative — Single-purpose CLI profile by default (pragmatic npm/CLI ergonomics: ambient CLI APIs, opt-in `--allow-eval`, optional `--lockdown`), keeping `--profile=sandbox` (`grants.json`, locked-down intrinsics, fuel, snapshots) in `ibex-agent` + `ibex-web-core` rather than forcing dual profiles into a `node:*` runtime.** CLIs run under the user's OS trust boundary like Go binaries, while multi-tenant sandboxes should not expose `node:*` at all. **Confidence: 82%**
