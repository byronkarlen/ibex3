# LLP 0019: Standalone Single-File TypeScript CLI Runtime (Prebuilt `.ibc` Stubs & Opt-In AOT)

**Type:** RFC
**Status:** Active (Implemented and verified in opt-in workspace leaf crate `crates/ibex-standalone` per human approval on Fork 1B with explicit `rules/NOT-DOING.md` scope trade; 0 bytes in `ibex-vm`/`ibex-cli`)
**Systems:** Runtime, AOT, Compiler, Tooling, Security, WebCore
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-05
**Revised:** 2026-12-06 (Major architectural pivot after unanimous 5/5 blind Pass 1 panel review by Neon `gemini-4-neon-xhigh`, Fable `claude-fable xhigh`, Astra `gpt-6.2-astra max`, Opus `claude-opus xhigh`, and Grok `grok-4.7 xhigh` — see `llp/reviews/0019-aot-standalone-runtime.{neon,fable,astra,opus,grok}.md`: pivoted default release packaging from per-app Clang C11 AOT + per-module Rust `staticlib` DCE to **3–4 explicit prebuilt per-target runtime profile stubs + appended `.ibc` (+ optional `IBS0` snapshot)** with `--aot` / `--aot-select` strictly opt-in; decoupled Wedge 1 standalone CLIs from Wedge 2 capability sandboxes which already ship on `ibex-agent` (`LLP 0014.002`); cut Tier 2 server networking (`node:http`/`https`/`net`/`tls`/`dns`/`AsyncLocalStorage`) from the roadmap; fronted `ibex-compile` with a production JS/TS bundler (`rolldown`/`esbuild`/`bun build`) to handle `node_modules` resolution, CJS lowering, and statement-level tree-shaking; re-baselined binary sizes and boot numbers to current `main` PGO/size builds and added closest small-runtime rivals (`LLRT`, `Static Hermes`, `QuickJS`, `Javy`); replaced the "zero bleed" claim with an explicit upstream-change ledger; and inserted a mandatory **Phase −1 npm compatibility & size census** before any runtime code is written.)
**Related:** LLP 0000, LLP 0004, LLP 0005.004, LLP 0005.005, LLP 0005.006, LLP 0006.002, LLP 0006.004, LLP 0006.005, LLP 0010, LLP 0012, LLP 0013, LLP 0014

---

## 1. Summary & Panel-Converged Thesis

Can `ibex3` power a general-purpose standalone TypeScript runtime supporting the entire Node/Bun API?

**No — and attempting 100% Node/Bun parity is a trap.** Chasing full Node + Bun compatibility (N-API C++ addons, OpenSSL parity, legacy Streams 1/2/3, `node:vm`, monkey-patched HTTP internals, package manager, bundler, test runner) is a multi-year, whole-company effort that competes head-to-head against V8/JSC tier-4 optimizing JITs on long-running dynamic web servers — the exact workload where `ibex3`'s no-JIT architecture is 3×–14× behind (`m-call-method`, `m-alloc-obj4`).

After a five-seat, four-family blind panel review (`Neon`, `Fable`, `Astra`, `Opus`, `Grok`), a much sharper, simpler, and strictly scoped product hypothesis emerged:

> **Wedge 1 Only — A Single-File TypeScript CLI & Local Tool Compiler (`ibex build`)** built in a **separate downstream repository** consuming `ibex3` crates, shipping **3–4 tiny prebuilt per-target runtime profile stubs (`core`, `cli`, `net`, `full`) with appended `.ibc` bytecode (+ optional `IBS0` init snapshot)**, fronted by an existing JS/TS bundler (`rolldown`/`esbuild`), with a **corpus-driven minimal `node:*` CLI subset + WinterTC `fetch`** and **opt-in C11 `--aot` / `--aot-select`** only for CPU-bound numeric/TypedArray hot loops.

### What Changed After the Pass 1 Panel (5/5 Convergence)

| Prior Draft Assumption | Verified Reality (Panel Consensus) | Revised Design |
|---|---|---|
| Default `ibex build --release` to C11 AOT (`ibex-aot` + `clang -O3`) | **5/5 rejected.** `.ibc` beats AOT on cold boot, `j3-json-1m`, and `j6-marked`; AOT still embeds `.ibc` (strictly larger) and forces Clang + cross-sysroots onto every user. | **Prebuilt per-target runtime stubs + appended `.ibc`** (+ optional `IBS0` snapshot) by default (`< 300 ms` builds, trivial cross-compile). `--aot` / `--aot-select` opt-in only (`LLP 0005.006`). |
| Link per-app `ibex-std-*` Rust `staticlib`s via import-driven DCE | **4/5 rejected.** Multiple Rust `staticlib`s cannot link in Clang (duplicate `std`/allocator/shared deps), and npm libraries access `Buffer`/`process`/`fetch` as ambient globals without static imports. | **3–4 explicit prebuilt profile flavors** (`core`, `cli`, `net`, `full`) verified via `.ibc` `requires ⊆ profile` (`LLP 0006.004` §6). |
| Serve both ambient Node CLIs (Wedge 1) and `grants.json` sandboxes (Wedge 2) in one runtime | **5/5 rejected.** Wedge 2 already ships as `ibex-agent` (`LLP 0014.002`). Blocking CLI syscalls (`readFileSync`, `spawnSync`) break cooperative fuel/interrupts/replay; ambient npm clashes with `grants.json`. | **Strict product separation:** Wedge 2 stays on `ibex-agent` + `ibex-web-core` (zero `node:*`, async-only, OS-confined workers). LLP 0019 targets **Wedge 1 trusted CLIs only**. |
| Fund Tier 2 (`node:http`/`net`/`tls`/`dns`/`AsyncLocalStorage`) and test a Hono proxy in Phase 0 | **4/5 rejected.** Phase 0 only supplied outbound `fetch` (not inbound HTTP serving), and `ibex3` lags Bun/Node 3×–14× on method dispatch/allocation (`m-call-method`, `m-alloc-obj4`). | **Cut Tier 2 server APIs** from the roadmap. Focus on startup/size-bound CLIs and stdio/client-`fetch` tools; only revisit HTTP serving if `edge-api-hono` RPS and Phase 1 pull justify it. |
| "Reuse" `oxc_resolver` + multi-`.ibc` linkage in `ibex-compile` for a 1–2 week Phase 0 | **3/5 flagged missing on `main`.** `ibex-compile` has no `oxc_resolver`, no statement-level tree-shaking, a hard 65,536-function single-`.ibc` ceiling, and strict-mode-only ES2024/CJS. | **Front `ibex-compile` with `rolldown`/`esbuild`/`bun build`** (`platform: 'node'`, externalizing supported `node:*`) and run a **Phase −1 compile-only npm census** first. |
| "Zero bleed / zero maintenance tax" on `ibex3` via Fork 1A | **5/5 flagged fiction.** Pre-1.0 crate ABI churn plus any engine work (`builtin_function_ctor` under lockdown, sloppy CJS, multi-`.ibc` AOT) still hits `ibex3`. | Keep **Fork 1A (downstream repo pinned to `ibex3` git rev)** AND maintain an explicit **Upstream Change Ledger (§6)** where every `ibex3` change stands on its own for Exact3 or takes a `NOT-DOING.md` trade. |

### Panel Decision Record (Pass 1 — 2026-12-05)

Verbatim reviews in `llp/reviews/0019-aot-standalone-runtime.{neon,fable,astra,opus,grok}.md`:

| Fork | Neon (wt 1) | Fable (wt 2) | Astra (wt 3) | Opus (wt 4) | Grok (wt 5) | Settled Direction |
|---|---|---|---|---|---|---|
| **1 · Repo** | **1A** (92%) | **1A** + trade on core edits (70%) | **1A** (99%) | **1A** reframed (80%) | **1A** (90%) | **1B (Human override, 2026-12-06)** — Opt-in workspace leaf crate `crates/ibex-standalone` (0 bytes in `ibex-vm`/`ibex-cli`) with explicit `rules/NOT-DOING.md` carve-out + upstream-change ledger |
| **2 · API Scope** | **Tier 0+1** (cut Tier 2) (85%) | **Cut at Tier 1**, corpus-driven (70%) | **Narrower 2A**, real-CLI-driven (95%) | **Staged 2A** after census (65%) | **Pinned sync subset** + `fetch` (74%) | **Corpus-driven Tier 1 CLI subset + WinterTC `fetch`** (Tier 2 cut) |
| **3 · Reactor** | **3A** in `net` stub only (88%) | **3A** in `+net` stub only (75%) | **3A** when needed (88%) | **3A** in `net` flavor only (75%) | **3A** later; blocking CLI first (82% / 70%) | **3A (`tokio` `current_thread` + `hyper` + `rustls`) isolated to `+net` stub** (`cli` stub links 0 bytes of reactor/TLS) |
| **4 · Release AOT** | **Prebuilt `.ibc` stubs**, 4A opt-in (90%) | **Prebuilt `.ibc` stubs**, 4A opt-in (85%) | **Packaged `.ibc`**, 4A opt-in (93%) | **Prebuilt `.ibc` + `IBS0`**, AOT opt-in (80%) | **Prebuilt `.ibc`**, `--aot-select` opt-in (86%) | **5/5 Unanimous Alternative (4C):** Prebuilt per-target stubs + `.ibc` (+ optional `IBS0`); `--aot` / `--aot-select` opt-in |
| **5 · Security** | **CLI-only** (`ibex-agent` = sandbox) (82%) | **5A** one path, permissive CLI grants (75%) | **5A** host-enforced separation (99%) | **5A** CLI default; `ibex-agent` = sandbox (70%) | **Separate** CLI binary vs `ibex-agent` (85%) | **Decoupled:** Trusted CLI binary here; capability-sandboxed untrusted tenancy remains on `ibex-agent` (`LLP 0014.002`) |

---

## 2. Honest Baselines & Closest Rivals

Earlier drafts cited Dec 2 minimal-runtime figures (`0.87 MiB`, `2.37 ms`). On current `main` (full ES2024 + TypeScript + `ibex-vm` PGO `opt-level=3` builds), actual measured numbers from `bench/results-7engine-zen5-pgo.json`, `bench/results-m5ultra-pgo.json`, and `bench/results-8engine-aot-450a.json` are:

### Binary Size, Cold Boot & Idle RSS (Including Closest Small Runtimes)

| Runtime | Engine / Stack | Empty / Minimal Standalone Binary | Cold Boot (`boot-empty`) | Idle / Boot RSS | Cross-Compile UX |
|---|---|---|---|---|---|
| **`ibex3` (`.ibc`, `release` PGO)** | Custom Rust + C dispatch | **1.81–2.19 MiB** (M5 / Zen5; `release-size` smaller — see §8) | **3.54 ms** (Zen5) / **6.99 ms** (M5) | **3.8–4.4 MiB** | Prebuilt stub download |
| **`ibex3-aot` (C11 AOT)** | `ibex-vm` + Clang `-O3` | **1.76–1.85 MiB** (M5 / Zen5, single-module) | **3.64 ms** (Zen5) / **7.04 ms** (M5) | **3.7–3.9 MiB** | Needs Clang + sysroot |
| **QuickJS-ng (`qjsc`)** | QuickJS C interpreter | **1.37 MiB** (measured) | Fast (~3–5 ms) | ~3–5 MiB | C compiler |
| **Static Hermes (`shermes`)** | Hermes C++ / AOT | **3.54 MiB** (measured, `450a`) | **9.12 ms** (`450a`) | **10.5 MiB** | C++ toolchain |
| **AWS LLRT** | QuickJS + `tokio` + `hyper` + `rustls` | ~7–12 MiB (Lambda runtime) | ~10–25 ms | ~15–25 MiB | Prebuilt targets |
| **Javy** | QuickJS -> Wasmtime / WASM | ~1–2 MiB `.wasm` (requires host runtime) | Host-dependent | Host-dependent | Portable WASM |
| **Bun (`--compile`)** | JSC + Zig + BoringSSL | **59–96 MiB** (M5 / Zen5 measured) | **5.87 ms** (Zen5) / **11.36 ms** (M5) | **9.5–26 MiB** | Prebuilt stub download |
| **Deno (`compile`)** | V8 + Rust + Tokio | ~70–100 MiB | ~25–50 ms | ~35–60 MiB | Prebuilt stub download |
| **Node (SEA)** | V8 + libuv + OpenSSL | **115–117 MiB** (Zen5 measured) | **12.9 ms** (Zen5) / **39.0 ms** (M5) | **42–44 MiB** | Blob injection |
| **Go (`go build`)** | Native Go compiler | ~2–10 MiB | ~1–3 ms | ~3–8 MiB | `GOOS=... go build` |

### Honest Execution Profile (Why CLIs Fit and Long-Running Dynamic Servers Don't)

Measured on Zen5 PGO (`bench/results-7engine-zen5-pgo.json`):

| Workload | `ibex3` (`.ibc`) | `ibex3-aot` | `bun-aot` | `node` | Takeaway |
|---|---:|---:|---:|---:|---|
| `boot-512str` | **2.96 ms** | 3.87 ms | 6.17 ms | 13.15 ms | `.ibc` beats AOT & Bun/Node on startup |
| `j3-json-1m` | **1.25 ms** | 1.37 ms | 1.68 ms | 2.88 ms | `.ibc` beats AOT, Bun & Node on JSON |
| `j6-marked` | 1.02 ms | 1.30 ms | **0.30 ms** | 0.32 ms | `.ibc` beats AOT; JIT still leads 3× on regex/strings |
| `j4-schema` | 3.55 ms | 2.07 ms | 3.36 ms | **1.55 ms** | Competitive; AOT beats Bun |
| `j7-u8-16m` | 59.43 ms | **3.91 ms** | 5.77 ms | 9.37 ms | AOT shines on tight TypedArray/numeric loops |
| `m-call-method` | 7.79 ms | 3.34 ms | 0.72 ms | **0.32 ms** | JIT leads 5–10× on dense method dispatch |
| `m-alloc-obj4` | 13.29 ms | 7.51 ms | **2.10 ms** | 4.78 ms | JIT leads 3–4× on object-allocation churn |

**Strategic conclusion:** `ibex3`'s differentiation over Bun/Deno/Node is **10×–30× smaller standalone binaries, ~2×–5× lower RSS, and faster cold boot**, while beating QuickJS/LLRT/Hermes on JS execution speed (21/21 sweep over QuickJS-ng and Hermes) and offering opt-in native AOT for numeric kernels (`j7-u8-16m`). It does **not** win on throughput-bound dev tools (`esbuild`/`Biome`/`tsgo` class) or long-running megamorphic HTTP servers.

---

## 3. Target Architecture (Prebuilt `.ibc` Stubs + Bundler Frontend)

### 3.1 Build & Packaging Pipeline

```mermaid
flowchart LR
    Src["TS / JS / CJS + package.json"] --> Bundler["rolldown / esbuild / bun build (platform: node, external node:*)"]
    Bundler --> Bundle["Single tree-shaken ESM bundle + detected node:* imports"]
    Bundle --> Comp["ibex-compile -> .ibc (+ requires profile bits)"]
    Comp --> Dev["Dev: ibex run (.ibc on local stub, <5 ms)"]
    Comp --> Stub["Release default: prebuilt ibex-stub-<profile>-<target> + appended .ibc + VFS (<300 ms)"]
    Comp --> OptAot["Opt-in (--aot / --aot-select): ibex-aot C11 + Clang + libibex_rt_<profile>.a"]
```

1. **Production bundler frontend:** Instead of re-implementing `node_modules` resolution, CJS-to-ESM lowering, and statement-level tree-shaking inside `ibex-compile` (which today has no `oxc_resolver` and only whole-module `"sideEffects": false` pruning), invoke an existing fast bundler (`rolldown` or `esbuild`) configured with `platform: 'node'` and `external: [<supported node:*>]`. This handles barrel files, dual packages, and CJS wrapping up front and keeps output well inside `.ibc`'s 65,536-function budget.
2. **Prebuilt per-target runtime stubs (default release artifact):** Ship stripped `release-size` (`opt-level = "z"`) executables per `(profile, target-triple)`. `ibex build app.ts --target linux-x86_64` appends the `.ibc` payload + optional read-only embedded VFS + optional `IBS0` post-init heap snapshot trailer (`LLP 0003`) to the matching stub in `< 300 ms` — **zero Clang, zero Rust toolchain, zero cross-sysroot required**.
3. **Explicit profile flavors (no Rust `staticlib` composition):** Following `LLP 0006.004` §6 and `LLP 0010`, ship 3–4 spec-closed prebuilt profiles verified via `.ibc` `requires ⊆ profile`:
   - **`core`:** `ibex-vm` + `ibex-web-core` Tier 1 (pure compute, `URL`, `TextEncoder`, `EventTarget`, `AbortController`, `performance`). Zero OS I/O, zero reactor.
   - **`cli`:** `core` + corpus-validated Tier 1 CLI host (`node:fs` sync/async core, `node:path`, `node:os`, `node:process`, `node:buffer`, `node:events`, `node:url`, `node:util`, `node:timers`, `node:assert`, plus `node:child_process` / `node:stream` only as required by real corpus). **Zero `tokio`/`hyper`/`rustls`.**
   - **`net`:** `cli` + single-threaded `tokio` (`current_thread`) + `hyper` + `rustls` + `ibex-web-core` Tier 2/3 (`fetch`, `Request`, `Response`, `ReadableStream`, `WebSocket`).
   - **`full` (future, demand-gated):** `net` + pure-Rust `node:crypto`, `node:zlib`, `node:sqlite`.
4. **Opt-in native AOT (`--aot` / `--aot-select`):** For compute-bound CLIs with profiled hot numeric/TypedArray kernels, link `ibex-aot` C11 output against a matching prebuilt `libibex_rt_<profile>.a` archive under `LLP 0005.006`'s absolute `__TEXT` cap.

### 3.2 Product & Security Boundary (Decoupled from `ibex-agent`)

- **Wedge 1 (This RFC — Trusted Standalone CLI):** Runs under the user's OS trust boundary like a Go binary. Host I/O uses clean Rust traits in the downstream repo with honest blocking/trusted syscalls (`readFileSync`, `stdout`, `env`, `argv`). Does **not** claim cooperative mid-syscall fuel preemption, deterministic replay, or multi-tenant `grants.json` containment. Whether `cli` defaults to mutable intrinsics or locked-down intrinsics is settled empirically by the Phase −1 census (§8).
- **Wedge 2 (Already Built — Capability-Sandboxed Agents & Multi-Tenant Edge):** Remains exclusively on `crates/ibex-agent` (`LLP 0014.002`) + `ibex-web-core` (`LLP 0010`) + `grants.json` (`LLP 0013`) with OS-confined workers, async-only `HostPromise` I/O, deterministic fuel/replay, and zero ambient `node:*` modules. Note also that `TCB.md` §1 explicitly places `ibex-aot` outside the formally verified boundary, reinforcing why untrusted multi-tenant code stays on `.ibc` + `ibex-agent`.

---

## 4. Compatibility Scope & Explicit Non-Goals

- **In Scope (Corpus-Driven Tier 0 + Tier 1):**
  - **Tier 0 (Web / WinterTC):** Already implemented in `ibex-web-data` / `ibex-web-core` (`LLP 0010`), plus `fetch` transport in the `net` profile stub.
  - **Tier 1 (CLI Core — pulled in strictly from real CLI census failures):** `node:fs` (core sync + `fs/promises`), `node:path`, `node:os`, `node:process` (`argv`, `env`, `cwd`, `exit`, `stdin`/`stdout`/`stderr`, `hrtime`), `node:buffer` (over `Uint8Array`), `node:events`, `node:url`, `node:util` (`format`, `inspect`, `promisify`, `types`), `node:timers`, `node:assert`; `node:child_process` and modern `node:stream` added only if demanded by the pinned target CLI(s).
  - **Unimplemented `node:*` specifiers:** Fail closed at bundle/compile time with exact `file:line:col` diagnostics.
- **Explicitly Out of Scope (Cut from Roadmap):**
  - **Tier 2 Server Networking:** `node:http`, `node:https`, `node:net`, `node:tls`, `node:dns`, `AsyncLocalStorage` (cut unless Phase 1 proves strong pull AND `bench/real-apps.mjs` `edge-api-hono` RPS justifies it).
  - **N-API / `node-gyp` / V8 C++ native addons.**
  - **OpenSSL / libuv / default ICU bloat.**
  - **Bun proprietary APIs** (`bun install`, `bun test`, `Bun.build`, `Bun.serve`, `Bun.sql`, `Bun.ffi`).
  - **Legacy Node APIs** (`node:vm`, `node:cluster`, `node:domain`, `node:v8`, `node:inspector`, legacy Streams1 / monkey-patched `http` internals).
  - **Runtime JIT compilation.**

---

## 5. Phased Execution & Go/No-Go Gates

### Phase −1 — Compile-Only & Stubbed-Run npm Census (Days, Zero Runtime Code)
Before creating any downstream repo or writing a single line of `node:*` Rust code:
1. Measure stripped `release-size` (`opt-level = "z"`) binary size of `ibex3` on `main` vs. `bun build --compile` and `release` PGO.
2. Bundle a pinned real-world npm CLI corpus (`commander`, `zod`, `yaml`, `marked`, `semver`, `picocolors`, `hono`, `@modelcontextprotocol/sdk`, plus at least one real standalone CLI) via `bun build --target=node --external=node:*` (or `rolldown`/`esbuild`), compile each through `ibex3c`, and execute smoke tests on `ibex3` with tiny JS stubs.
3. Classify every failure by exact root cause:
   - Strict-mode ES2024 / sloppy-mode CJS / Annex B,
   - `new Function` / `eval` (e.g., Ajv schema compilation),
   - Intrinsic lockdown (`Object.prototype` / `Error.captureStackTrace` / `globalThis`),
   - `.ibc` 65,536-function or atom ceiling,
   - Missing `node:*` APIs.

**Gate:** Determines honestly whether real npm CLI graphs compile and run on `ibex3` as-is or require invasive `ibex-vm`/`ibex-compile` changes. (Measured results recorded in **§8** below.)

### Phase 0 — One Externally Maintained Real CLI (1–2 Weeks, Rev-Pinned Downstream Repo)
- Spin up a separate downstream spike repo pinned to an `ibex3` git rev (hard ban on modifying `ibex3` core crates during the spike).
- Pick **one real externally maintained TypeScript CLI**, implement only the `cli` profile stub APIs it exercises, package it as a prebuilt `.ibc` stub binary, and run its existing acceptance test suite unchanged.
- Measure: build time (`< 500 ms` stub package), stripped `release-size` binary size, cold start, RSS, and compare against `bun build --compile`, `deno compile`, Static Hermes, AWS LLRT, and Go.
- **Demand Gate:** Concrete adoption signal (e.g., maintainer willing to ship the binary, or `k` named developers replacing an existing shipped CLI) before funding Phase 1.

### Phase 1 — Standalone CLI Builder (`ibex build`)
- Ship prebuilt `core`, `cli`, and `net` stubs for `macOS arm64` and `Linux x86_64/arm64` (musl), embedded VFS (`--embed`), optional `IBS0` init snapshot, and opt-in `--aot-select`.
- Maintain a frozen top-25 CLI npm compatibility matrix with explicit known deltas.

---

## 6. Upstream Change Ledger & `rules/NOT-DOING.md` Gate

Placing the standalone runtime in a downstream repository (Fork 1A) protects `ibex3`'s 5 blocking checks, workspace compile time, and Exact3 mobile binary size, **but does not create zero coupling** while `ibex3` crate APIs break freely pre-1.0 (`rules/NOT-DOING.md`).

Every change touching `ibex3` core crates MUST be listed below and either **(a) stand on its own value for Exact3** or **(b) take an explicit trade in `rules/NOT-DOING.md`**:

| Candidate Upstream Change | Crate(s) | Needed By | Justified for Exact3? | Status |
|---|---|---|---|---|
| `MAX_CAPTURES` in `regexp.rs` (`64 -> 256`) | `ibex-vm` | `@modelcontextprotocol/sdk` (`ajv-formats` IPv6 regex has 74 capturing groups) | **Yes** (real ES2024 regex compatibility fix for Exact3 too) | Open (discovered in Phase −1) |
| `builtin_function_ctor` without writing `globalThis.__ibex_fn_ctor__` | `ibex-vm` | `--allow-eval` under lockdown | **Yes** (bug fix for `Function()` under lockdown) | Open |
| Extensible / embedder-defined profile bits in `.ibc` `requires` | `ibex-bc` | Prebuilt `cli`/`net` stub matching | **Maybe** (clean embedder extensibility; check Exact3 impact) | Deferred |
| `Error.captureStackTrace` (V8 compat helper) | `ibex-vm` | Many npm CLI packages | **Maybe** (small, optional; test in Phase −1 first) | Deferred |
| Sloppy-mode ES / Annex B / dynamic `require()` | `ibex-compile`, `ibex-vm` | Legacy CJS npm packages | **No** (contradicts `LLP 0006.004` & strict ES2024 design — requires bundler lowering or `NOT-DOING` trade) | Out of scope unless census proves unavoidable |
| Multi-`.ibc` AOT linkage | `ibex-aot`, `ibex-vm` | Opt-in `--aot` on >65K-fn apps | **Yes** (also unblocks large Exact3 apps) | Not on Phase 0 critical path |
| `AsyncLocalStorage` (`async_context` slot on `Vm` + Promise reactions) | `ibex-vm` | Tier 2 servers | **No** (cut with Tier 2) | Cut |

Per `rules/RULES.md` and `rules/NOT-DOING.md`:
- **This RFC remains a non-binding `Draft`** and is excluded from `llp/current/`.
- **"A standalone Node or Bun CLI replacement" stays on `rules/NOT-DOING.md`.** Any Phase 0 spike lives strictly in a separate rev-pinned downstream repo with zero core `ibex3` edits.

---

## 7. Open Questions (For Pass 2 Only If Phase −1 Succeeds)

1. Based on Phase −1 census data, does `cli` profile need mutable intrinsics (`lockdown = false`) by default, or do modern bundled TS CLIs run cleanly under `lockdown = true`?
2. Should `ibex-cli` packaging append `.ibc` as a Mach-O/ELF trailer (like Deno/Bun) or embed via `objcopy`/section, and how does macOS arm64 ad-hoc code signing (`codesign -s -`) behave on trailer-appended binaries?
3. What exact `release-size` (`opt-level = "z"`) binary delta does `tokio` (`current_thread`) + `hyper` + `rustls` add on macOS arm64 and Linux x86_64 musl?

---

## 8. Phase −1 Census Findings (Measured 2026-12-06, macOS arm64)

Executed against `HEAD` using `bun build --target=node --format=esm` (pure-JS `node:*` stubs + hoisted ambient `process`/`Buffer` prelude) -> `target/release/ibex3c` -> `ibex3` (`--profile release-size`), compared byte-for-byte against `node` oracle output across 4 flag combinations (`--web` default locked-down / no-eval, `--no-lockdown`, `--allow-eval`, and both).

### 8.1 Measured Stripped `release-size` (`opt-level = "z"`) Binary Sizes

| Build Artifact (macOS arm64, stripped) | Bytes | MiB | Delta vs `core` |
|---|---:|---:|---:|
| `ibex3` (`core`, default features) | 1,451,472 | **1.38 MiB** | — |
| `ibex3` (`--features web`, full WHATWG Fetch/Streams/Blob/FormData/URL/EventTarget) | 1,815,600 | **1.73 MiB** | +356 KiB |
| `ibex3` (`--features web,eval`, adding full Oxc + `ibex-compile`) | 2,714,400 | **2.59 MiB** | +1,233 KiB (+878 KiB over `web`) |
| `composite-cli` (6 npm packages) `.ibc` uncompressed / `gzip -9` | 1,626,829 / 590,090 | **1.55 / 0.56 MiB** | — |
| **Projected `ibex3-web` + gzipped `.ibc` (`composite-cli`)** | ~2,405,690 | **~2.29 MiB** | **26× smaller than Bun** |
| **`bun build --compile` (`composite-cli`, same 224 modules)** | 62,837,874 | **59.93 MiB** | baseline |

### 8.2 Real npm Package Compile & Execution Census (11 Cases, 102 Transitive Packages)

| Case (pinned npm version) | External `node:*` Imports | Bundle -> `.ibc` | Compile ms | Default (`--web`, locked down, no eval) | Root Cause / Notes |
|---|---|---:|---:|---|---|
| `zod@4.6.7` | `node:module` | 248.6 -> 588.4 KiB | 107 ms | **PASS (MATCH)** | Works under strict lockdown & no eval |
| `commander@15.1.0` | `child_process`, `events`, `fs`, `module`, `path`, `process`, `util` | 70.3 -> 149.0 KiB | 18 ms | **PASS (MATCH)** | Required `util.stripVTControlCharacters` |
| `yaml@2.9.1` | `buffer`, `module`, `process` | 230.2 -> 551.2 KiB | 77 ms | **PASS (MATCH)** | Works under strict lockdown & no eval |
| `marked@18.4.0` | `node:module` | 72.5 -> 188.5 KiB | 19 ms | **PASS (MATCH)** | Works under strict lockdown & no eval |
| `semver@7.8.6` | `node:module` | 65.4 -> 126.0 KiB | 14 ms | **PASS (MATCH)** | CJS lowered cleanly by bundler |
| `picocolors@1.1.1` | `node:module` | 4.5 -> 20.6 KiB | 5 ms | **PASS (MATCH)** | Reads ambient `process.env` at module init (must be pre-installed by stub) |
| `minimatch@11.0.10` | `node:module` | 73.7 -> 181.5 KiB | 22 ms | **PASS (MATCH)** | Works under strict lockdown & no eval |
| `yargs-parser@22.0.0` | `fs`, `module`, `path`, `util` | 34.7 -> 80.3 KiB | 13 ms | **PASS (MATCH)** | Required `path.normalize` |
| `hono@4.13.23` | `node:module` | 46.4 -> 149.5 KiB | 27 ms | **PASS (MATCH)** | Full `await app.request(...)` + `Response.json()` matched Node |
| `composite-cli` (6 pkgs, 224 mods) | `buffer`, `child_process`, `events`, `fs`, `module`, `path`, `process`, `util` | 688.9 -> 1,588.7 KiB | 552 ms | **PASS (MATCH)** | **70 ms** wall (`release`) / **94 ms** (`release-size`) cold module init |
| `@modelcontextprotocol/sdk@1.32.2` | `node:module` | 772.1 -> 1,712.7 KiB | 768 ms | **FAIL -> PASS w/ 1-regex patch** | Hit `MAX_CAPTURES = 64` (`crates/ibex-vm/src/regexp.rs:24`) on `ajv-formats`'s 74-group IPv6 regex; patching only that regex made `McpServer` + `registerTool` pass identically under lockdown & no eval (note: Ajv runtime JSON-Schema compilation on live tool calls may still need `--allow-eval` if invoked) |

### 8.3 Key Empirical Takeaways from Phase −1

1. **The strict-mode ES2024 / CJS / lockdown fear was largely disproved when fronted by a bundler:** **10/11** real npm cases (and **11/11** once `MAX_CAPTURES` > 74) compiled and matched Node **100% identically under default `lockdown = true` and zero `eval`**. Fronting `ibex-compile` with a production bundler (`bun build`/`rolldown`/`esbuild`) cleanly absorbs CJS wrapping, barrel files, and dual-package resolution.
2. **One genuine `ibex-vm` bug surfaced immediately:** `MAX_CAPTURES = 64` in `crates/ibex-vm/src/regexp.rs:24` rejects `ajv-formats`'s 74-group IPv6 regex used by `@modelcontextprotocol/sdk`. Raising `MAX_CAPTURES` (e.g. to `256` or dynamic) is a tiny, Exact3-worthy fix.
3. **Ambient globals (`process`, `Buffer`) really must be installed by the runtime stub before ESM evaluation:** Putting them in user-module code fails ESM import hoisting (`picocolors` reads `process.env` during module init), confirming the panel's critique of import-only detection.
4. **`.ibc` size & cold-init cost on large 224-module bundles justify gzipped `.ibc` + optional `IBS0` init snapshots:** Uncompressed `.ibc` was ~2.3× unminified JS (`1.55 MiB` for 6 libraries -> `576 KiB` gzipped), and cold top-level module evaluation of all 224 modules took ~70 ms (`release`). Compressing the `.ibc` payload cuts standalone binary size to **~2.3 MiB** (26× smaller than Bun's `59.93 MiB`), and an optional build-time `IBS0` post-init snapshot (`LLP 0003`) can eliminate cold module-init overhead on repeat CLI invocations.
5. **Phase −1 Verdict: GREEN** — zero sloppy-mode/Annex-B work needed in `ibex3`.

---

## 9. Phase 0 Implementation & Benchmark Results (Measured 2026-12-06, macOS arm64)

Implemented in opt-in workspace leaf crate `crates/ibex-standalone` (`0 bytes` in `ibex-vm`, `ibex-cli`, `ibex-web-core`, `ibex-aot-rt`):
- **`ibex-stub`** (`--profile release-size --no-default-features --features web-fetch`): **1.83 MiB** (`1,917,312` B) stripped single-binary runtime stub with zero parser/compiler linked, build-time AOT-compiled Tier 1 Node CLI shim (`js/node_cli_shim.js`), real OS `fs`/`path`/`process`/`stdio`/`os`/`child_process`/`util.parseArgs`/`Buffer`/`EventEmitter`/`Stream`, ES2024 + Web Core intrinsic lockdown applied before installing mutable `process`, and `IBEXBIN1` gzip trailer loader.
- **`ibex-build`**: bundles via `bun build` (`target: "node"`, `format: "esm"`, fail-closed on unsupported `node:*`), compiles in-process via `ibex_compile::compile_source`, and appends gzipped `.ibc` + 32-byte `IBEXBIN1` trailer onto `ibex-stub`.

### End-to-End Differential Parity & Head-to-Head vs. `bun build --compile`

All 9/9 differential checks passed byte-for-byte against `node` / `bun` (including `-s`, piped `stdin`, `-i`/`-o` files, `--json --single`, formatted YAML, invalid YAML exit code `1`, and written HTML output):

| Real Standalone CLI | `ibex-build` Size | `bun --compile` Size | Size Ratio | `ibex` Warm Median | `bun` Warm Median | `ibex` Peak RSS | `bun` Peak RSS | `ibex-build` Time |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`marked` CLI** *(unmodified `node_modules/marked/bin/marked.js`)* | **1.91 MiB** | 59.41 MiB | **31.0× smaller** | **22.5 ms** | 28.7 ms | **11.5 MiB** | 20.6 MiB (**1.8× less**) | **155 ms** |
| **`yaml` CLI** *(unmodified `node_modules/yaml/bin.mjs`)* | **2.03 MiB** | 59.56 MiB | **29.3× smaller** | 34.8 ms | 29.6 ms | **13.0 MiB** | 23.9 MiB (**1.8× less**) | **301 ms** |
| **`doclint.ts`** *(6 npm pkgs: `commander`+`zod`+`yaml`+`marked`+`semver`+`picocolors`+`fs`, 224 mods)* | **2.39 MiB** | 59.94 MiB | **25.1× smaller** | 83.3 ms *(cold module init)* | 43.1 ms | **23.9 MiB** | 31.3 MiB (**1.3× less**) | **1,286 ms** |

**Key Phase 0 learnings:**
1. Prebuilt `.ibc` stubs + gzip trailer beat `bun build --compile` by **25×–31× on binary size**, **1.3×–1.8× on peak RSS**, and beat `bun` on warm execution latency for `marked` CLI (`22.5 ms` vs `28.7 ms`) with zero Clang dependency and `155–301 ms` build times on `marked`/`yaml`.
2. Applying `lockdown_web_core(vm)` *before* installing `process`/`Buffer` kept ES2024 and Web Core prototypes 100% locked down while letting unmodified CLIs mutate `process.title` (`marked`) and `process.exitCode` (`yaml`).
3. Next high-leverage optimization for large 224-module CLIs (`doclint.ts` `83 ms` cold init): optional build-time `IBS0` post-init snapshot trailer (`LLP 0003`) to collapse module-init latency, plus Mach-O section embedding + `codesign` for notarized macOS distribution.

---

## 10. Phase 0.5 Upgrades, Panel 2 Decision Record (Node API Matrix & Rust vs. OS Net Stack) & Implementation (2026-12-06)

### 10.1 Panel 2 Synthesis (5-Seat / 4-Family Blind Review)

Verbatim reviews in `llp/reviews/0019-node-api-and-net-stack.{neon,fable,astra,opus,grok}.md`:

| Question | Neon (wt 1) | Fable (wt 2) | Astra (wt 3) | Opus (wt 4) | Grok (wt 5) | Settled Decision |
|---|---|---|---|---|---|---|
| **A · Node API Matrix** | Unified EventLoop + live stdin + errno + zlib + lightweight crypto in `cli`; `fetch` in `+net`; cut server/ALS/workers (88%) | Unified EventLoop + live stdin + errno + async spawn + readline + zlib + hash crypto in `cli`; cut server/ALS/workers (80%) | Live open-pipe EventLoop (97%) + small defaults (91%) + opt-in `+net`/`+crypto`/`+sqlite` (85%); cut server/ALS/workers (98%) | Unified EventLoop + live stdin + errno + readline + zlib + hash crypto in `cli`; 3 nested stubs (75%) | Parked loop + non-EOF stdin + zlib + opt-in crypto/sqlite; cut server/ALS/workers (80%) | **Unified std-only `EventLoop` + modular pay-for-what-you-use Cargo features (`zlib`, `crypto`, `net`) + 3 prebuilt stub tiers (`cli` ⊂ `cli+crypto` ⊂ `net`)** |
| **B · Networking Stack** | **B1-tokio/hyper** (91%) | **B1-ureq** (60%; B1 > B2/B3 90%) | **B1-tokio/hyper** (90%) | **B1-ureq** (70%) | **B1-tokio/hyper** (76%) | **5/5 Unanimous B1 (Pure-Rust + `rustls` + OS CA verifier), 3–2 Weighted Winner: `B1-tokio/hyper`** |

**Why Pure-Rust (`B1-tokio/hyper` + `rustls` `ring` + `rustls-platform-verifier`) won 5/5 over OS networking (`B2`/`B3`) for standalone CLIs:**
- Unlike Exact3 on iOS, standalone CLIs target static Linux musl / Alpine / distroless containers where system `libcurl`/`libssl` (`B2`) breaks single-file portability.
- Hybrid `NSURLSession`/`WinHTTP`/`rustls` (`B3`) triples Fetch redirect/streaming/cancellation complexity, `NSURLSession` ignores `HTTP_PROXY`/`HTTPS_PROXY` env vars and diverges from Fetch cache/cookie rules, and saves size only on macOS/Windows (not Linux).
- `rustls-platform-verifier` still gives native macOS `Security.framework` / Windows `CryptoAPI` / Linux system CA trust (picking up corporate MITM roots) with zero root-table bloat, while honoring `HTTP_PROXY`/`HTTPS_PROXY`/`ALL_PROXY`/`NO_PROXY` env vars (including HTTPS `CONNECT` tunneling).

### 10.2 Implemented & Measured Results (2026-12-06, macOS arm64)

1. **`MAX_CAPTURES = 512`** (`crates/ibex-vm/src/regexp.rs:24`) + **unified `EventLoop` + live incremental `stdin` + `Buffer.prototype.indexOf/subarray`**:
   - **Unmodified `@modelcontextprotocol/sdk@1.32.2` (`McpServer` + `StdioServerTransport`)** built into a **2.62 MiB** single-file executable passed live open-pipe JSON-RPC `initialize` -> `tools/list` -> `tools/call` (`19 + 23 = 42`) -> clean EOF exit `0`!
2. **`--snapshot` (`IBS0` post-init snapshot trailer + `osInfo`/`argv`/`env`/`ttySize` live refresh + live-handle guard)**:
   - 6-package `doclint.ts` (224 modules): **2.75 MiB** (`gzip`) / **29.5 ms** median (**21.8× smaller AND faster than `bun build --compile`** at `59.94 MiB / 33.7 ms`); **4.45 MiB** (`--no-gzip`) / **24.7 ms** median (**1.36× faster than Bun**).
3. **Modular pay-for-what-you-use `crates/ibex-standalone` (`src/vfs.rs`, `src/trailer.rs`, `src/host/{mod,event_loop,fs_ops,proc_ops,zlib_ops,crypto_ops,net_ops,ws_ops}.rs` + 4 modular AOT `.ibc` JS shims, all < 400 lines):**
   - **Measured stripped `release-size` stubs (macOS arm64, `./scripts/build-standalone-stubs.sh`):**
     - `ibex-stub-cli` (`web-fetch,zlib` + unified EventLoop + real timers/ref/unref + live stdin + async `spawn` + real `SIGINT`/`SIGTERM` self-pipe + `InterruptHandle` + TTY `setRawMode` + `readline.emitKeypressEvents` + embedded VFS + faithful Node `err.code` + `fs` fd APIs `open`/`read`/`write`/`close`/`fstat` + `mkdtemp`/`chmod`/`symlink`/`readlink`/`readdir` `withFileTypes`/`recursive` + `fs` streams + `querystring` + `perf_hooks` + `stream/web` + `stream/promises` + real `assert.deepStrictEqual` + `node:zlib` sync/callback/Transform streams): **2.05 MiB**.
     - `ibex-stub-crypto` (`+crypto` pure-Rust `node:crypto` + `crypto.subtle` SHA-1/256/384/512, HMAC, PBKDF2, HKDF, AES, CSPRNG): **2.14 MiB** (**+95 KiB**).
     - `ibex-stub-net` (`+net` lazily spawned `tokio` `current_thread` + `hyper` HTTP/1.1 + `rustls` `ring` + `rustls-platform-verifier` + `SSL_CERT_FILE`/`NODE_EXTRA_CA_CERTS` + proxy `CONNECT` + Fetch redirects + gzip/deflate + wire-level streaming `Response.body` + `AbortSignal` cancel + `tokio-tungstenite` `WebSocket` client): **3.09 MiB**.
   - **Packager & Dev UX (`ibex-build`):** Auto-profile selection (`--profile auto|cli|crypto|net`, fail-closed when forced profile is insufficient), `--embed <src>[=<mount>]` read-only VFS (`/$ibex/...`), `--snapshot` (`IBS0`), and `ibex-build run <entry.ts> [-- args...]` instant dev loop.
   - **End-to-end live verification:**
     - Live `+net` `fetch()` (`2.88–3.09 MiB` binary): 302 redirect + gzip JSON, chunked wire-level streaming `Response.body.getReader()`, `AbortController` cancelling a 2s stalled server in `49 ms` (`AbortError`), and live `https://example.com` TLS via macOS `Security.framework`.
     - Live `WebSocket` client (`3.09 MiB`, built in `60 ms`): echo round-trip + clean close `1000`.
     - Live `SIGINT` delivery (`2.05 MiB`, built in `58 ms`): caught cleanly by `process.on("SIGINT", ...)` with exit `0`.
     - Live `--embed` VFS + `node:crypto` auto-profile (`2.14 MiB`) + fail-closed `--profile cli` rejection + `ibex-build run` dev loop all passed.

---

## 11. Phase 1–2 Upgrades: Zero-`bun` Multi-File Native Compiler, Opt-In `node:sqlite`, `--aot` C11 Tier & CI Stubs (2026-12-06)

1. **Zero-`bun` Multi-File & `node_modules` Native Compiler (`crates/ibex-standalone/src/native_resolver.rs`):**
   - Backed directly by `oxc_resolver` (`11.x`) + `ibex_compile::compile_with_resolver` (Oxc AST), resolving relative (`./`, `../`), absolute (`/`), directory `index.*`, TypeScript `.js -> .ts` imports, `.json`, CJS `.js` interop, `package.json` `exports`/`imports`, bare `node_modules` packages, and Tier 1 `node:*` shims completely in-process with zero `bun` subprocess (`--bundler auto|native|bun`).
   - Measured with `PATH=/usr/bin:/bin`: unmodified `marked` CLI builds in **44 ms** (down from 155 ms); `ibex-http` (`commander` npm + TS) builds in **29 ms**; 5-file TypeScript+ESM `ibex-workbench` compiles + snapshots in **19 ms**; 222 KiB multi-file `cdc` builds in **42 ms**.
2. **Opt-In `node:sqlite` (`DatabaseSync` / `StatementSync`, `--features sqlite`):**
   - Implemented in `crates/ibex-standalone/src/host/sqlite_ops.rs` + `js/cli_sqlite.js` (bundled `rusqlite` `0.32`, **0 bytes** in `ibex-stub-cli`/`crypto`/`net`/`ibex-vm`/`ibex-cli`).
   - Supports `:memory:` & file DBs (`readOnly`), `exec`, `prepare` -> `run` / `get` / `all` / `iterate` with positional `?` and named `:name`/`@name`/`$name` parameters, `BLOB` (`Uint8Array`), `NULL`, `isOpen`, `close`.
   - `ibex-stub-sqlite`: **3.95 MiB** stripped (`web-fetch,zlib,crypto,net,sqlite`); `FLAG_SQLITE` fail-closed check in `ibex-stub`.
3. **Opt-In `--aot` Native C11 CLI Tier (`LLP 0019` Phase 2):**
   - Added opt-in staticlib runtime `crates/ibex-standalone-aot-rt` (`libibex_standalone_aot_rt.a`) anchoring `ibex_standalone_aot_main` + `ibex_slow_*` symbols.
   - `ibex-build --aot <entry.ts> -o <bin>` lowers `.ibc` via `ibex_aot::emit_c_module_with_options` -> Clang `-O3` -> dead-stripped native Mach-O/ELF binary.
   - Measured on CPU-bound sieve+fib CLI: `ibex-build --aot` **55.0 ms** wall-clock (**1.42× faster** than `ibex` interp `78.3 ms`, beating `node` `67.8 ms`; **3.28 MiB** binary).
4. **Cross-Target CI Stub Release Workflow (`.github/workflows/standalone-stubs.yml`) & `ibex-build stubs pull|list`:**
   - Builds, tests, clippy-lints, smoke-tests (zero-`bun` + `--aot`), and archives `ibex-stub-{cli,crypto,net,sqlite}`, `libibex_standalone_aot_rt.a`, `ibex-build`, and `SHA256SUMS.txt` across `macos-arm64`, `linux-x64`, and `linux-arm64` (publishing GitHub Releases on `standalone-v*` tags).
   - `ibex-build stubs pull <target|host>` downloads the release archive, verifies `SHA256SUMS.txt` via SHA-256, and installs into `~/.ibex/stubs/<target>/` for one-command cross-packaging (`ibex-build app.ts --target linux-x64 -o app`).
