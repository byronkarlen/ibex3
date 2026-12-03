# LLP 0006: Integrating `ibex3` as Exact3's Production JavaScript / TypeScript VM

**Type:** RFC
**Status:** Accepted
**Systems:** VM, Seam, Compiler, Runtime, Host, Security, Tooling
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-03
**Revised:** 2026-12-03 (Finalized after four-family blind panel review by Neon, Astra `gpt-6.2-astra max`, Fable `claude-fable-5-2 xhigh`, and Grok `grok-4.7 xhigh` — see `llp/reviews/0006-exact3-js-vm-integration.{astra,fable,grok,neon}.md` and `llp/reviews/0006.004-005-npm-and-capsec.{astra,fable,grok,neon}.md`. Separated stateless `JsEngine::call_stateless` from stateful `JsSession` and decoupled Hermes/QuickJS retirement from async host I/O; separated compile vs execute traits for zero-compiler mobile builds; added explicit Phase 0 containment & security prerequisites; inverted "only pay for what you use" into OTA-safe versioned runtime profiles + `.ibc` `requires` checks; settled async-only `exact-fs`, two iOS `URLSession` profiles, buffered `fetch` before streaming, native `lockdown_intrinsics` + pooled `RealmTemplate` reset, compile-time lexical capability injection instead of runtime `global_obj` swapping, and `["exact", "ibex", "import", "default"]` conditions without `"browser"`.)
**Related:** LLP 0000, LLP 0001, LLP 0003, LLP 0005, LLP 0005.001, LLP 0005.003, LLP 0005.005, LLP 0005.006, LLP 0006.001, LLP 0006.002, LLP 0006.003, LLP 0006.004, LLP 0006.005

## Summary

This RFC defines the end-to-end architecture for adopting `ibex3` as Exact3's native JavaScript / TypeScript VM — replacing Exact3's provisional `js/hermes` (`.hbc`) and interim `js/runtime` (QuickJS-NG `.qjsb`) carriers behind Exact3's `exact_js_api` boundary while unifying host-mediated I/O (`fetch` and filesystem), NPM/module support, and object-capability security across Rust, Contract, and TypeScript.

The program is factored into five sub-RFCs:

1. **[LLP 0006.001](./0006.001-exact3-carrier-and-zero-copy-seam.rfc.md) — `exact-js-ibex` Carrier, Containment, Pooled Reset & Value Seam:** Separates stateless `JsEngine::call_stateless` from build-time `JsCompiler` and Phase 2 stateful `JsSession`; closes concrete Phase 0 containment/ABI gaps (`.ibc` entry-module exports ABI, `call_value_stepped` + carrier wall-clock deadline, `HostArena`/`AtomTable` memory caps, unified session RNG for `Math.random()` + `crypto`); uses native `lockdown_intrinsics` + pooled in-memory `RealmTemplate` reset; delivers JSON-free direct marshaling in Phase 1 and a Contract-row zero-copy entry point in Phase 2.
2. **[LLP 0006.002](./0006.002-unified-host-io-fetch-and-fs.rfc.md) — Unified Host-Mediated `fetch`, Filesystem, Session Journal & Opt-In Web Core:** Routes all privileged I/O (`fetch` and filesystem) from Rust, Contract, and TypeScript through **one** `exact-grants`-gated host layer (Apple `URLSession` `URLCarrier` on iOS/macOS with ephemeral default + opt-in grant-scoped `URLCache`; async-only `exact-fs` inside `JsSession`; deterministic replay delivery journal), ships bounded buffered `fetch` before streaming, and enforces OTA-safe **"only pay for what you use"** modular profiles.
3. **[LLP 0006.003](./0006.003-oxc-typescript-and-module-pipeline.rfc.md) — Oxc TypeScript/JSX Pipeline, `js/admit` & Exact3 Build Integration:** Builds on `LLP 0005.003`'s single-parse Oxc AST-direct TS/classic-JSX lowering (`ibex3c` 2.8 MiB, zero `oxc_codegen`/`oxc_transformer`), folds `js/admit` into that single Oxc parse (`AdmitPolicy`), adds `ModuleResolver` + `jsx-automatic`, and gates further compiler deltas (`async function*`/`for await`, cyclic static ESM) on measured Exact3 flagship-app corpora (`apps/caltrain`, `apps/forma-workload`).
4. **[LLP 0006.004](./0006.004-npm-packages-and-module-resolution.rfc.md) — NPM Packages, Module Resolution, CJS Interop & OTA-Safe Pay-For-What-You-Use Profiles:** Splits compiler mechanism (`ModuleResolver`, CJS strict init closures with use-site named-export reads, JSON/asset lowering) from Exact3 policy (`oxc_resolver` with `["exact", "ibex", "import", "default"]` — `"browser"` off by default — lockfile pinning, Exact3-owned `node:*` aliasing), handles the 65K monolithic `.ibc` ceiling via multi-`.ibc` linkage, and emits an `.ibc` `requires` table checked against Exact3's declared native runtime profile.
5. **[LLP 0006.005](./0006.005-capability-security-model.rfc.md) — Capability Security Model (OCap Containment + `exact-grants`):** Fixes two live VM/compiler lockdown gaps (`class.rs` `#private` internal builtins instead of `GetGlobalById("WeakMap")`, and header `FLAG_FROZEN` blocking lazy `NativeFnCell.props` mutation), keeps ONE capability-free realm `globalThis` with **compile-time lexical capability binding** (zero runtime `global_obj` swapping), binds per-package attenuated capabilities (`package_policy ∩ session_grant`) via a GC-reclaimed revocable `CapTable`, and governs package-to-package import edges against lockfile integrity.

## Settled Architectural Principles (Post-Panel)

### 1. Explicit Lifecycle Split: Stateless Compute vs Stateful Session
- **Stateless (`JsEngine::call_stateless`):** Pure one-shot compute with fresh realm isolation, `UnsettledMicrotask` if any Promise remains pending, and **no** blocking host I/O. If a stateless export needs file bytes or fetched data, Rust/Contract supplies them via `args`.
- **Stateful (`JsSession`):** Long-lived turn-driven VM owning `HostPromise`s, timers, `ExactHttpHost`, `exact-fs`, in-flight cancellation, and a deterministic **host delivery journal** recording completion order for offline replay.
- **Compile vs Execute Split:** Production iOS/Android binaries link ONLY the verified-bytecode execution carrier (`ibex-vm` + `ibex-seam` + opted-in bridges); `ibex-compile` / Oxc lives strictly behind a build/dev `JsCompiler` crate.

### 2. Host-Mediated Privileged I/O + OTA-Safe "Only Pay For What You Use"
- **`ibex3` NEVER links a TLS/HTTP stack or ambient `std::fs`.** All networking and filesystem access from Rust, Contract, and TS passes through `exact-grants` -> `ExactHttpHost` (Apple `URLSession` on iOS/macOS, platform carriers elsewhere) / `exact-fs`.
- **OTA-safe coarse runtime profiles (not fragile JS AST heuristics):** Because native mobile binaries ship via app stores while `.ibc` updates ship over the air, Exact3 declares explicit coarse opt-in native profiles at Cargo build time BEFORE compiling `ibex-vm` and baking the prelude snapshot:
  - `core` (always): `ibex-vm` + ES2024 language intrinsics (~710 KiB iOS delta, single invariant `Intrinsics` ABI)
  - `+web-core` (opt-in crate `ibex-web-core`): `DOMException`, `TextEncoder`/`TextDecoder`, `atob`/`btoa`, `URL`/`URLSearchParams`, `AbortController`
  - `+intl` (opt-in `ibex-intl` OR Exact3's existing `js/intl` — never both!)
  - `+fetch` / `+fs` / `+crypto` (independent Exact3 host capability bridges — **0 bytes** when ungranted)
  - `+inspect` / `+compile` (dev/profiling only — **0 bytes** in production mobile binaries)
  Every `.ibc` emits a static **`requires` table** verified at build and load time (`requires ⊆ target_profile`).

## Phased Rollout & Cutover Gates

1. **Phase 0 — Containment, Security & ABI Prerequisites (in `ibex3`):** Close every verified gap before Exact3 parity work: `.ibc` entry-module exports ABI, `call_value_stepped` + deadline preemption (including `charge_fuel`), `HostArena` & `AtomTable` (`charge_aux`) caps, `HostEnv` clock/RNG/console outside the heap (`Math.random()` wired to session RNG), `#private` internal `BuiltinId` lowering, `NativeFnCell` header freeze, and ES2024 intrinsics (`DataView`, `EvalError`, `URIError`, + 6 remaining `test262-core` builtins -> 107/107).
2. **Phase 1 — Stateless `JsEngine` Parity & Flagship App Opt-In (`0006.001`, `0006.003`, `0006.004`, `0006.005`):** Land `exact-js-ibex`, pass 100% of Exact3's `js/{api,admit,prelude,runtime,hermes}` seeded tests, run **`apps/caltrain` and `apps/forma-workload` on opt-in `ibex3` on iOS/Android/desktop BEFORE flipping the default** (using their real module graphs & perf numbers to gate any remaining compiler deltas), and verify rollback.
3. **Phase 2 — Flip Default & Retire Incumbents:** Switch Exact3's default stateless `BytecodeFormat` from `Hermes` to `Ibex3` and retire `js/hermes-sys` / `rquickjs-sys` once Phase 1 gates are green on all targets.
4. **Phase 3 — Stateful `JsSession` + Unified Host `fetch` & `exact-fs` (`0006.002`):** Land `JsSession`, deterministic delivery journal, buffered `ExactHttpHost` (with ephemeral default + opt-in grant-scoped `URLCache`), async `exact-fs`, and `ibex-web-core`; defer pull-based streaming `ReadableStream` / `async function*` / `for await` until a flagship app needs streaming bodies.
