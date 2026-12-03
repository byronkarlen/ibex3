# LLP 0006: Integrating `ibex3` as Exact3's Production JavaScript / TypeScript VM

**Type:** RFC
**Status:** Draft
**Systems:** VM, Seam, Compiler, Runtime, Host, Tooling
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-03
**Related:** LLP 0000, LLP 0001, LLP 0003, LLP 0005, LLP 0005.001, LLP 0005.003, LLP 0005.005, LLP 0005.006, LLP 0006.001, LLP 0006.002, LLP 0006.003, LLP 0006.004, LLP 0006.005

## Summary

This RFC defines the end-to-end architecture for adopting `ibex3` as Exact3's native JavaScript / TypeScript VM — replacing Exact3's provisional `js/hermes` (`.hbc`) and interim `js/runtime` (QuickJS-NG `.qjsb`) carriers behind Exact3's existing `exact_js_api::JsEngine` boundary while unifying host-mediated I/O (`fetch` and filesystem) across Rust, Contract, and TypeScript.

The design is decomposed into five focused sub-RFCs:

1. **[LLP 0006.001](./0006.001-exact3-carrier-and-zero-copy-seam.rfc.md) — `exact-js-ibex` Carrier, Containment, Prelude & Zero-Copy Value Seam:** Implements `exact_js_api::JsEngine` + `BytecodeFormat::Ibex3`, maps Exact3's `EngineConfig` and `RuntimeFault` containment contract onto `ibex3`, runs `js/prelude/src/prelude.js` unmodified, and bridges `exact_plan::Value` / `exact_js_value::Shape` zero-copy through `ibex-seam`.
2. **[LLP 0006.002](./0006.002-unified-host-io-fetch-and-fs.rfc.md) — Unified Host-Mediated `fetch`, Filesystem, Session Capabilities & Pure-Compute Web Core:** Routes all privileged I/O (`fetch` and filesystem) from Rust, Contract, and TypeScript through **one** grant-gated host layer (`exact-grants` + platform networking like Apple's `URLSession` `URLCarrier` + Exact3's confined `exact-fs`), enforces **only pay for what you use** modular linking, and keeps pure deterministic codecs (`URL`, `TextEncoder`/`TextDecoder`, `atob`/`btoa`, `DOMException`, `DataView`) opt-in with zero OS dependencies.
3. **[LLP 0006.003](./0006.003-oxc-typescript-and-module-pipeline.rfc.md) — Oxc TypeScript/JSX Pipeline, `js/admit` & Exact3 Build Integration:** Documents the already-completed single-parse Oxc AST-direct TypeScript/JSX lowering (`LLP 0005.003`) and specifies the remaining Exact3-specific deltas (automatic JSX runtime, `for await` / `async function*` for streaming `fetch`, cyclic static ES imports if required, and direct in-process `ibex-compile` integration without compiler subprocesses).
4. **[LLP 0006.004](./0006.004-npm-packages-and-module-resolution.rfc.md) — NPM Packages, Module Resolution, CJS Interop & Pay-For-What-You-Use Bundling:** Build-time `oxc_resolver` NPM/ESM/CJS/JSON resolution, static `require()` interop, fail-closed `node:*` policy, tree-shaking, and static capability/stdlib manifest emission so unused stdlib & host bridges link 0 bytes.
5. **[LLP 0006.005](./0006.005-capability-security-model.rfc.md) — Implementation of the Capability Security Model (OCap Containment + `exact-grants`):** Zero ambient authority, snapshot-baked frozen primordials, per-package/per-compartment capability isolation defeating NPM supply-chain abuse, unforgeable revocable `HostCap` handles, and five-layer defense-in-depth containment.

## Why `ibex3` Replaces Hermes & QuickJS-NG in Exact3

Exact3 currently carries two native JS backends (`js/runtime` on QuickJS-NG and `js/hermes` on Hermes) behind `exact_js_api::JsEngine`. Replacing them with `ibex3` delivers four structural wins:

- **Binary & memory footprint:** `ibex3` stripped VM is ~1.19 MiB (710 KiB iOS delta) vs Hermes 6.94 MiB, running warm workloads at 2.0×–4.5× Hermes speed and 25%–45% of Hermes RSS, with zero C++ runtime dependency.
- **Deterministic containment & replay:** Exact3 requires hard memory ceilings (`64 MiB`), runaway turn timeouts (`2,000 ms`), deterministic replay (`agent_seed` + `HostEnv` clock/tz/locale), and instant VM retirement on containment faults. `ibex3` enforces hard heap + external byte caps, deterministic fuel + wall-clock backstops, and explicit `Vm::cancel_turn` / `Vm::from_snapshot`.
- **Single Rust/Contract/TS seam:** `ibex-seam` (`HostArena`, `RecordView`, `Handle<'scope>`, `HostRoot`, `HostPromise`) eliminates JSON/C-FFI double-serialization when `exact_plan::Value` crosses into JS.
- **Native Oxc TypeScript pipeline:** `LLP 0005.003` already eliminated `oxc_codegen` and `oxc_transformer` — TypeScript compiles directly from one Oxc parse to `.ibc` with exact original `.ts` `file:line:col` stack traces (`ibex3c` is 2.8 MiB).

## Core Architectural Principle: Host-Mediated Privileged I/O + Only Pay For What You Use

Every optional capability bridge (`fetch`, `fs`, `crypto`, `intl`, `inspect`) and every pure-compute Web Core / heavy ES stdlib slice (`web-url`, `web-encoding`, `web-base64`, `web-fetch-types`, `web-streams`, `intl`, `regexp-unicode`, `eval`) is **strictly opt-in and independently linkable** (default OFF). If an Exact3 app does not grant or import `fetch`, `fs`, `Intl`, `URL`, or `ReadableStream` (as declared in `LLP 0006.004`'s static capability/stdlib manifest), **0 bytes** of that bridge or stdlib slice are linked into the shipped binary.

| Category | Examples | Where It Lives | Why |
|---|---|---|---|
| **Privileged OS / policy I/O** | `fetch` (HTTP/TLS/proxy/cache/cookies), filesystem (`read`/`write`/`stat`/`documents`), timers/event loop | **Exact3 Host Layer** (`exact-grants` + `apple/transport` `URLSession` / Android / Web carrier + `exact-fs`), exposed to JS via `HostCap` + `HostPromise` | **One** security/grant gate, **one** OS proxy/VPN/TLS/cache policy, **zero** duplicate TLS/HTTP binaries in `ibex3`, and **100% deterministic replay/mocking** shared across Rust, Contract, and TS. |
| **Session-owned deterministic inputs** | `crypto.getRandomValues` / `randomUUID` / `subtle`, `Date.now()` / timezone / locale, `console.*` | **Exact3 Session Host** (`SessionCrypto` / `AgentStream` with `entropy_draws`, `HostEnv` from `0005.005`, session console buffer) | Zero process-global state (Exact3 P12), exact replay determinism, and device-dependent entropy accounting (Exact3 E20/E1). |
| **Pure-compute Web & ES2024 APIs** | `URL`, `URLSearchParams`, `TextEncoder`/`TextDecoder`, `atob`/`btoa`, `DOMException`, `DataView`, `Headers`/`Request`/`Response` value models, `AbortController`, `structuredClone`, remaining ES2024 builtins | **Shared pure-Rust / JS Web Core** (`crates/ibex-web-core` + `ibex-vm` builtins) | No OS or security policy involved; portable, deterministic, tiny binary footprint, zero FFI per call. |

## Phased Rollout & Cutover Gates

1. **Phase 1 — Stateless `JsEngine` Parity (`LLP 0006.001` + `0006.003`):** Land `exact-js-ibex` implementing `exact_js_api::JsEngine`, pass 100% of Exact3's existing `js/api`, `js/admit`, `js/prelude`, `js/runtime`, and `js/hermes` seeded tests + parity matrix against QuickJS-NG and Hermes, and prove `<= 1.0×` Hermes cold boot, exec time, RSS, and iOS stripped binary delta.
2. **Phase 2 — Unified Host I/O & Pure-Compute Web Core (`LLP 0006.002`):** Wire JS `fetch` onto Exact3's unified `TransportCarrier` (Apple `URLSession` on iOS/macOS, platform carriers elsewhere) + `exact-grants`, wire JS filesystem onto `exact-fs` + `exact-grants`, and ship pure-compute Web Core + the 7 remaining ES2024 builtins.
3. **Phase 3 — Production Cutover & Hermes/QuickJS Retirement:** Flip Exact3's default `BytecodeFormat` from `Hermes` to `Ibex3`, run Exact3 flagship apps (`apps/caltrain`, `apps/forma-workload`, etc.) end-to-end on iOS/Android/desktop with `ibex-inspect` profiling, then retire `js/hermes-sys` and `rquickjs-sys` once zero parity gaps remain.

## Open Questions for Panel Review

1. **Networking cache & cookie policy on iOS (`URLCarrier`):** Exact3's `apple/transport/Carrier.swift` currently builds an `.ephemeral` `URLSession` with `urlCache = nil` and `httpCookieStorage = nil` for strict session isolation, while system proxy/VPN/TLS trust still come from `URLSession`. Should Exact3 expose two explicit transport profiles — **session-isolated default** (`.ephemeral`, OS proxy/VPN/TLS, no shared cookies) vs **grant-scoped shared HTTP cache** (host-managed or per-app `URLCache`, still keeping cookies/credentials isolated unless explicitly granted) — so Rust, Contract, and TS obey the exact same policy?
2. **Synchronous vs asynchronous `exact-fs` calls from JS:** Exact3's `js/api` Phase 1 is stateless one-shot calls with settled microtasks (`UnsettledMicrotask` fault if a Promise stays pending). Should TS filesystem APIs be async Promise-returning (`HostPromise` resolved by host turn driver) matching Web/Fetch, or allow synchronous bounded `exact-fs` ops (`read_bounded_file`) inside stateless one-shot turns?
3. **Where `ibex-web-core` lives:** Should pure-compute Web APIs (`URL`, `TextEncoder`/`Decoder`, `DOMException`, `Headers`/`Request`/`Response`) live as an opt-in crate in `ibex3` (`crates/ibex-web-core`) so standalone `ibex3` stays tiny and reusable, or directly inside Exact3's `js/` workspace?
4. **Snapshot vs cold `.ibc` per stateless call:** Exact3's `JsEngine::call_stateless` instantiates a fresh execution context per call (`freeze_intrinsics = true`). Should `exact-js-ibex` pre-bake a single frozen-prelude heap snapshot (`save_snapshot` -> `Vm::from_snapshot` per call, ~0.2 ms) rather than re-running `prelude.js` on every turn?
