# LLP 0010: Clean Shared Web Platform Architecture (Rust · Contract · TypeScript)

**Type:** RFC
**Status:** Active (Implemented and verified across Layers 0–3 in `ibex3` and `exact3`; blind 4-family panel review in `llp/reviews/0010-shared-web-platform-architecture.{neon,fable,astra,grok}.md` + post-implementation two-model blind code review by Fable & Astra)
**Systems:** WebData, WebCore, VM, Compiler, Host, Seam, Runtime
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-04
**Revised:** 2026-12-04 (Incorporated all 4-family blind panel findings: eliminated Rust-side handle tables for pure data — `Headers`/`FormData` live in the GC heap and `Blob` bytes live in GC-owned `ArrayBuffer`/external payloads while `ibex-web-data` provides shared pure-Rust structs + borrowed-slice validators/codecs; switched `#private` brand storage to O(1) non-interned hidden atoms alongside post-fixpoint `WeakMap` compaction in `gc.rs`; collapsed 6 combinatorial flags into 3 spec-closed profile tiers `core`, `web-fetch`, `websocket` plus orthogonal host-bridge features; made `HttpTransport::execute_hop` strictly single-hop with Fetch §4.4 redirect loop & per-hop grant admission in `ExactHttpHost`; added stable named `ExternalNative` rebinding in `IBS0` and `PROP_ACCESSOR` freezing in `freeze_intrinsic`; specified full `[[Call]]` / `CallSuper` / `CallSuperSpread` / `CallArgc` ABI updates across interpreter, `Vm::call_value`, and AOT; made `HostEnv.time_origin_ms` explicit and separate from `HostClock::Fixed` advances; and specified non-blocking `WsTransport` polling with `(turn_id, ws_id, seq)` journal framing.)
**Related:** LLP 0000, LLP 0005.001, LLP 0005.005, LLP 0006, LLP 0006.002, LLP 0006.005, LLP 0007, LLP 0009

## Summary

This RFC defines the **Clean Shared Architecture** for Web-standard data types, codecs, event/stream primitives, and host I/O across **Rust**, **Exact3 Contract**, and **TypeScript/JS (`ibex3`)**, satisfying three strict invariants:

1. **One shared pure-Rust Web data & codec core (`crates/ibex-web-data`):** Zero dependency on `ibex-vm`, `ibex-heap`, TLS, HTTP, or `std::fs`. Provides both ergonomic Rust structs (`SharedBytes`, `Headers`, `Blob`, `File`, `FormData`, `HttpMethod`, `HttpRequest`, `HttpResponse`, `WsUrl`/`WsCloseCode`/`WsFrame`) AND borrowed-slice validators/codecs (RFC 9110 header name/value checks, `Blob.type` sanitization, RFC 7578 `multipart/form-data` & `application/x-www-form-urlencoded` codecs, HTTP method/status checks, RFC 6455 WebSocket validation). Rust app code, Exact3 Contract (`engine/core-data`/`core-fetch`), and TypeScript (`ibex-web-core` / `exact3/js/ibex-session`) all share **one** spec-compliant implementation.
   - **Honest byte-copy contract:** Immutable `SharedBytes` (`Arc<[u8]>` + O(1) `(offset, len)` slicing) is zero-copy for routing, Rust/seam sharing, and `Blob.slice()`. Writable JS boundaries follow Web spec isolation (`new Blob([view])` snapshots `view` so mutating `view[0]` never mutates the `Blob`; `blob.arrayBuffer()` returns an independent writable `ArrayBuffer`), and Contract's `exact_core_data::HttpRequest` (`Vec<u8>`) converts cleanly at the adapter boundary without coupling `exact-core-data` to `ibex3`.
2. **Strict "Only Pay For What You Use" modularity (`LLP 0006.002`):** Default `ibex-vm` / `ibex-cli` links **0 bytes** of `ibex-web-data`, `ibex-web-core`, HTTP, Streams, FS, or WebSocket. Web JS surfaces are organized into **3 spec-closed, versioned profile tiers** (1 unique bit per tier in `crates/ibex-bc/src/manifest.rs`, each Cargo-feature-gated and installed via its own `install_*` function), orthogonal to Exact3's host I/O features (`+fetch`, `+fs`, `+ws`):
   - **Tier 1 — `core` (`PROFILE_WEB_CORE`):** `DOMException`, `TextEncoder`/`TextDecoder`, `atob`/`btoa`, `URL`/`URLSearchParams`, `Event`/`CustomEvent`/`EventTarget`, `AbortController`/`AbortSignal`, `Performance`/`performance`.
   - **Tier 2 — `web-fetch` (`PROFILE_WEB_FETCH`, implies `core`):** Spec-closed bundle of `Headers`, `Blob`, `File`, `FormData`, full WHATWG Streams (`ReadableStream`, `WritableStream`, `TransformStream`, default + BYOB readers, `tee()`, `pipeTo`/`pipeThrough`, queuing strategies), `Request`, and `Response`. Because Streams + Blob + FormData + Headers ship together in one spec-closed tier, `Response.body` is ALWAYS a real `ReadableStream`, `Blob.stream()` ALWAYS works, and `res.blob()` / `res.formData()` ALWAYS work — zero partial-API feature-detection bugs, and **0 bytes** for apps that don't enable `web-fetch`!
   - **Tier 3 — `websocket` (`PROFILE_WS`, implies `core`):** `WebSocket extends EventTarget`, `MessageEvent`, `CloseEvent` (supports `"arraybuffer"` binary frames always, plus `"blob"` seamlessly when `web-fetch` is also installed).
3. **All pure-data JS objects live in the GC heap (zero leaking Rust handle tables!):** `Headers`, `FormData`, `Blob`/`File`, `Request`/`Response`, `Streams`, and `EventTarget` store their state in GC-managed JS objects and GC-owned `ArrayBuffer` / `ExternalPayload` buffers — automatically charged to `max_heap_bytes`, swept by GC, cloned by `RealmTemplate`, and serialized by `IBS0`. Only transient **live host I/O resources** (abort hooks, open `WebSocket` connections) live in concrete per-`Vm` host tables that reset empty and cause `capture_realm_template` / `save_snapshot` to **fail closed** if non-empty.

---

## Panel Decision Record (4-Family Blind Review — Unanimous Convergence)

Verbatim reviews in `llp/reviews/0010-shared-web-platform-architecture.{neon,fable,astra,grok}.md`:

1. **4/4 Agreed — No Rust-side handle tables for pure data (`Blob`/`Headers`/`FormData`):** Storing pure data in an opaque `Box<dyn Any>` handle table leaks memory on GC, bypasses `max_heap_bytes`, and dangles after `RealmTemplate` / `IBS0` restore. **Fix:** Store pure data in the GC heap (`#private` JS slots + GC-owned `ArrayBuffer`/external payloads); `ibex-web-data` provides pure-Rust structs + borrowed-slice codecs; keep only live abort hooks / open sockets in a concrete per-`Vm` table that fails closed on capture/snapshot.
2. **3/4 Agreed (Astra, Neon, Grok) — Strictly single-hop `HttpTransport::execute_hop`:** Auto-redirecting carriers send unauthorized requests before `resp.url` is checked. **Fix:** Single-hop `execute_hop(&mut self, req, max_bytes)` returning raw `3xx` + `Location` (matching Apple's `Carrier.swift:314–328`); `ExactHttpHost` runs the Fetch §4.4 redirect loop (20-hop cap, `follow`/`error`/`manual`, per-hop `exact-grants` check BEFORE sending, cross-origin `Authorization`/`Cookie` stripping, `301`/`302`/`303` rewrite), and `HttpResponse.body: Option<SharedBytes>` separates null body from 0-byte body.
3. **3/4 Agreed (Fable, Astra, Neon) — Spec-closed profile tiers + `IBS0` `ExternalNative` names + `freeze_intrinsic` accessors:** Collapse 6 combinatorial flags into 3 spec-closed tiers (`core`, `web-fetch`, `websocket`), keep `PROFILE_FETCH` strictly for host networking, key `register_external_native` by stable string name persisted in `IBS0`, and freeze `PROP_ACCESSOR` getters/setters in `freeze_intrinsic`.
4. **3/4 Agreed (Fable, Neon, Grok) — O(1) `#private` storage + post-fixpoint `WeakMap` compaction + complete `[[Call]]`/`CallSuper`/`CallArgc` ABI:** Lower `#private` fields to O(1) non-interned hidden atoms (never returned by string-to-atom lookup, skipped by `ownKeys`/Proxy/JSON, O(1) PIC'd, template/snapshot-safe) AND fix `clear_dead_weak_entries` post-fixpoint compaction (`ea.len = live * step`, `header.extra = live`); enforce `FUNC_FLAG_CLASS_CTOR` across `OP_CALL`/`OP_CALL0..3`/AOT/`Vm::call_value`; wire `super()` AND `compile_derived_empty_ctor` AND `super(...spread)` to this-preserving `CallSuper`/`CallSuperSpread`; thread real `argc` across interpreter + AOT (`IBEX_AOT_ABI_VERSION` bump, leaving `call_len` untouched).
5. **Fable + Neon + Grok — Explicit `HostEnv.time_origin_ms` & Non-Blocking `WsTransport`:** `HostEnv.time_origin_ms: Option<f64>` is set explicitly by the session driver (never reset when advancing `HostClock::Fixed`); `WsTransport` is non-blocking/event-polling (`connect`, `send`, `close`, `poll_events`, `open_count`), journaled by `(turn_id, ws_id, seq)`, bound to `RevocationEpoch`, and never touches the GC heap off-thread.

---

## Layer 0: VM & Compiler Prerequisites (`ibex-heap`, `ibex-bc`, `ibex-vm`, `ibex-compile`, `ibex-aot`)

1. **O(1) Unforgeable `#private` Slots (`crates/ibex-vm/src/{modules_rt.rs,object.rs,shape.rs}` + `ibex-heap`):**
   - Add `AtomTable::alloc_private_atom(&mut self) -> u32`: allocates a unique atom ID that is **never inserted into `AtomTable::str_to_id`** (unforgeable — no JS string, `"\0#..."` key, `Symbol`, or `Reflect.ownKeys` can ever resolve or enumerate it!).
   - Lower `PrivateBrandInit` / `PrivateBrandGet` in `modules_rt.rs` to store the private record directly in an own hidden slot keyed by the class's unforgeable private atom (instead of linear-scanning a `WeakMap`) — **O(1) lookup, zero ephemeron overhead, zero GC leak, automatic `RealmTemplate` & `IBS0` survival!**
   - **Also** fix `clear_dead_weak_entries` in `crates/ibex-heap/src/gc.rs` so ordinary JS `WeakMap`/`WeakSet`s compact live entries in-place **after** both minor and major ephemeron fixpoints, updating `ea.len = live_entries * step` and `header.extra = live_entries`.
2. **GC-Traced `web_slots` + Concrete Per-`Vm` Host Hook Table (`crates/ibex-vm/src/{vm.rs,realm_template.rs,snapshot.rs}`):**
   - Add `web_slots: [Value; 4]` (default `Value::UNDEFINED`, traced in `visit_roots`, relocated in `RealmTemplate`, serialized in `IBS0`) for realm-lifetime internal JS bridges (`0`: `core` abort/event bridge, `1`: `web-fetch` headers/response/stream bridge, `2`: `websocket` bridge, `3`: reserved).
   - Store a concrete `AbortHookTable` directly on `Vm` (empty `BTreeMap` — 0 heap allocs when unused; cleared on `Vm::drop` and `Vm::reset_from_template_with_root`; `capture_realm_template` and `save_snapshot` fail closed with `VmError::Internal`/`Verify` if any abort hooks are live!).
   - Keep `register_abort_hook(vm: &Vm, signal: Value, hook)` and `is_signal_aborted(vm: &Vm, signal: Value) -> bool` **100% non-executing on `&Vm`** by storing the `AbortSignal`'s `(signal_id, aborted)` in a dedicated unforgeable private atom slot created at `install(vm)` and saved in `VmRoots::abort_signal_atom: u32` (direct `read_own_slot(&Vm, ...)` — O(1), zero JS reentry, zero GC, zero fuel, unforgeable!).
3. **Stable Named `ExternalNative` in `IBS0` + `freeze_intrinsic` Accessor Lockdown (`builtins.rs`, `snapshot.rs`, `object.rs`):**
   - Add `register_named_external_native(name: &'static str, f: ExternalNativeFn) -> u16` (keeping stable names like `"ibex-web-core"`, `"exact-crypto"`, etc.), serialize active `(mod_id -> name)` mappings in `IBS0`, and rebind (failing closed if missing) on `restore_snapshot`.
   - In `freeze_intrinsic` (`crates/ibex-vm/src/object.rs`), freeze getter and setter callables on `PROP_ACCESSOR` slots so WebIDL getters/setters on AOT `.ibc` prototypes are locked down under OCap `lockdown_intrinsics`.
4. **Explicit `HostEnv::time_origin_ms` & Monotonic `perf_now_ms()` (`host.rs`, `vm.rs`, `realm_template.rs`):**
   - Add `pub time_origin_ms: Option<f64>` to `HostEnv` (set explicitly by deterministic session drivers like `IbexSession`; left `None` for wall-clock `HostClock::System`).
   - On `Vm`: `system_origin_ms: Option<f64>`, `start_instant: Instant`, `last_perf_now_ms: f64` — reset on `Vm::reset_from_template_with_root` (so pooled wall-clock realms get fresh origins without touching `HostClock::Callback`!).
   - `vm.time_origin_ms()`: returns `host_env.time_origin_ms` if `Some`, else lazily captures `host_env.clock.now_ms() as f64` into `system_origin_ms`.
   - `vm.perf_now_ms()`: for `HostClock::System`, monotonic `start_instant.elapsed().as_secs_f64() * 1000.0` clamped via `last_perf_now_ms`; for `HostClock::Fixed` / `HostClock::Callback`, `(host_env.clock.now_ms() as f64 - vm.time_origin_ms()).max(0.0)` clamped via `last_perf_now_ms` — advancing `HostClock::Fixed(t2)` smoothly advances `perf_now_ms()` without resetting `timeOrigin`!
5. **Class `[[Call]]` Guard, `CallSuper`/`CallSuperSpread`, True `CallArgc`, and `for await...of` / `async function*` (`ibex-bc`, `ibex-compile`, `ibex-vm`, `ibex-aot`):**
   - Add `FUNC_FLAG_CLASS_CTOR` (`0x01`) on `FunctionTemplate::flags`, propagated to `FuncExecMeta::flags` (lockstep in `abi.rs`, `dispatch_abi.h`, `dispatch.c`, `ibex-aot`, bumping `IBEX_AOT_ABI_VERSION`).
   - Reject `[[Call]]` on `FUNC_FLAG_CLASS_CTOR` closures in `TRY_CALL_CLOSURE` (`OP_CALL`, `OP_CALL0..3`), AOT call sites (disabling `fast_leaf` for class ctors and `CallArgc` functions), and `Vm::call_value` (`Function.prototype.call`/`apply`/`bind`, `Reflect.apply`).
   - Split `Vm::construct_closure` (this-preserving) from `Vm::call_value`; add `Opcode::CallSuper` and `Opcode::CallSuperSpread` (or internal `BuiltinId::CallSuper` / `CallSuperSpread` that invokes `Vm::construct_closure` with existing `raw_this`), wired for BOTH `emit_super_call` (normal + spread) AND `compile_derived_empty_ctor`.
   - Store `argc: u16` on `CallFrame` (leaving `call_len` untouched!) across interpreter, `Vm::enter_closure_inner`, and AOT call sites; expose `BuiltinId::CallArgc` so cross-module `.ibc` calls accurately check required WebIDL argument counts (`new Event()` -> `TypeError`).
   - Implement `for await...of` (checking `[Symbol.asyncIterator]` -> `[Symbol.iterator]`, `await`ing `.next()` and `.return()`) and `async function*` generators in `ibex-compile` + `ibex-vm` so `for await (const chunk of res.body)` works natively!
6. **Profile Bits in `crates/ibex-bc/src/manifest.rs`:**
   - Register distinct, non-overlapping bits: `PROFILE_WEB_CORE = 1 << 0`, `PROFILE_INTL = 1 << 1`, `PROFILE_FETCH = 1 << 2` *(host HTTP capability)*, `PROFILE_FS = 1 << 3` *(host FS capability)*, `PROFILE_WEB_FETCH = 1 << 4` *(spec-closed Headers+Blob+File+FormData+Streams+Request+Response)*, `PROFILE_WS = 1 << 5` *(WebSocket+MessageEvent+CloseEvent)*, updating `PROFILE_ALL_KNOWN`.

---

## Layer 1: Shared Pure-Rust Web Data Core (`crates/ibex-web-data`)

Standalone crate (zero `ibex-vm`, `ibex-heap`, TLS, HTTP, or `std::fs` deps) with Cargo features `headers`, `blob`, `form-data`, `http-types`, `ws-types`:
- **`SharedBytes`:** `Arc<[u8]>` + `(offset, len)` O(1) zero-copy slicing, `as_slice()`, `from_vec`, `from_static`.
- **`headers` (`Headers`, `HeaderGuard`, `validate_header_name`, `validate_header_value`):** Full WHATWG Fetch §2.2 & RFC 9110 validation, case-insensitive lookup, `", "` joining, `get_set_cookie()` insertion-order preservation, lexicographical iteration with uncombined `set-cookie` entries, guard enforcement (`None`, `Immutable`, `Request`, `Response`).
- **`blob` (`Blob`, `File`, `normalize_mime_type`, `normalize_line_endings`):** Validated ASCII-lowercased MIME `type` (`0x20..=0x7E` else `""`), O(1) zero-copy `slice(start, end, content_type)` with exact WHATWG clamping, UTF-8 text decoding.
- **`form-data` (`FormData`, `FormValue`, `encode_multipart`, `decode_multipart`, `encode_urlencoded`, `decode_urlencoded`):** Ordered entry list, in-place `set()`, RFC 7578 multipart serialization (Fetch §5.3 `%0A`/`%0D`/`%22` escaping) and parsing.
- **`http-types` (`HttpMethod`, `RedirectMode`, `HttpRequest`, `HttpResponse`):** RFC 9110 method token check & standard normalization, forbidden method rejection (`CONNECT`/`TRACE`/`TRACK`), status `200..=599` & null-body status (`204`/`205`/`304`) validation, `body: Option<SharedBytes>` (distinguishing null vs empty!), `status_text`, `url`, `redirected`, ergonomic Rust builders `.body_blob(...)` / `.body_form_data(...)` / `.body_text(...)` / `.body_bytes(...)`.
- **`ws-types` (`parse_ws_url`, `validate_ws_close_code`, `validate_ws_close_reason`, `validate_ws_protocols`, `WsMessage`):** WHATWG WebSocket URL normalization (`http:`→`ws:`, `https:`→`wss:`, reject fragments), close-code (`1000` or `3000..=4999`) & `<= 123`-byte UTF-8 reason checks, subprotocol token/uniqueness validation.

---

## Layer 2: Spec-Closed Modular Opt-In Web Core (`crates/ibex-web-core`)

`crates/ibex-web-core/build.rs` compiles each tier's JS source ahead of time into `.ibc` bytes in `OUT_DIR` via `[build-dependencies] ibex-compile` (zero runtime compilation):

1. **Tier 1 — `core` (`install(vm)` -> `PROFILE_WEB_CORE`):**
   - Existing: `DOMException`, `TextEncoder`/`TextDecoder`, `atob`/`btoa`, `URL`/`URLSearchParams`.
   - New/Refactored (AOT `.ibc` JS classes + thin per-VM Rust natives):
     - `Event`, `CustomEvent extends Event`, `EventTarget`: full DOM §2 compliance (`isTrusted` cleared on public `dispatchEvent`, set via private host dispatch; `capture`/`once`/`passive`/`signal`; duplicate suppression; dynamic `handleEvent`; snapshot dispatch; `stopImmediatePropagation`; `InvalidStateError` on re-entry/empty type; `detail` defaults to `null`; `Event.timeStamp` from `vm.perf_now_ms()`).
     - `AbortSignal extends EventTarget` & `AbortController`: illegal direct construction guard; `AbortSignal.any()` marks source + all affected dependents aborted with the first reason **before** firing Rust hooks or dispatching events; per-VM unforgeable abort hook table + O(1) `&Vm` `register_abort_hook`/`is_signal_aborted`.
     - `Performance extends EventTarget` & `performance` (`now()`, `timeOrigin`, `toJSON()`): reads `vm.perf_now_ms()` / `vm.time_origin_ms()` directly.
2. **Tier 2 — `web-fetch` (`install_web_fetch(vm)` -> `PROFILE_WEB_FETCH`, Cargo feature `web-fetch`):**
   - `Headers`: AOT JS class delegating RFC 9110 validation to `ibex-web-data`, storing entries in `#private` JS heap state (GC-managed, `RealmTemplate`/`IBS0`-safe), supporting guards (`"none"`, `"immutable"`, `"request"`, `"response"`), `getSetCookie()`, sorted iteration, `forEach`.
   - `Blob` & `File extends Blob`: AOT JS classes storing immutable bytes in a GC-owned internal `ArrayBuffer` (automatically charged to `max_heap_bytes`, swept by GC, snapshotted by `RealmTemplate`/`IBS0`, and snapshotting mutable `ArrayBufferView` inputs on construction while returning fresh writable `ArrayBuffer`s from `arrayBuffer()`/`bytes()`), using `ibex-web-data` for MIME validation & line-ending normalization, and implementing `stream()` via `ReadableStream`.
   - `FormData`: AOT JS class storing entries in `#private` JS state, coercing `Blob` -> `File` (default `"blob"`), delegating multipart/urlencoded serialization & parsing to `ibex-web-data`.
   - **Full WHATWG Streams:** `ReadableStream`, `ReadableStreamDefaultReader`, `ReadableStreamDefaultController`, `ReadableStreamBYOBReader`, `ReadableByteStreamController`, `ReadableStreamBYOBRequest`, `WritableStream`, `WritableStreamDefaultWriter`, `WritableStreamDefaultController`, `TransformStream`, `TransformStreamDefaultController`, `ByteLengthQueuingStrategy`, `CountQueuingStrategy` (`locked`, `getReader()`, `cancel()`, `tee()`, `pipeTo()`, `pipeThrough()`, `[Symbol.asyncIterator]` working with `for await...of`!).
   - **`Request` & `Response`:** Full WHATWG Fetch Standard classes with real `body: ReadableStream | null` (backed by lazy `ReadableStream` over `ArrayBuffer`/bytes or passed-in `ReadableStream`), `bodyUsed`, `clone()` (using `tee()` when unread), `arrayBuffer()`, `bytes()`, `text()`, `json()`, `blob()`, `formData()`, `status`, `statusText`, `ok`, `url`, `redirected`, `type`, `Response.json()`, `Response.error()`, `Response.redirect()`.
3. **Tier 3 — `websocket` (`install_websocket(vm)` -> `PROFILE_WS`, Cargo feature `websocket`):**
   - `MessageEvent extends Event`, `CloseEvent extends Event`, `WebSocket extends EventTarget` (`CONNECTING=0`, `OPEN=1`, `CLOSING=2`, `CLOSED=3`, `url`, `readyState`, `bufferedAmount`, `protocol`, `extensions`, `binaryType`, `onopen`/`onmessage`/`onerror`/`onclose`, `send(...)`, `close(code?, reason?)`) validated by `ibex-web-data::ws`, wired to host transport callbacks.

---

## Layer 3: Exact3 Shared Host Mediation (`exact3/js/ibex-session` + Contract `core-data`/`core-fetch`)

1. **`ExactHttpHost` (`+fetch`, single-hop + mandatory `max_bytes`):**
   - `HttpTransport::execute_hop(&mut self, req: &HttpRequest, max_bytes: usize) -> Result<HttpResponse, ExactHttpError>` — strictly single-hop, mandatory byte cap before buffering.
   - `ExactHttpHost` runs the Fetch §4.4 redirect loop (max 20 hops, `follow`/`error`/`manual`): authorizes every hop origin via `exact-grants` **before** calling `execute_hop` (0 requests sent to denied origin B), strips `Authorization`/`Cookie`/`Proxy-Authorization` on cross-origin hops, rewrites method/body on `301`/`302`/`303`, and re-checks final `resp.url` & body length.
   - `execute_rust`, `execute_contract`, and JS `fetch()` all take `ibex_web_data::HttpRequest` (supporting `Headers`, `Blob`, `FormData`) and return `ibex_web_data::HttpResponse` (wrapped into a full spec-compliant `Response` with `"immutable"` `Headers` and lazy `ReadableStream` body for JS!).
   - `DeliveryOutcome::HttpResponse` records `{ status, status_text, url, redirected, headers, body: Option<Vec<u8>> }`.
2. **Contract Bridge (`exact3/engine/core-data` + `js/ibex-session`):**
   - Clean conversion helpers between `exact_core_data::HttpRequest` and `ibex_web_data::HttpRequest` (plus Rust helpers for building `Blob`/`FormData` requests) so Rust, Contract, and TS all execute through one `ExactHttpHost` + `exact-grants` + replay journal.
3. **`exact:fs` (`+fs`, 12 async confined ops):**
   - Expose `readFile`, `readText`, `writeFile`, `stat`, `readdir`, `remove`, `mkdir`, `rename`, `copyFile`, `appendFile`, `atomicWriteFile`, `access` asynchronously over `exact-fs` + `exact-grants` + `AbortSignal` + replay journal.
4. **`ExactWsHost` (`+ws`, independent Cargo feature, 0 bytes when OFF):**
   - Non-blocking, event-polling `WsTransport` trait (`connect`, `send`, `close`, `poll_events`, `open_count`), origin authorization via `exact-grants`, `(turn_id, ws_id, seq)` replay journal framing, bound to `RevocationEpoch` so `revoke_package_caps()` / session retirement closes all open sockets immediately, and off-thread safety (events only queued and drained on the session thread between turns).

---

## Verification & Acceptance Criteria

1. **WPT-derived & Node.js (v22+ / Undici) Differential Compliance Suite:** Automated tests comparing `ibex3` directly against `node` on `Event`/`CustomEvent`/`EventTarget`, `AbortController`/`AbortSignal`, `Performance`, `Headers`, `Blob`/`File`/`FormData`, `ReadableStream`/`WritableStream`/`TransformStream` (including `for await...of` & BYOB), `Request`/`Response`, and `WebSocket`/`MessageEvent`/`CloseEvent`, plus Rust `IBEX_GC_STRESS=1` tests.
2. **Security, Isolation & Determinism:** Forged `AbortController`/`AbortSignal` cannot cancel hooks; `capture_realm_template` & `save_snapshot` fail closed with live abort hooks; pooled `RealmTemplate` resets across two `HostClock::Fixed` sessions never leak `timeOrigin`; advancing `HostClock::Fixed` advances `performance.now()` cleanly; `A -> denied B -> A` redirect sends **0 requests** to B; `max_bytes` rejects oversized HTTP bodies; `freeze_intrinsic` freezes WebIDL getters/setters; `IBS0` snapshot round-trips `ibex-web-core` with named `ExternalNative` rebinding.
3. **Only Pay For What You Use:** Default `ibex-cli` / `ibex-vm` binary size unchanged; `ibex-web-core` builds & passes with `core`, `core,web-fetch`, `core,websocket`, and `--all-features`; `exact-ibex-session` builds & passes with `--no-default-features`, `fetch`, `fs`, `ws`, and `--all-features`.
4. **All Blocking Gates:** `build`, `test` (`IBEX_GC_STRESS=1`), `clippy -D warnings`, `node scripts/caps.mjs` (`<= 1,500` lines/file), `./ref-check`, `node scripts/issue.mjs check`, `tests/conformance.mjs` (interp + AOT), `tests/test262-core.mjs`, `tests/real-libs.mjs`, and `cargo test` in `exact3`.
