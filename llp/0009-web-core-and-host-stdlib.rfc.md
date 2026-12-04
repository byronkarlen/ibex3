# LLP 0009: Spec-Compliant Web Core & Host Standard Library Expansion

**Type:** RFC
**Status:** Superseded by LLP 0010 (Pass 1 & Pass 2 panel findings folded into `llp/0010-shared-web-platform-architecture.rfc.md`)
**Systems:** WebCore, VM, Host, Seam, Runtime
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-04
**Revised:** 2026-12-04 (Major architectural revision after unanimous 4-family blind Pass 1 review in `llp/reviews/0009-web-core-and-host-stdlib.{neon,fable,astra,grok}.md`: adopted 1B + 2A + 3A; moved WebIDL classes `Event`/`CustomEvent`/`EventTarget`/`AbortSignal`/`AbortController`/`Headers` from raw Rust `ExternalNativeFn`s into build-time AOT-compiled `.ibc` JS classes with `#private` fields; fixed cross-VM `abort.rs` security forgery bug with per-VM hook registry + lexical private capability; separated `Headers` strictly into `PROFILE_FETCH` (`install_fetch_headers`) and deferred public `Request`/`Response` constructors until `ReadableStream` exists; added deterministic `HostEnv` monotonic clock + `RealmTemplate` origin reset for `performance.now()` / `Event.timeStamp`; added `url`/`redirected`/`statusText`/bounded-budget support in `ExactHttpHost` and 6 existing `exact-fs` ops in `fs_bridge.rs`.)
**Related:** LLP 0000, LLP 0005.005, LLP 0006, LLP 0006.002, LLP 0006.005, LLP 0007

## Summary

After auditing `crates/ibex-web-core/src/` and `exact3/js/ibex-session/src/{http.rs,fs_bridge.rs}` and incorporating a unanimous 4-family blind panel review, this RFC closes five concrete, high-leverage standard-library and security gaps while staying strictly within `rules/NOT-DOING.md` and `LLP 0006.002`'s zero-policy, OTA-safe modular boundary:

1. **Fix a live cross-VM security bug in `ibex-web-core/src/abort.rs`:** Replace forgeable `"\0#..."` string properties and the process-global `hook_registry()` with unforgeable `#private` class slots and a **per-VM** abort hook registry cleared on `Vm::drop` and `RealmTemplate` reset.
2. **WHATWG `Event` / `CustomEvent` / `EventTarget` + `AbortSignal extends EventTarget` (AOT `.ibc` JS classes in `ibex-web-core`):** Implement spec-compliant DOM §2 event classes as build-time AOT-compiled JS classes (zero runtime compilation, real `new` checks, real ES subclassing, `#private` brand checks) backed by thin per-VM Rust hooks.
3. **Deterministic `HostEnv` Monotonic Clock + W3C `performance` (`now()`, `timeOrigin`, `toJSON()`):** Fix `vm.start_instant` / `time_origin_ms` leaking across `RealmTemplate` resets, give `HostEnv` one deterministic monotonic clock contract shared by `performance.now()` and `Event.timeStamp` (never bypassing `HostClock` with raw `Instant::now()` in deterministic/replay mode).
4. **WHATWG `Headers` (AOT `.ibc` JS class strictly in `PROFILE_FETCH`, NEVER in default `ibex_web_core::install`) + `ExactHttpHost` Hardening:** Ship 100% spec-compliant `Headers` via a separate opt-in `ibex_web_core::install_fetch_headers(vm)` invoked only by `PROFILE_FETCH` / `exact3`'s `+fetch` session, upgrade `exact3/js/ibex-session/src/http.rs` to use immutable `Headers`, enforce `bodyUsed`, add `bytes()`, carry `url`/`redirected`/`statusText` in `ExactHttpResponse` & replay journal, and pass byte budgets into `HttpTransport` before buffering. **Defer public `Request` and `Response` constructors** until `ReadableStream` lands so `typeof Response === "undefined"` stays honest and callers never see `res.body === null` on a non-empty payload.
5. **Expand `exact:fs` over existing grant-checked `exact-fs` ops:** Wire `mkdir`, `rename`, `copyFile`, `appendFile`, `atomicWriteFile`, and `access` in `exact3/js/ibex-session/src/fs_bridge.rs` (all already implemented and grant-checked in `exact-fs`).

**Explicitly deferred (unanimous 4/4 panel):** `Blob`/`File`/`FormData` (Option 1B), `ReadableStream`/`WritableStream`/`TransformStream` + public `Request`/`Response` constructors (Option 2A — also requires `for await` / `async function*` in `ibex-compile`), and `WebSocket` (Option 3A — wait for platform native carrier + replay frame journal).

---

## Panel Decision Record (Pass 1 — Unanimous 4/4 on All Forks)

Verbatim reviews in `llp/reviews/0009-web-core-and-host-stdlib.{neon,fable,astra,grok}.md`:

| Fork | Neon | Fable | Astra | Grok 4.7 | Settled Direction |
|---|---:|---:|---:|---:|---|
| **Fork 1 (Web Core scope)** | **1B** (90%) | **1B** (70%) | **1B** (90%) | **1B** (84%) | **Option 1B** — Defer `Blob`/`File`/`FormData`, drop WinterTC server framing |
| **Fork 2 (`ReadableStream`)** | **2A** (95%) | **2A** (85%) | **2A** (95%) | **2A** (70%) | **Option 2A** — Defer Streams (and public `Request`/`Response` constructors so `res.body` never lies) |
| **Fork 3 (`WebSocket` / `exact:fs`)** | **3A** (92%) | **3A** (85%) | **3A** (99%) | **3A** (90%) | **Option 3A** — Defer `WebSocket`; expand `exact:fs` over existing `exact-fs` ops |

Five foundational issues raised by the panel and resolved in this revision:
1. **Wrong layer (4/4 agreed — Neon, Fable, Astra, Grok):** `ExternalNativeFn` has no `new.target` and `emit_super_call` ignores subclass prototypes on fresh-allocating native constructors, breaking `new` enforcement and `class MyTarget extends EventTarget {}`. Putting `Headers`/`Request`/`Response` in `ibex_web_core::install(vm)` also violates `LLP 0006.002`'s `PROFILE_WEB_CORE` vs `PROFILE_FETCH` split. **Fix:** Build WebIDL classes as build-time AOT-compiled `.ibc` JS classes with `#private` fields, and gate `Headers` strictly behind `install_fetch_headers(vm)` (`PROFILE_FETCH`).
2. **Cross-VM `abort.rs` security forgery bug (Fable — verified in source):** `is_hidden_prop_key` only hides `"\0#..."` keys from enumeration/JSON, not property reads/writes, and `hook_registry()` is process-global, allowing JS in one session to forge `{"\0#ac_signal": {"\0#as_id": n}}` and cancel another session's host I/O. **Fix:** Per-VM hook registry keyed by `Vm::id()` + unforgeable `#private` brand + lexical private capability closure (zero `"\0#..."` state).
3. **`Response` with `body === null` breaks feature detection (3/4 agreed — Astra, Grok, Fable):** Shipping `new Response("hi")` with `.body === null` tricks SDKs checking `if (res.body)` into dropping payloads. **Fix:** Ship 100% spec-compliant `Headers` now under `PROFILE_FETCH` and upgrade `fetch()`'s buffered response object (`headers instanceof Headers`, `bodyUsed`, `bytes()`, `statusText`, `url`, `redirected`), while leaving `typeof Response === "undefined"` and `typeof Request === "undefined"` until Streams land.
4. **`HostClock` / `performance.now()` / `RealmTemplate` origin leak (4/4 agreed):** `HostClock` only had epoch-ms, `vm.start_instant` did not reset on `RealmTemplate` restore, and reading `Instant::now()` in replay mode broke determinism. **Fix:** Explicit per-VM `time_origin_ms` + `perf_now_ms()` on `Vm`/`HostEnv`, reset cleanly on `reset_from_template_with_root`, strictly deterministic under `HostClock::Fixed` / `HostClock::Callback`.
5. **`ExactHttpHost` redirects & pre-allocation byte budget (Astra #2, #3):** Carry `url`, `redirected`, `statusText` through `ExactHttpResponse` & `DeliveryOutcome::HttpResponse`, and pass `max_bytes` into `HttpTransport::execute_bounded` so carriers enforce limits before allocating.

---

## Explicit Feature-Detection & Profile Contract

| Surface | Profile / Entry Point | Feature Detection | Notes |
|---|---|---|---|
| `Event`, `CustomEvent`, `EventTarget`, `AbortController`, `AbortSignal`, `performance`, `Performance` | `PROFILE_WEB_CORE` (`ibex_web_core::install(vm)`) | `typeof EventTarget === "function"`, `new AbortController().signal instanceof EventTarget === true`, `typeof performance.now === "function"` | Zero-policy, 0 bytes if `ibex-web-core` not linked |
| `Headers` | `PROFILE_FETCH` (`ibex_web_core::install_fetch_headers(vm)`) | `typeof Headers === "function"` **only** when `+fetch` enabled | Never leaked into stateless or non-HTTP realms |
| `fetch()` response object | `PROFILE_FETCH` (`exact3/js/ibex-session`) | `res.headers instanceof Headers === true`, `typeof Response === "undefined"`, `typeof Request === "undefined"`, `typeof ReadableStream === "undefined"` | Honest buffered `fetch` (`ok`, `status`, `statusText`, `url`, `redirected`, `headers`, `bodyUsed`, `arrayBuffer()`, `bytes()`, `text()`, `json()`) |
| `exact:fs` async ops | `PROFILE_FS` (`exact3/js/ibex-session`) | `readFile`, `readText`, `writeFile`, `stat`, `readdir`, `remove`, `mkdir`, `rename`, `copyFile`, `appendFile`, `atomicWriteFile`, `access` | Async-only, grant-checked, `AbortSignal`-aware |
| `Blob`, `File`, `FormData`, `ReadableStream`, `Request`, `Response`, `WebSocket` | Deferred | `typeof ... === "undefined"` | Deferred to dedicated RFCs when needed |

---

## Detailed Design

### 1. Build-Time AOT `.ibc` Compilation in `crates/ibex-web-core` (`build.rs`)
- Add `ibex-compile` as a **`[build-dependencies]`** of `crates/ibex-web-core` (zero runtime dependency on Oxc or `ibex-compile`; 100% compliant with `rules/RULES.md` *"Nothing is compiled, transpiled, or generated at runtime that could be built ahead of time"*).
- `crates/ibex-web-core/build.rs` compiles `js/web_core_classes.js` (`Event`, `CustomEvent`, `EventTarget`, `AbortSignal`, `AbortController`, `Performance`/`performance`) and `js/fetch_headers.js` (`Headers`) into binary `.ibc` files in `OUT_DIR`, embedded via `include_bytes!`.
- Each JS module wraps a factory function `(bridge) => { ... }` returning an internal bridge object (e.g. `{ isSignalAborted, getSignalId, makeImmutableHeaders, cloneHeadersPairs }`) kept strictly inside a per-VM `HostRoot` — **never** exposed on `globalThis`!
- Because `ibex-compile` already lowers `#private` fields using unforgeable internal-builtin WeakMap brands (`LLP 0006.005`), all class brand checks, `new` enforcement, and ES subclassing (`class MyTarget extends EventTarget {}`, `class MyEvent extends Event {}`, `AbortSignal extends EventTarget`) work natively with zero manual Rust GC rooting!

### 2. Per-VM Abort Hook Security Fix (`crates/ibex-vm` + `crates/ibex-web-core/src/abort.rs`)
- Add a unique monotonic `vm_id: u64` field to `Vm` (assigned in `Vm::new`, exposed as `pub fn vm_id(&self) -> u64`) and a `on_vm_reset_or_drop` hook / `Vm::clear_abort_hooks` callback (or store abort hook cleanup directly via `HostEnv` / `Vm::drop` + `Vm::reset_from_template_with_root` invoking `clear_hooks_for_vm(vm.vm_id())`).
- Key the Rust abort hook registry by `(vm_id: u64, signal_id: u64)`.
- Pass the native `fire_host_hooks(signal_id)` function into `web_core_classes.js` solely as a lexical closure argument during `install(vm)`. `fire_host_hooks` reads `vm.vm_id()` directly from `&mut Vm` — untrusted JS cannot obtain the closure, cannot forge `#private` signal brands, and cannot reference another VM's `vm_id`.
- `ibex_web_core::register_abort_hook(vm, signal, hook)` and `is_signal_aborted(vm, signal)` call the private internal bridge helper rooted per-VM to validate `#private` brand and read `(aborted, signal_id)` cleanly (preserving the existing public Rust API signature!).

### 3. WHATWG DOM §2 `Event`, `CustomEvent`, `EventTarget` & `AbortSignal` (`js/web_core_classes.js`)
- **`Event(type, init?)`:**
  - Enforces `new` (native JS `class` throws `TypeError` on bare call) and `arguments.length >= 1` (`TypeError` if `type` missing).
  - Properties: `type` (coerced via `String(type)`), `bubbles`, `cancelable`, `composed`, `defaultPrevented`, `eventPhase`, `target`, `currentTarget`, `srcElement`, `timeStamp` (from deterministic `__ibex_perf_now()`), `isTrusted` (`false` for script-constructed, `true` for internal abort events via private setter), `cancelBubble` (get/set), `returnValue` (get/set), constants `NONE=0`, `CAPTURING_PHASE=1`, `AT_TARGET=2`, `BUBBLING_PHASE=3`.
  - Methods: `preventDefault()` (respects `cancelable` and passive-listener flag), `stopPropagation()`, `stopImmediatePropagation()`, `composedPath()`.
  - `Symbol.toStringTag = "Event"`.
- **`CustomEvent(type, init?) extends Event`:**
  - `detail` (defaults to `null` per DOM §2.2, NOT `undefined`).
  - `Symbol.toStringTag = "CustomEvent"`.
- **`EventTarget()`:**
  - `addEventListener(type, callback, options?)`: ignores `null`/`undefined` callback; throws `TypeError` for non-function non-object callback; accepts boolean (`capture`) or dict (`{ capture, once, passive, signal }`); if `signal` is provided, brand-checks `AbortSignal` (throws `TypeError` otherwise), skips registration if already aborted, or registers internal removal hook on `signal`; deduplicates by `(type, callback, capture)`.
  - `removeEventListener(type, callback, options?)`: matches `(type, callback, capture)` and marks entry removed so in-flight `dispatchEvent` skips it.
  - `dispatchEvent(event)`: brand-checks `#private` `Event` (throws `TypeError` if not an `Event`); throws `DOMException("...", "InvalidStateError")` if already dispatching or `type === ""`; sets `eventPhase = AT_TARGET`, `target = currentTarget = this`, snapshots current listeners for `type`, removes `once` listeners *before* invoking, invokes function or `callback.handleEvent(event)` (reading `handleEvent` dynamically on dispatch per DOM §2.9!), stops immediately on `stopImmediatePropagation()`, resets `eventPhase = NONE` and `currentTarget = null` in `finally`, returns `!event.defaultPrevented`.
- **`AbortSignal extends EventTarget` & `AbortController`:**
  - `AbortSignal` cannot be constructed directly (`new AbortSignal()` throws `TypeError`, while internal factory creates real instances inheriting from `AbortSignal.prototype -> EventTarget.prototype`).
  - `aborted`, `reason`, `onabort` (getter/setter wired as an `EventTarget` listener in registration order!), `throwIfAborted()`, `AbortSignal.abort(reason?)`, `AbortSignal.any(signals)` (validates iterable of `AbortSignal`s, propagates first abort, wires dependent signals).
  - On abort: sets `aborted = true`, `reason` (default `new DOMException("This operation was aborted", "AbortError")`), fires Rust per-VM host hooks via private closure, dispatches trusted `Event("abort")` via `EventTarget`, and propagates to dependent signals.

### 4. Deterministic `HostEnv` Monotonic Clock & W3C HRT-3 `Performance` (`crates/ibex-vm/src/host.rs` + `js/web_core_classes.js`)
- On `Vm` (`crates/ibex-vm/src/vm.rs` & `realm_template.rs`):
  - Track `time_origin_ms: f64` (initialized from `host_env.clock.now_ms() as f64`), `start_instant: Instant`, and `last_perf_now_ms: f64`.
  - Reset all three in `Vm::reset_from_template_with_root` (so pooled `RealmTemplate` resets get a fresh realm `timeOrigin` and `now() >= 0` with zero timestamp leakage!).
  - Provide `vm.time_origin_ms() -> f64` and `vm.perf_now_ms() -> f64`:
    - `HostClock::System`: `let v = vm.start_instant.elapsed().as_secs_f64() * 1000.0; vm.last_perf_now_ms = vm.last_perf_now_ms.max(v); vm.last_perf_now_ms`
    - `HostClock::Fixed(_) | HostClock::Callback(_)`: `let v = (vm.host_env.clock.now_ms() as f64 - vm.time_origin_ms).max(0.0); vm.last_perf_now_ms = vm.last_perf_now_ms.max(v); vm.last_perf_now_ms`
- `Performance` (`extends EventTarget` per HRT-3 §5!) and `globalThis.performance`:
  - `performance.now()` -> calls private native bridge to `vm.perf_now_ms()` (never frozen into `RealmTemplate`).
  - `performance.timeOrigin` -> calls private native bridge to `vm.time_origin_ms()`.
  - `performance.toJSON()` -> `{ timeOrigin: this.timeOrigin }`.
  - `new Performance()` throws `TypeError` (illegal constructor).

### 5. WHATWG Fetch `Headers` (`PROFILE_FETCH` Only — `js/fetch_headers.js`)
- Exposed ONLY via `ibex_web_core::install_fetch_headers(vm)` (NEVER in `ibex_web_core::install(vm)`).
- Full WHATWG Fetch §2.2 compliance:
  - ByteString check (`codeUnit <= 0xFF`, else `TypeError`).
  - RFC 9110 header name token validation (`/^[!#$%&'*+\-.^_`|~0-9A-Za-z]+$/`), normalized to ASCII lowercase.
  - Header value validation: trim leading/trailing HTTP whitespace (`0x09`, `0x0A`, `0x0D`, `0x20`), reject interior `0x00`, `0x0A`, `0x0D` (`TypeError`).
  - `new Headers(init?)`: supports `undefined`, `Headers`, sequence of 2-element iterables (throws `TypeError` if pair length != 2), and plain record objects (using own enumerable keys via `Object.keys`).
  - Guard enforcement via `#guard`: `"none"` (default) vs `"immutable"` (throws `TypeError` on `append`/`set`/`delete`).
  - Methods: `append`, `delete`, `get` (joins multiple values with `", "`), `getSetCookie()` (returns array of raw `set-cookie` values in insertion order, `[]` if absent), `has`, `set`, `forEach(cb, thisArg?)`, `*entries()`, `*keys()`, `*values()`, `[Symbol.iterator]` (sorted lexicographically by lowercased name; `set-cookie` entries emitted individually in insertion order; all other multi-value headers emitted combined with `", "`).
  - Private Rust helper `ibex_web_core::make_immutable_headers(vm, pairs: &[(String, String)])` and `extract_header_pairs(vm, val)` for `exact3`'s `http.rs` (zero global exposure).

### 6. Exact3 `js/ibex-session` Upgrades (`http.rs` & `fs_bridge.rs`)
- **`http.rs` (`+fetch`):**
  - Call `ibex_web_core::install_fetch_headers(&mut vm)` only when `#[cfg(feature = "fetch")]` is enabled.
  - Extend `ExactHttpResponse` and `DeliveryOutcome::HttpResponse` with `status_text: String`, `url: String`, `redirected: bool`.
  - Add `fn execute_bounded(&mut self, req: &ExactHttpRequest, max_bytes: usize) -> Result<ExactHttpResponse, ExactHttpError>` to `HttpTransport` (defaulting to `self.execute(req)` for backward compatibility, allowing real carriers to enforce the byte limit before buffering).
  - Upgrade `parse_fetch_args` to accept `URL`, `Headers`, header sequences, `URLSearchParams`, `ArrayBuffer`/`TypedArray`/`DataView`, and strings; normalize standard HTTP methods (`DELETE`/`GET`/`HEAD`/`OPTIONS`/`POST`/`PUT`), validate method tokens, reject forbidden methods (`CONNECT`/`TRACE`/`TRACK`), and reject non-null bodies on `GET`/`HEAD`.
  - Upgrade `settle_http_outcome` to attach a real immutable `Headers` instance (`make_immutable_headers`), expose `status`, `statusText`, `ok`, `url`, `redirected`, `bodyUsed`, and `bytes()` / `arrayBuffer()` / `text()` / `json()` (enforcing single consumption via `bodyUsed`).
- **`fs_bridge.rs` (`+fs`):**
  - Add `dst: Option<String>` to `JsFsRequest` and wire `mkdir`, `rename`, `copyFile`, `appendFile`, `atomicWriteFile`, `access` directly into existing `exact_fs::run_with_context(&ctx, op, &r.path, r.dst.as_deref(), r.data.as_deref())`.

---

## Acceptance Criteria & Spec Compliance Verification

1. **Security & Isolation:** Regression test proves `AbortController.prototype.abort.call({"\0#ac_signal": {"\0#as_id": id}})` throws `TypeError` and CANNOT cancel hooks on the same VM or another VM; dropping or resetting a `Vm` purges its pending hooks.
2. **WPT-derived & Node.js Differential Spec Suite:**
   - Dedicated differential test suite (`tests/web-core-spec.mjs` + Rust `crates/ibex-web-core/tests/` running under `IBEX_GC_STRESS=1`) verifying `Event`, `CustomEvent`, `EventTarget`, `AbortController`, `AbortSignal`, `Performance`, and `Headers` against WPT normative cases AND identical behavior on Node.js (`v22+` / Undici):
     - `EventTarget`: subclassing (`class Sub extends EventTarget`), `AbortSignal instanceof EventTarget`, `Performance instanceof EventTarget`, bare-call `TypeError`, duplicate suppression, `capture` matching, `once` removal before invocation, `signal` option + already-aborted signal, `handleEvent` dynamic lookup, listener add/remove during dispatch, re-entrant `InvalidStateError`, `stopImmediatePropagation`, `passive` `preventDefault`, `CustomEvent.detail === null`.
     - `Headers`: RFC 9110 invalid name/value `TypeError`, non-ByteString `TypeError`, HTTP whitespace trimming, case-insensitivity, `append` `", "` combining, `getSetCookie()` non-combining + iteration order, lexicographical sort, `forEach` `thisArg`, immutable guard `TypeError`, sequence-of-pairs & record construction, subclassing (`class MyHeaders extends Headers`).
     - `Performance`: `now()` monotonic non-decreasing, `timeOrigin` resets on `RealmTemplate` restore, 100% identical output across deterministic `HostClock::Fixed` / `HostClock::Callback` replay.
3. **Exact3 `ibex-session` Verification:** `cargo test -p exact-ibex -p exact-ibex-session` passes with all upgraded `fetch` (`Headers` instance, `bodyUsed`, `bytes()`, `statusText`, `url`, `redirected`, method validation, bounded transport) and all 12 `exact:fs` ops (including grant denial, `OutsideRoot`, and replay journal roundtrip).
4. **Zero-Cost Modularity & Gates:** Default `ibex-cli` / `ibex-vm` without `ibex-web-core` adds **0 bytes**; `PROFILE_WEB_CORE` without `install_fetch_headers` does not expose `Headers`; all 5 gates (`build`, `test`, `lint`, `caps`, `ref-check`) pass with 0 warnings/errors and all source files `<= 1,500` lines.
