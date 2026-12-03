# Neon Seat Panel Review — LLP 0006 (and 0006.001 / 0006.002 / 0006.003)

Overall direction is sound: replacing Hermes and QuickJS-NG with `ibex3` behind a single host-mediated I/O boundary (`exact-grants` + platform networking + `exact-fs`) and keeping `ibex3` free of TLS/HTTP/ambient-FS dependencies is the right architecture for Exact3.

However, checking the RFCs' load-bearing claims against the current `ibex3` codebase surfaces **five fundamental structural issues** that should be resolved before implementation begins.

---

## Fundamental Issues (Most Serious First)

### 1. Unbridged VM Lifecycle Split + Missing Phase 1 Execution & Module-Export Primitives
- **The issue:** The RFC conflates two fundamentally different VM lifecycles without defining the boundary between them, while assuming Phase 1 execution primitives that do not exist in `ibex3` today:
  - Phase 1 (`0006.001`) targets `exact_js_api::JsEngine::call_stateless(module, export, args, signature)`: a fresh one-shot context that faults with `UnsettledMicrotask` if any Promise remains pending. Phase 2 (`0006.002`) requires a **persistent, multi-turn async session VM** with a host event loop, timer wheel, and `HostPromise` settlement across turns. The RFC never specifies the Phase 2 stateful session trait (`JsSession` / `JsTurnDriver`) or how it coexists with `JsEngine::call_stateless`.
  - Even for Phase 1 alone, three load-bearing assumptions in `0006.001` do not hold in `ibex3` today:
    1. **No `.ibc` module-exports ABI:** Single-file `compile_source` treats `ExportNamedDeclaration` as a no-op and discards `ExportDeclaration` locals on `Ret` (`crates/ibex-compile/src/stmt.rs:119-176`); multi-file `compile_file` populates `mods_arr` in `build_bundle_entry` and ends with `RetUndef` (`crates/ibex-compile/src/modules.rs:326-378`). `call_stateless(module, export, ...)` has no mechanism to resolve `export` from a compiled `.ibc` (existing tests work around this by assigning to `globalThis.benchMain`).
    2. **No stepped/resumable call entrypoint for exported functions:** `Vm::call_value` (`crates/ibex-vm/src/vm.rs:1002,1056`) enters closures with `allow_pause = false` and aborts on `OutOfFuel`. Only `run_module_stepped` supports stepped fuel pauses; there is no `call_value_stepped`.
    3. **No wall-clock deadline check in `ibex_slow_budget` or `charge_fuel`:** `0006.001` claims `runaway_timeout_ms` maps onto wall-clock checks at `ibex_slow_budget` refills, but `crates/ibex-vm/src/slow.rs:47-78` only checks `fuel_remaining_u64` (and heavy native builtins calling `charge_fuel` do not go through `ibex_slow_budget`).
- **Why it is fundamental:** Without an explicit `.ibc` export-resolution contract, a stepped `call_value` entrypoint, unified fuel+deadline preemption, and a clean split between stateless compute and stateful async sessions, Phase 1 cannot execute Exact3's existing `JsEngine` contract and Phase 2 has no defined host boundary to attach to.
- **What I would do instead:**
  1. Explicitly separate the Exact3 carrier into two traits: `JsEngine::call_stateless` (pure one-shot compute, no async I/O, `UnsettledMicrotask` fault) and `JsSession` (long-lived turn-driven VM owning `HostPromise`s, timers, `ExactHttpHost`, and `exact-fs`).
  2. Add three explicit Phase 1 prerequisites to `0006.001`: (a) define a first-class `.ibc` module-namespace return convention so evaluating an entry module yields its exports object directly (without polluting `globalThis`), (b) add `Vm::call_value_stepped` sharing `fuel.rs`'s pause state machine, and (c) thread an optional deadline check into both `ibex_slow_budget` and `charge_fuel`.

---

### 2. Running `prelude.js` Unmodified + `Vm::from_snapshot` per Call Undermines `ibex3`'s IC, Memory, and Latency Architecture
- **The issue:** `0006.001` makes two interlocking design choices that fight `ibex3`'s actual implementation:
  1. **Running Exact3's `js/prelude/src/prelude.js` (`enableOverride` + `Object.freeze`) unmodified:** `ibex3` *already* has native, zero-overhead override-safe intrinsic lockdown (`Vm::lockdown_intrinsics` using `SHAPE_FLAG_IMMUTABLE_PROTO | SHAPE_FLAG_FROZEN`, a Phase 1 invariant in LLP 0000 Goal #5). Running `prelude.js` on a locked-down `ibex3` VM will fail on `Object.defineProperty`; disabling `lockdown` so `prelude.js` can install JS `enableOverride` getter/setter wrappers converts fast inline-cached data properties on intrinsic prototypes into `PROP_ACCESSOR` JS closure calls (`crates/ibex-vm/src/object.rs:802-805`).
  2. **Calling `Vm::from_snapshot` on every `call_stateless` turn (~0.2 ms assumed):** Inspecting `crates/ibex-vm/src/snapshot.rs:1150-1456`, `crates/ibex-heap/src/gc.rs:143-155`, and `crates/ibex-heap/src/cage.rs:17-54` shows `restore_snapshot` is built for untrusted on-disk/OTA images, not per-call context cloning. Every call currently performs: FNV-1a checksum over the blob, full `AtomTable`/`SymbolTable`/`ShapeTable` deserialization, a full two-pass `validate_snapshot_image` inserting every cell into a `HashMap<u32, ValidCell>`, an `mmap` + `munmap` of ~130 MiB of virtual address space (`nursery + 2 * 64 MiB` old semi-spaces) plus a 512 KiB `reg_stack` allocation, and cold page faults/TLB shootdowns. Worse, `snapshot.rs:1405-1410` hard-fails on any `max_heap_bytes` geometry mismatch, so one pre-baked snapshot cannot serve `EngineConfig`s with varying `memory_limit_bytes`.
- **Why it is fundamental:** `rules/RULES.md` makes `<= 1.0x Hermes` cold boot and execution the hard constraint. Wrapping intrinsic prototypes in JS accessor closures destroys monomorphic prototype PICs, and `mmap`/`munmap` + untrusted snapshot validation on every `call_stateless` will miss the `< 0.5 ms` mobile/desktop target and break variable memory-limit tests.
- **What I would do instead:**
  1. **Do not run `prelude.js`'s `enableOverride` shim in `ibex3`.** Extend `ibex3`'s native `lockdown_intrinsics` to cover Exact3's required intrinsics (`EvalError`, `URIError`, `DataView`, `DOMException`, etc.) and verify behavioral parity against Exact3's prelude security test suite.
  2. **Separate trusted in-process context reset from untrusted `IBS0` deserialization.** For `call_stateless`, retain a pooled `Vm` shell (keeping the `mmap`'d `Cage`, `reg_stack`, and `frames` mapped across clean calls; dropping/retiring the `Vm` only on containment faults) and reset it from an already-validated in-memory `RealmTemplate` (plain `memcpy` of the tiny compacted template+old region + clone of `ShapeTable`/`AtomTable`), avoiding per-call `mmap`/`munmap`, checksums, and `HashMap` validation.

---

### 3. Determinism, Replay, and Packaging Depend on Unbuilt `LLP 0005.005` Primitives
- **The issue:** `rules/RULES.md` states *"Only implemented specs bind."* Yet LLP 0006, `0006.001`, `0006.002`, and `0006.003` rely on `LLP 0005.005` capabilities that do not exist in the `ibex3` workspace (`Cargo.toml`, `crates/ibex-vm/Cargo.toml`):
  - **`HostEnv` (clock, timezone, locale):** `Date.now()` (`crates/ibex-vm/src/builtins.rs:46-49`) currently returns `vm.start_instant.elapsed().as_secs_f64() * 1000.0` (monotonic elapsed time since `Vm::new`, not even Unix epoch ms) with no host clock, timezone, or locale injection.
  - **Deterministic entropy accounting (`agent_seed` + `entropy_draws`):** `0006.001` injects `SessionCrypto` as a `HostCap`, but `Math.random()` (`crates/ibex-vm/src/builtins.rs:1008-1017`) hardcodes an unhooked `xorshift64*` on `vm.rng_state` (initialized to a fixed constant). Any JS calling `Math.random()` bypasses `SessionCrypto` and fails to increment `entropy_draws`.
  - **`vm.clear_weak_refs()`, `ibex-intl` (`--features intl`), and lazy `import()` chunks:** None of these exist in the repository (`WeakRef`/`FinalizationRegistry` are absent; `ibex-intl` is not a workspace crate).
  - **`console.*`:** `intrinsics.rs:508-509` only wires `console.log` (not `warn`/`error`/`info`/`debug`) and defaults to `println!`.
- **Why it is fundamental:** Exact3's deterministic replay (`agent_seed` + clock/tz/locale + `entropy_draws` accounting) is a non-negotiable platform invariant. Building `exact-js-ibex` while `Date.now()` and `Math.random()` are hardcoded ambiently inside `ibex-vm` silently breaks replay determinism and parity tests.
- **What I would do instead:**
  1. Make a minimal, explicit `HostEnv` trait inside `ibex-vm` (clock `now_epoch_ms` / `now_monotonic_ms`, RNG hook backing `Math.random()` and `crypto`, structured `console` sink) a concrete Phase 1 deliverable in `0006.001`, rather than referencing unbuilt `0005.005`.
  2. Remove unimplemented `clear_weak_refs()`, `ibex-intl`, and lazy `import()` chunks from the Phase 1/2 critical path, and commit directly to Exact3's existing `js/intl` to guarantee zero duplicate CLDR data.

---

### 4. Memory-Containment and Zero-Copy Seam Assumptions Do Not Hold (`DetachedOnReturn`, `HostArena`, `exact_plan::Value`)
- **The issue:** Three load-bearing claims in `0006.001` §2–§3 contradict `ibex-vm`, `ibex-heap`, and `ibex-seam` as implemented:
  1. **No borrowed `ArrayBuffer` for `BufferOwnership::DetachedOnReturn`:** `0006.001` maps `DetachedOnReturn` onto `vm.detach_array_buffer(handle)` to prevent borrowed Rust slices from outliving a turn. However, `crates/ibex-vm/src/typed_array.rs:52-70` only creates *owned* `Box<[u8]>` external buffers, and `detach_array_buffer` (`crates/ibex-vm/src/host.rs:304-339`) only detaches `FLAG_EXTERNAL` owned buffers. Supporting true borrowed Rust slices also introduces aliasing/mutability UB if JS writes into a `&[u8]` buffer, and requires guaranteed detach on every exit path (throw, OOM, timeout, panic).
  2. **`HostArena` bypasses `VmConfig::max_heap_bytes`:** `0006.001` claims `max_heap_bytes` covers `HostArena`, and `Heap::charged_bytes()` does add `host_arena.total_bytes` (`crates/ibex-heap/src/gc.rs:299-310`). However, `HostArena::push_slice` / `push_bytes` (`gc.rs:60-88`) and `intern_host_string` (`crates/ibex-seam/src/lib.rs:269-297`) allocate unbounded Rust slabs/`Box<[u8]>` *without ever checking `max_heap_bytes`*, allowing oversized host inputs to blow past the 64 MiB ceiling before any OOM check fires. (`intern_host_string` also copies ASCII bytes into a `HostArena` slab rather than zero-copy borrowing.)
  3. **`ibex-seam` schema gap:** `ContractShape`/`ContractValue` (`crates/ibex-seam/src/lib.rs:33-54`) only models `Number | Bool | String | Unit | Option | List | Record` with pre-registered static record shapes — not `Uint8Array`/`ArrayBuffer` or dynamic unshaped `exact_plan::Value` trees when `signature` is `None`.
- **Why it is fundamental:** Containment (`memory_limit_bytes`) and memory safety across the Rust<->JS buffer boundary are hard security guarantees; discovering after integration that `HostArena` is uncapped or that borrowed buffers aren't supported forces invasive changes to `ibex-heap` and `ibex-vm`.
- **What I would do instead:**
  1. Make `HostArena` allocation fallible and cap-checked against `max_heap_bytes` inside `ibex-heap` before allocating slabs or boxes.
  2. For Phase 1 `BufferOwnership::DetachedOnReturn`, decide explicitly between **(a)** copying into an owned `FLAG_EXTERNAL` buffer + detaching at turn exit (zero UB surface, safe if JS mutates the buffer, immediately supported by `detach_array_buffer`), or **(b)** adding an explicit `FLAG_BORROWED` (read-only or `&mut`) `ArrayBufferCell` mode guarded by an RAII turn-exit detacher that runs even on OOM/timeout/throw. Unless benchmarks prove Phase 1 buffer copies are hot, **(a)** is materially simpler and safer.
  3. Specify the full `exact_plan::Value` <-> `ibex-seam` type mapping (bytes, `signature: None` unshaped objects, and turn-end `end_host_arena`) directly in `0006.001`.

---

### 5. Streaming `fetch` + Compiler Scope Creep (`0006.002` / `0006.003`) Omits Cross-Thread Backpressure and Double-Parses with `js/admit`
- **The issue:**
  1. **Streaming `fetch` pulls in a heavy vertical stack without solving the real structural constraint:** `0006.002` and `0006.003` pull WHATWG `ReadableStream`, `Blob`, `FormData`, `async function*`, and `for await` into Phase 2/3 to support streaming `fetch` bodies. Yet neither sub-RFC addresses the hardest architectural problem of streaming I/O into a single-threaded, stop-the-world, `64 MiB`-capped VM: **cross-thread backpressure and memory accounting** between an OS push stream (e.g., Apple `URLSessionDataDelegate` delivering chunks on a GCD queue) and JS consumption. Without a bounded pull-based host queue tied to `max_heap_bytes` and `URLSessionTask.suspend()`/`resume()`, fast network streams either buffer unboundedly outside the VM cap or stall/drop data.
  2. **Redundant parsing in `js/admit`:** `0006.003` proposes running Exact3's existing `js/admit` *before* `ibex_compile::compile_module_with_options`, meaning every JS/TS file is parsed twice (once by `js/admit`, once by Oxc inside `ibex-compile`) — undercutting `0006.003`'s core single-parse architecture.
  3. **Unjustified pre-cutover compiler scope:** Bundling `async function*`, `for await`, cyclic static ESM, and `jsx-automatic` alongside the core VM cutover conflicts with `rules/NOT-DOING.md` unless concrete Exact3 flagship apps (`apps/caltrain`, `apps/forma-workload`) are verified to require them before Hermes retirement.
- **Why it is fundamental:** Building a partial WHATWG Streams + async-generator stack without a backpressure protocol creates an OOM/DoS vector on mobile and delays Hermes retirement for features that buffered `fetch` (`arrayBuffer()` / `text()` / `json()`) does not need.
- **What I would do instead:**
  1. **Ship Phase 2 `fetch` with grant-bounded buffered bodies (`arrayBuffer()`, `text()`, `json()`) first**, deferring `ReadableStream`, `Blob`/`FormData`, `async function*`, and `for await` to a dedicated post-cutover RFC that explicitly specifies pull-based flow control (`readChunk(id, maxBytes)` -> `HostPromise`) and cross-thread backpressure.
  2. **Fold `js/admit` checks into `ibex-compile`'s single Oxc parse** via a pluggable AST/semantic admission hook (`AdmitPolicy`), eliminating the double parse.
  3. **Gate `jsx-automatic` and cyclic static ESM on measured need** in the actual Exact3 app corpus rather than making them blanket prerequisites for cutover.

---

## Answers to the 4 Open Questions in LLP 0006

1. **Networking cache & cookie policy on iOS (`URLCarrier`):**
   - **Recommendation:** Expose two explicit transport profiles — **`Isolated` (default)** (`.ephemeral`, OS proxy/VPN/TLS, no cache, no cookies) and **`SharedHttpCache` (opt-in per-app/per-grant)** (a dedicated per-app, grant-scoped `URLCache` — **never** process-global `URLCache.shared` — keeping `httpCookieStorage = nil` and `urlCredentialStorage = nil` unless an explicit credential grant is present, and forcing `Isolated` / mock carrier unconditionally in deterministic replay/test mode).
   - **Confidence:** **85 / 100**

2. **Synchronous vs asynchronous `exact-fs` calls from JS:**
   - **Recommendation:** **Async Promise-returning (`HostPromise`) only.** Do not expose synchronous `exact-fs` I/O inside `call_stateless`.
   - **Confidence:** **90 / 100**

3. **Where `ibex-web-core` lives:**
   - **Recommendation:** Put minimal zero-policy pure-compute codecs (`DOMException`, `TextEncoder`/`TextDecoder`, `atob`/`btoa`, `URL`/`URLSearchParams`, `AbortController`/`AbortSignal`) in an **opt-in `crates/ibex-web-core` inside `ibex3`**, while keeping `fetch` host-wiring and policy-coupled `Request`/`Response`/`Headers` bindings in Exact3's `js/` workspace.
   - **Confidence:** **80 / 100**

4. **Snapshot vs cold `.ibc` per stateless call:**
   - **Recommendation:** **Do neither raw `prelude.js` re-execution nor per-call `Vm::from_snapshot` (`IBS0` deserialize + untrusted validation + 130 MiB `mmap`/`munmap`).** Extend `ibex3`'s native `lockdown_intrinsics` and reset a **pooled `Vm` cage/shell** from a pre-validated in-memory `RealmTemplate` (`memcpy` + clone `ShapeTable`/`AtomTable`), retiring the `Vm` only on containment faults.
   - **Confidence:** **92 / 100**
