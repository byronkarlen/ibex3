I'll read the four LLP documents and check the load-bearing assumptions against the repo, without running commands or editing anything.The four RFCs are in. Next I’ll check the VM, seam, snapshot, and module-pipeline claims they depend on.The carrier plan and the host I/O plan are two different execution models. Four structural problems follow from that. The pure-compute seam, the “no TLS stack inside `ibex3`” rule, and the already-landed Oxc TypeScript lowering are sound.

## 1. `call_stateless` cannot be the production fetch/filesystem runtime

`JsEngine::call_stateless` is specified as a fresh realm on every call: restore a prelude snapshot, run one export, drain microtasks, fail with `UnsettledMicrotask` if a Promise is still pending, and return `engine_crossings: 1` (LLP 0006.001). LLP 0006.002 then routes `fetch`, filesystem, timers, and `AbortController` through `HostPromise`, resolved later by a host turn driver that re-enters the same VM.

Those promises cannot survive the snapshot boundary. `save_snapshot` rejects live `HostRoot`s, pending microtasks, and any reachable `HostCap` (`crates/ibex-vm/src/snapshot.rs`). `Vm::from_snapshot` allocates a new heap. LLP 0005.001 built `HostPromise` for an idle VM the host re-enters between turns. Phase 3 still cuts flagship apps over by flipping `BytecodeFormat` on this same `JsEngine`.

This decides whether Exact3 apps can hold network, timers, locks, or module state at all. Completing `URLSession` inside `call_stateless` blocks the caller for the round trip and spends the 2,000 ms turn budget on I/O wait.

**What I would do:** Keep `call_stateless` a pure computation. Restore the prelude snapshot, run the export, require a settled result. Create one session VM from that snapshot for `fetch`, filesystem, and timers, and let the host turn driver re-enter it. Deliver response and file bodies as bounded `ArrayBuffer`s charged to `max_heap_bytes`. Add `ReadableStream` and `async function*` when a real Exact3 app streams.

## 2. The 2,000 ms timeout does not map onto `ibex_slow_budget`

The containment table says `runaway_timeout_ms` is a wall-clock deadline checked in `ibex_slow_budget`, which then returns 0 and becomes `RuntimeFault::TurnTimeout`. The function only refills fuel (`crates/ibex-vm/src/slow.rs`). With the default `fuel_budget` of `u64::MAX`, a cold refill grants another 16,384 units and returns. It never reads a clock, so a runaway loop never yields. JSON, RegExp, and `HostCap` calls do not pass through that function; LLP 0005.004 already records those paths as missing the slow-budget safepoint. A synchronous `exact-fs` or `URLSession` call on that stack sits in the same gap.

A hard turn timeout is one of the four reasons this RFC gives for retiring Hermes and QuickJS. The mechanism named in the mapping table does not implement it.

**What I would do:** Own the deadline in the carrier. Run each turn through `run_module_stepped` / `drain_microtasks_stepped_with_fuel` with a finite quantum, check the clock when `RunOutcome::OutOfFuel` comes back, and retire the engine on expiry. Leave privileged I/O on `HostPromise` so the wait happens while the VM is idle. Leave `ibex_slow_budget` as the fuel slicer.

## 3. Whole-graph cycle evaluation fights the accepted lazy-bundle rule

LLP 0006.003 replaces today’s `"cyclic static imports require a host module loader"` error with a Tarjan post-order in which every module body runs once, and it also says the resolved graph becomes one `.ibc` with LLP 0005.005 lazy `import()` chunks. LLP 0005.005’s settled rule is that those chunks stay unevaluated until the dynamic import runs, and that cyclic top-level `await` is a link error. Today `build_bundle_entry` already calls every module init at startup (`crates/ibex-compile/src/modules.rs`). A whole-graph post-order extends that eager startup to modules the lazy-chunk design keeps dormant.

That is a second module semantics (SCC, cross-module hoist, TDZ live bindings) on the Phase 1 gate. The compiler gap Exact3 packages hit first is already explicit in the loader: a non-relative specifier fails with `"package import … requires a host module resolver"`.

**What I would do:** Land `ModuleResolver` and automatic JSX for the Exact3 build. Keep static cycles a compile error, as LLP 0005.005 does, until a concrete Exact3 graph needs them. When one does, evaluate the SCC at the moment its first init runs, whether that is the eager entry or the lazy `import()` that reaches it.

## 4. Prelude intrinsics and `ibex-web-core` are assigned to both layers

Unmodified `prelude.js` is specified to freeze `DataView`, `DOMException`, and `EvalError`, so LLP 0006.001 puts those constructors in `ibex-vm`. LLP 0006.002 puts the same `DataView` and `DOMException` in opt-in `ibex-web-core` and requires a default VM without that crate to stay at 0 bytes. `EvalError` and `URIError` are absent under `crates/` today; the snapshot intrinsics table is a fixed 62-wide ABI (`snapshot.rs` rejects any other length). A prelude image baked before those constructors exist cannot freeze them.

The snapshot, the `test262-core` 107/107 gate, and the ≤ 1.0 MiB iOS delta all depend on which of these types are inside the always-linked VM.

**What I would do:** Put language intrinsics in `ibex-vm`: `DataView`, `EvalError`, `URIError`, and the listed `JSON` / `Array` / `String` gaps. Put web value types (`URL`, `TextEncoder` / `TextDecoder`, `atob` / `btoa`, `DOMException`, `Headers` / `Request` / `Response`, `AbortController`) in opt-in `crates/ibex-web-core`, and link that crate into the Exact3 carrier. Bake the prelude snapshot only after both are installed, and bump the `IBS0` intrinsics format in that same change.

## Open questions

**1. Cache and cookie profiles.** Expose two profiles on `ExactHttpHost`, so Rust, Contract, and TypeScript share one policy. Default remains the current ephemeral `URLSession`: OS proxy, VPN, and TLS trust, `urlCache = nil`, `httpCookieStorage = nil`, `urlCredentialStorage = nil`. A shared `URLCache` is a separate grant. Cookie and credential storage stay off unless their own grant is present. The shared cache also skips responses to requests that carried `Authorization` or `Cookie`, because `URLCache` will replay those bodies with cookie storage left nil. Confidence: **84**.

**2. Filesystem from JavaScript.** Use async `HostPromise` on the retained session VM, same as `fetch`. `call_stateless` stays a pure computation; when a one-shot turn needs file bytes, the host reads them through `exact-fs` and passes them in as arguments. A synchronous `read_bounded_file` on the stateless path sits outside the fuel safepoints and the 2,000 ms deadline. Confidence: **90**.

**3. Where `ibex-web-core` lives.** An opt-in crate in `ibex3`, with the split in issue 4. Language intrinsics stay in `ibex-vm`. Web value types live in `crates/ibex-web-core` and the Exact3 carrier links them. Placing that web layer only in Exact3’s `js/` workspace gives the prelude snapshot and `test262` two copies of `URL` and `DOMException`. Confidence: **78**.

**4. Prelude snapshot per stateless call.** Pre-bake one frozen-prelude snapshot and restore it for each `call_stateless`, so prelude parse and freeze stay off the per-call path. Restore it once at the start of a session VM. After every restore, install that call’s session on the new `Vm`: `HostEnv`, `agent_seed` / `host_cap_handler`, and the console sink. `Vm::from_snapshot` only takes `max_heap_bytes` and fills the rest from `VmConfig::default()`, and the image is not allowed to contain `HostCap`s. The ~0.2 ms figure is a target, not a measured property of the current restore path. Confidence: **82**.
