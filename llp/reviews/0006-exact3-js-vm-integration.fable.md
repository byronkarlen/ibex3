**Verdict:** the core direction is sound: put ibex3 behind `JsEngine` and keep all privileged I/O in the Exact3 host. The plan around it is not ready, because Phase 2 has no engine entry point it can run through and several mechanisms the RFCs call "existing" are not in ibex3. I could only read this repo, so every statement about Exact3's `js/api` rests on the RFCs' own description of it.

## Fundamental issues

### 1. Phase 2 has no carrier: the stateless contract and `HostPromise` I/O are mutually exclusive

- **Issue:** the only entry point 0006.001 specifies is `call_stateless`: fresh context, one drain, `UnsettledMicrotask` if the result is still pending. 0006.002 makes `fetch`, async fs and timers `HostPromise`s that a host turn driver settles on a later turn. An `await fetch()` inside `call_stateless` is still pending after the drain, so it always faults. The host cannot settle inline either, because ibex3 refuses to settle a `HostPromise` while a JS frame is active (`crates/ibex-vm/src/host.rs:196`).
- **Why fundamental:** the session contract that would reconcile the two is the hard part of this integration, and no document defines it. It has to say:
  - who owns a VM across turns;
  - what the 2,000 ms limit measures when a turn awaits the network;
  - what retirement does to in-flight requests;
  - how completion order is logged for replay;
  - how sessions coexist with snapshots, which reject live `HostRoot`s (`snapshot.rs:308`).
- **Instead:** pick the execution model before specifying any I/O surface. In my order of preference:
  1. Keep JS pure. Contract and Rust do the fetching and file reading, and JS receives results as arguments. This fits the stateless contract and the NOT-DOING bar ("data modules"), and removes most of 0006.002 plus the async-generator work in 0006.003.
  2. Make a call a bounded multi-turn run. The VM is still discarded at the end, but the carrier pumps host completions until the result settles, with separate CPU and wait budgets.
  3. Long-lived sessions, as their own RFC that starts from the turn API.
- **Sequencing:** take Phase 2 off the cutover path whichever you pick. The carriers being replaced are stateless, so retiring them needs parity, not `fetch`.

### 2. The readiness gap is unmeasured, and looks much larger than "four deltas and seven builtins"

- **Issue:** 0006.003 says four compiler deltas remain before ibex3c compiles "real Exact3 TypeScript apps and NPM dependencies" with no external bundler. The source says otherwise:
  - Nothing in `ibex-compile` handles `require` or `module.exports`. React, the motivating case for automatic JSX, ships as CommonJS with `process.env.NODE_ENV` branches.
  - The module graph is relative static imports only, read with `std::fs` inside the compiler (`modules.rs:31-87`). `ModuleResolver` and `compile_module_with_options` do not exist.
  - `yield*` is a compile error (`expr.rs:302`) and is not on the delta list.
  - `tests/test262-core.mjs` is 107 hand-written "Test262-style" cases, not Test262. Its pending items include `JSON.stringify` replacer/`toJSON`, `JSON.parse` reviver, `split` limit and `Array.from` mapFn.
  - `tests/real-libs.mjs` is "Zod-like" lookalikes, and `j6-marked` is a regex loop, not `marked`.
- **Why fundamental:** as far as I can find, no real npm package has been through ibex3c, so the Phase 1 gate rests on an unknown. Supporting CommonJS, defines, `exports` conditions and JSON modules amounts to building a bundler, which the RFC does not acknowledge.
- **Instead:** before specifying deltas, run the module sources the Hermes and QuickJS carriers compile today for `apps/caltrain` and `apps/forma-workload` through ibex3, and run real Test262 asynchronously. The failure list becomes the spec. Keep Exact3's existing bundler in front of ibex3c for third-party code, and reserve AST-direct multi-file compilation for first-party TypeScript, where exact `.ts` positions matter.

### 3. The containment table cites mechanisms ibex3 does not have

- **Issue:** 0006.001 §2 says every guarantee "maps cleanly to existing `ibex3` primitives". Four rows do not:
  - **Wall-clock timeout:** `ibex_slow_budget` handles fuel only (`slow.rs:47-78`). There is no deadline, and `VmConfig` has no field for one.
  - **Hard memory ceiling:** the cap covers the cage, externals and `HostArena`, but not the VM's Rust-side tables. `charge_aux` is never called outside one unit test. `AtomTable::intern` grows forever, and `JSON.parse` interns every distinct key (`json.rs:308`), so a loop parsing fresh keys grows process memory while charged bytes stay flat.
  - **Deterministic inputs:** `HostEnv` exists in no crate. `new Date()` reads `SystemTime::now()` (`builtins_extra.rs:786`). `Math.random` is an internal xorshift whose state is saved in the snapshot (`builtins.rs:1008`, `snapshot.rs:338`), so it bypasses `SessionCrypto` and `entropy_draws`, and every call restored from one snapshot gets the same sequence.
  - **Cited LLPs:** 0005.005 (`HostEnv`, `clear_weak_refs`, lazy `import()`) and 0005.006 (`--aot-select`) are `Accepted`, not `Active`. `live_vm_count` does not exist.
- **Why fundamental:** containment and replay are one of the four stated reasons for the swap, and on iOS a breached memory ceiling kills the app.
- **Instead:** make containment an explicit Phase 0 with an adversarial test per row, passing before parity work starts. Charge or cap the side tables, and mark each row "exists" or "to build".

### 4. The per-call snapshot collides with the HostCap rule and optimizes the smaller term

- **Issue:**
  - Snapshots reject any reachable `HostCap` (`snapshot.rs:175-192`). 0006.001 injects `SessionCrypto` as a session `HostCap` and bakes frozen globals into the snapshot, so caps must attach after restore to a realm that is already frozen. The RFC does not say how.
  - LLP 0000 goal 5 says authority is never ambient on `globalThis`. 0006.002's surface is ambient Web globals (`fetch`, `crypto`, `console`, `setTimeout`). The RFC has to pick one.
  - "~0.2 ms" appears only in these RFCs. `bench/snapshot-bench.mjs` measures CLI process boot, and I found no committed results.
  - Per call, `restore_snapshot` reserves a new cage, checksums and validates the whole image, rebuilds the atom and shape tables, recompiles RegExps and reloads modules (`snapshot.rs:1149-1456`).
  - The prelude snapshot skips intrinsic bootstrap and freezing. It does not skip loading and evaluating the user's module on every call, which will dominate for any module with dependencies.
- **Why fundamental:** the first two points decide what the JS-visible surface can be, so they cannot be left to implementation.
- **Instead:**
  - Serve clock, entropy and console through builtins that dispatch to a per-VM host table bound after restore. Nothing lives in the heap, so it is snapshot-safe.
  - Pass privileged I/O as explicit capability arguments.
  - Split restore into verify-once and cheap instantiate.
  - Snapshot after module top-level init, keyed by module hash, where init is cap-free.

### 5. The `JsEngine` boundary caps what the seam can deliver

- **Issue:** arguments arrive as `&[exact_plan::Value]`, an owned Rust tree, and results leave as `value_bytes`. Through that interface the best `ibex-seam` can do is one direct tree walk each way with no JSON text. That is a real gain, but it is not zero-copy; `intern_host_string` itself copies into the arena (`crates/ibex-seam/src/lib.rs:276`). The seam's measured wins (pre-shaped rows from a declared shape, `RowCursor`, borrowed strings) need a Contract-row entry point that `call_stateless` lacks. `ContractShape` also has no bytes or integer variant (`lib.rs:33-41`), although the RFC routes `Uint8Array`s through the codec.
- **Why fundamental:** zero-copy sharing is goal 3 of LLP 0000 and the stated bar in NOT-DOING. With the boundary fixed, Exact3 gets a faster Hermes but not the seam.
- **Instead:** for Phase 1, call it "direct, JSON-free marshaling" and gate on a measured crossing cost. Specify the boundary that carries Contract rows into JS as its own step with an owner.

## Open Questions

| # | Recommended direction | Confidence |
|---|---|---|
| 1. Cache and cookie profiles | Yes to two profiles, defined in `exact-grants` and the transport layer, not in ibex3 or as a `URLCarrier` knob. Ship only the isolated default now. For the shared profile: partition per app, do the cache lookup after grant admission, keep cookies and credentials off, and have the replay log record the delivered response. This is an Exact3 question and should not block this RFC. | 70 |
| 2. Sync vs async fs | One Promise-returning surface and no `readFileSync`. In stateless calls, pass file contents as arguments; if a call must read, the carrier does the bounded read and settles before the final drain (issue 1, option 2). A sync read blocks where fuel cannot interrupt, and document leases can block unboundedly. | 75 async-only; 60 contents-as-arguments |
| 3. Where `ibex-web-core` lives | Split by what the code needs. Anything that must be an intrinsic lives in ibex3, feature-gated: `DataView`, `DOMException`, `structuredClone`, `TextEncoder`/`TextDecoder`, `URL`. Natives in a snapshot are identified by `BuiltinId`, and the only host-native hook I found, `make_host_cap_fn`, is rejected by snapshots. The fetch object model (`Headers`, `Request`, `Response`, `AbortController`, streams) is written in JS/TS in Exact3's `js/` workspace and compiled to `.ibc`. | 70 |
| 4. Snapshot vs cold `.ibc` | Yes to a snapshot, after measuring in-process per-call cost on a flagship module: `Vm::new` plus prelude, against `from_snapshot`, against module init. Embed the prelude snapshot at build time so it is version-locked with the VM (it is bound to `SNAPSHOT_VERSION` and to heap geometry derived from `max_heap_bytes`), and verify it once per process. Extend to post-module-init snapshots. | 75 snapshot beats re-running the prelude; 60 per-module snapshot is the larger win |
