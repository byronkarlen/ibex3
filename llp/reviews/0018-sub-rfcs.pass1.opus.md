# Panel Review — LLP 0016 Sub-RFCs (Pass 1, opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel RFC review (`skills/panel/SKILL.md`, Pass 1, HEAD `162063e`)

---

**Overall verdict: Needs major reshape.** The program asks the right question, but its foundation (0016.000) sits on the wrong host boundary, and its async-replay and witness-format assumptions don't hold against HEAD. Narrow 0016.000, keep the core of 0016.001 and 0016.002, put 0016.003 on hold, and cut the compiler half of 0016.004 and all of 0016.005 back to research triage. **Confidence: 80.**

Every one of the six RFCs has at least one fundamental issue below. None is clean.

---

### 1. The shared foundation only sees ibex-agent tools, but Exact3 modules reach the host by other paths
**Affects:** 0016.000, and through it 0016.001–0016.005.

**Issue:** `TestWorld`, `HostModel::register_tools(&mut ToolRegistry)`, `JournalResponder` and `ReplayBundle` all live in ibex-agent's tool world. On HEAD, an Exact3 app module never goes through `ToolRegistry`. It reaches the host three other ways:
- `ibex-native-abi`'s `NativeRuntime`. It already has its own replay and journal hooks: `NativeHostHooks::{before_call → NativeCallDecision, on_sync_result, on_async_settled, on_event_delivered, poll_replay_events}` at `crates/ibex-native-abi/src/runtime.rs:57-120`, and its own `pending_async` queue at `runtime.rs:184`.
- `exact:*` virtual capabilities through `HostCapResolve` (`crates/ibex-vm/src/modules_rt.rs:971`).
- `ibex-seam`.

None of the RFCs mention `NativeHostHooks`.

**Why it's fundamental:** RULES.md names Exact3 modules as the product. For one of those modules, every engine in the suite would see zero effects: fault-site sweep, settlement-order exploration, N+1 call counting, canary sink scanning, crash-resume, and upgrade rehearsal. The suite claims "Exact3/agent modules" but can only test agent code-mode snippets.

**Change:** Choose the target explicitly.
- **Option A (cheaper):** scope 0016 to ibex-agent code-mode turns. Then move the Exact3-only pieces out of this program: the seam half of 0016.004, and the seam and OTA parts of 0016.005.
- **Option B:** define the interception point as a small `HostBoundary` adapter with two implementations, the `ToolRegistry` invoke path and `NativeHostHooks`. Fault injection, settlement ordering and journaling then work the same way for both.

Do not build `HostModel` against `ToolRegistry` alone while claiming Exact3 coverage.

### 2. "Repair async offline replay" is really a missing recorder and a missing event loop
**Affects:** 0016.000 §2.1, which gates 0016.002 and 0016.003.

**Issue:** On HEAD, `ClockRead` and `PromiseSettle` are never emitted anywhere. The only events recorded are:
- `CapInvoke` and `SyncCapReturn` (`crates/ibex-agent/src/tools.rs:479, 516, 588`)
- `TimerFire` (`driver.rs:329`)
- `RngDraw` and `StopAtFuel` (`sandbox.rs`)

The `ToolOutcome::Async` and `ToolOutcome::RawJs` branches (`tools.rs:522-545`) record no response at all. The tool handler owns settlement: for example, `ibex3-agent.rs:466-485` sends a frame and settles later from `pending_calls`. `drive_timers_and_microtasks` (`driver.rs:290-394`) has no idea pending host promises exist; it returns as soon as no timers are left.

The clock is already virtual and deterministic (`driver.rs:62-65`), so a `ClockRead` queue adds nothing.

**Why it's fundamental:**
- Every existing async bundle is unreplayable by construction, because the responses were never recorded. The RFC's "100% compatible with v1 bundles" claim is therefore empty.
- 0016.002's `PendingSettleQueue` is not a feature of a test harness. It is a new event-loop primitive inside ibex-agent, and it changes the contract of `ToolOutcome::Async`.

**Change:** Rewrite step 1 of 0016.000 as "ibex-agent owns async settlement":
1. `ToolOutcome::Async` hands the driver a settle handle instead of a finished JS promise.
2. `TurnDriver` gets a settlement queue that interleaves with its timers.
3. `PromiseSettle` is recorded at the moment of settlement.
4. Bump `REPLAY_FORMAT_VERSION` instead of adding a backwards-compatible default; RULES.md says no compat shims before 1.0.

0016.002's schedule exploration then becomes nothing more than a choice policy over that one queue.

### 3. `ReplayBundle` is tied to one piece of code, so it can't be the shared witness format
**Affects:** 0016.000, 0016.003, 0016.005.

**Issue:**
- `ReplayBundle` embeds `source` and `source_sha256` (`replay.rs:651-666`).
- `replay_offline` rejects any hash mismatch, re-evaluates that snippet, and requires an exact `final_fuel_spent` match (`sandbox.rs`, offline replay body, roughly lines 1285–1482).
- The bundle has no `.ibc`, no entry function, no args, and no host-model state.

Consequences:
- An old-vs-new twin diff "over a ReplayBundle corpus" cannot run new code against old bundles.
- Module-entry trials (`.ibc` + entry + args), which 0016.001, 0016.002 and 0016.005 all use, cannot be represented.
- Any instrumented build fails replay on fuel.

Two related simplifications:
- `TurnOutcome` mostly duplicates the existing `AgentTurnReport` (`sandbox.rs:191-206`: `result_replay`, `error`, `logs`, `fuel_spent`, `taint_mask`, `tool_calls`, `replay`).
- Fuel-bisect is redundant. `ThrownReport` already carries `vm_frames` (`ibex-vm/src/diagnostics.rs:118-129`). For twin runs, fuel numbers from two different `.ibc` files aren't comparable, so bisecting on fuel can't locate a shared divergence point. The first mismatched journal event, plus the JS stack captured inside the host callback, is exact and cheap.

**Why it's fundamental:** 0016's main architectural claim is that everything compounds on one witness format. As written, that format can't carry most of the program's own trials.

**Change:** Split the artifact into three parts:
- `Scenario { code_ref (ibc hash or snippet), entry, args, host params }`
- `HostJournal { events }`
- optional `Expect`, with fuel equality only asserted when the ibc hash matches

`ReplayBundle` then becomes the special case "snippet scenario plus journal". Extend `AgentTurnReport` rather than adding a `TurnOutcome` type. Drop `bisect.rs`.

### 4. Scope: a new product surface with no NOT-DOING trade, and several checks that test the test doubles
**Affects:** research doc, 0016.002, 0016.005.

**Issue:**
- NOT-DOING.md says everything not required by the Hermes-speed and zero-copy bar "does not exist", and moving work onto the doing-list requires naming what comes off. The research doc does neither.
- It cites NOT-DOING.md as excluding a "Jest/Vitest clone" and a "time-travel UI/DAP". Neither appears in that file.
- The program adds about 25 named subsystems, 9 CLI subcommands, two compiler modes and a VM feature, all with the same implementer and date.

Two pieces test fakes rather than guest code:
- **`EffectClass` honesty (0016.002 §2.4).** `EffectClass` is declared by the tool (`tools.rs:21-31`), and the real tools live in the embedder. Checking that a `HostModel` behaves like its declared class verifies the fake written for the test, not the guest.
- **`UpgradeRehearsal` (0016.005).** It assumes a durable KV store. No guest-facing storage capability exists on HEAD; the only `exact:*` capabilities are http, crypto and similar. Durable state belongs to Contract/Rust.

**Why it's fundamental:** RULES.md says "Only implemented specs bind" and "Agents … add none". Six RFCs specifying unbuilt machinery is the corpus growth the rules exist to stop. Checks against fakes also give false confidence.

**Change:**
- Make the program: a narrowed 0016.000, the quiescence oracle, the fault-site sweep, and schedule DST.
- Move to research §4.2, with triggers: 0016.003's twin diff (until the artifact split in #3), the compiler mode of 0016.004, and all of 0016.005. Drop `EffectClass` honesty until the deferred C15 real-adapter conformance work exists.
- Add a NOT-DOING line that fences `ibex3-verify` explicitly, for example "not a general guest test runner", and name the doing-list item it displaces.
- Fix the NOT-DOING citations.

### 5. `--check-boundaries` would throw on idiomatic TypeScript, and its compiler footprint is understated
**Affects:** 0016.004, plus 0016.005, which depends on it.

**Issue:** `as T` is a compile-time override, routinely used where the runtime value intentionally doesn't conform yet. Checking every `as T` turns these into throws:
- accumulators like `{} as Acc`
- partial test fixtures like `({id: 1} as User)`
- `x as unknown as T`

Other semantic problems:
- Rejecting `NaN` for `number` by default is not TypeScript's semantics.
- `Object.freeze` on a `Readonly<T>` parameter freezes the caller's object permanently, so the error fires later at the caller's legitimate write, not at the callee's mutation.
- The `readonly` modifier on a parameter is invalid TypeScript outside constructors.

Coverage will be low. Types are restricted to the same file, yet `ibex-compile` already has a module resolver graph (`resolver_graph.rs`, `modules_bundle.rs`) and real apps import their types. `UncheckedBoundaryDiagnostic` will dominate the output.

The "5–10 line hooks" estimate is wrong:
- 18 `unwrap_ts` / `unwrap_parens_and_ts` call sites across `expr.rs`, `opt.rs` and `ts.rs` strip assertions on member, call and assignment paths (`ts.rs:26-52`). So `x!.foo()` bypasses the `expr_into` arm at `expr.rs:335-339`.
- `lower.rs` is at 1,473 of its 1,500-line cap.

Meanwhile, `ToolMeta.output_schema` is never validated at runtime on HEAD. It is only used for `.d.ts` generation (`tools.rs:679`), even though `validate_json_schema` exists (`json.rs:630`).

**Change:**
- Ship runtime `output_schema` validation as an opt-in check of about 10 lines in the `tools.rs` invoke path.
- Either cut the compiler mode down to `x!` plus explicit trust-boundary sites (`JSON.parse(...) as T`, tool and seam outputs), resolving type-only imports through the existing resolver, or defer it.
- Remove 0016.005's dependency on `ibex_compile::BoundaryType`.

### 6. `builtin-work-meter` breaks its own constraints and fixes the wrong thing
**Affects:** 0016.001.

**Issue:**
- The `Array.prototype.indexOf` / `includes` fast path is C (`dispatch_native.c:512-560`). It scans up to 4,096 elements and charges no per-element fuel. A Rust `#[cfg(feature)]` can't gate it without editing `dispatch*.c` and passing `build.rs` defines, which contradicts the RFC's "NEVER modifies dispatch*.c".
- The workspace uses `resolver = "2"`, and CI runs `cargo test --workspace --all-features`, `clippy --all-features`, and `cargo test --workspace` (`ci.yml:34, 38, 103`). Because `ibex-verify` enables the feature, it gets unified into every VM test build. The blocking `test` check would then no longer exercise the shipped configuration (meter off).
- Many builtins already charge fuel proportional to work: `builtins.rs:880` charges `len`, `object_fast.rs:241` charges `n/32`, and `array_generic.rs:720` charges by join bytes.

**Why it's fundamental:** Fuel is the CPU containment budget. Undercounting is a containment gap, and a parallel test-only counter hides that gap instead of closing it.

**Change:** Delete the feature. Charge proportional fuel (for example `alen >> 6`) in the remaining fast paths in the default build, which is one subtraction per call and outside the dispatch loop; measure it against the Hermes bar. Cost envelopes then need no second counter.

### 7. The compile-time instrumentation corrupts the oracles meant to consume it
**Affects:** 0016.004 × 0016.005 × 0016.001 / 0016.003.

**Issue:** `--instrument-branches` emits `globalThis.__ibex_cov[id]++`, and `--check-boundaries` adds helper calls. Both:
- shift fuel, which breaks cost envelopes, fuel receipts, and replay's fuel equality;
- add a global, which trips 0016.001's own `HYGIENE_GLOBAL_POLLUTION` check;
- fail outright when lockdown freezes `globalThis` for multi-package sessions (`lockdown.rs:417`).

**Why it's fundamental:** Together, the RFCs produce test artifacts that differ from what ships, and then feed them to oracles that assume they match.

**Change:** State that instrumented builds are exploration-only and never feed the fuel, cost, or diff oracles. Pass coverage counters through a module-private host binding instead of `globalThis`. Better still, drop coverage guidance for now: with ~33 µs resets, schema edge-case enumeration plus seeded random inputs gets most of the value.

### 8. The retention oracle compares node IDs that a compacting GC moves
**Affects:** 0016.001 §2.3.

**Issue:** `visit_heap_graph` identifies nodes by their `HeapPtr32` address (`inspect_hooks.rs:344-410`). `collect_major` is a stop-and-copy compacting collector (`ibex-heap/src/gc.rs:839`). The plateau protocol diffs live-node sets S_k and S_2k across separate major GCs. Since every cell moves on each major GC, "newly retained nodes" is meaningless.

Separately, the protocol needs many turns in one live realm, which conflicts with `TestWorld`'s reset-every-trial model. The RFC doesn't say this.

**Change:** Compare stable structural keys: aggregate by root category plus edge-label path signature plus cell kind or shape, and report the signatures whose retained size grows from k to 2k. Declare a separate persistent-realm mode for this oracle.
