# Panel Review — LLP 0016 Sub-RFCs (Pass 2, grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -p ... -m grok-4.7 --effort xhigh --permission-mode plan`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel RFC review (`skills/panel/SKILL.md`, Pass 2, HEAD `162063e`)

---

I'll read the revised 0016 suite, the rules, and the HEAD code those RFCs depend on, then report only remaining load-bearing issues.The suite is short enough to check its load-bearing claims against the VM, agent, and seam code at `162063e`.**Still needs reshape.** Confidence: 74.

The five-RFC split and the Pass 1 deletions can stand. The keystone event loop cannot. Two oracles still measure the wrong thing.

### 1. Settlement is modeled as a TurnDriver queue of pre-baked results. Both real hosts complete later, and they checkpoint microtasks differently.
**RFCs:** 0016.000, 0016.002 (and every checker that consumes `HostJournal`).

`0016.000` §2.1 registers `(HostPromise, seq, due_after_ms, settlement: Result<ReplayValue, String>)` on `TurnDriver`, and `0016.002` §2.2 permutes that ready-set as the only legal schedule ("one queue").

That is not either host on `162063e`:

- The agent worker does not know the result at the call. `crates/ibex-agent/src/bin/ibex3-agent.rs:467-486` mints a `HostPromise`, stores it in `pending_calls`, and returns `ToolOutcome::Async`. The value arrives on stdin. `ibex3-agent.rs:812-831` resolves **one** promise, then loops back into `drive_timers_and_microtasks` (`driver.rs:297`), which drains microtasks before the next result.
- Native async is a second loop. `NativeRuntime::drain_turn` (`crates/ibex-native-abi/src/runtime.rs:1136-1232`) applies the whole inbox, calls `resolve_host_promise` on each item, and does not drain microtasks between them. `on_async_settled` runs only after that choice (`runtime.rs:1207`). `TurnDriver` is not on this path.

A `SchedulePolicy` on `TurnDriver` cannot reorder native inbox delivery, and a journal that does not record the checkpoint mode is not one witness. Replaying a native batch on the agent per-settlement driver changes `Promise` reaction interleavings. `HostBoundary` as a recording adapter does not close that.

**Change:** One late-completion ready-set. Registration stores only `(promise, seq, tool)`. `complete(seq, result)` is called from the worker `tool_result` path, from `NativeInbound`, and from a `HostModel` when a simulated completion becomes ready. `SchedulePolicy` picks among completions that have actually arrived. `HostJournal` records `DrainMode` (`PerSettlement` for the agent loop, `Batch` for `drain_turn`). DST and `StrictSeq` both consume that mode. Do not treat `due_after_ms` plus a value known at the call as the production or native model.

### 2. The crash cut is still a catchable tool error. `set_fuel_budget(0)` does not make it uncatchable.
**RFC:** 0016.002 §2.4. Same-version retry and `v1 → v2` upgrade rehearsal both depend on it.

The spec returns `ToolError::Denied { reason: "SIMULATED_CRASH" }` and calls `vm.set_fuel_budget(0)`, citing `end_turn_if_spent` (`fuel.rs:85-106`).

`set_fuel_budget` only writes `fuel_remaining_u64` / `fuel_remaining` (`fuel.rs:34-38`). It does not set `DISPATCH_BUDGET` or clear the in-flight `fuel_budget_left`. `budget_exhausted` (`fuel.rs:67-72`) ignores remaining fuel. `record_throw` (`fuel.rs:85-91`) therefore installs a guest exception. `tools.rs:571` turns `Denied` into a catchable `CAP_DENIED`. `finally` and later commits run before the next slice refill. `settle_fuel_slice` (`fuel.rs:345-358`) also adds an active slice's leftover back into `fuel_remaining_u64`, so a later `charge_runtime_fuel` undoes the zero.

**Change:** After the durable commit, stop the turn with the existing uncatchable path: `mark_budget_exceeded()` (`fuel.rs:188-191`) or `InterruptKind::Abort` (`interrupt.rs:155-159`), and do not return a JS exception. The cap trampoline must see `budget_exhausted` before `record_throw`. Drop `ToolError::Denied` as the crash signal.

### 3. Retention pass/fail is `charged_bytes()`, which includes immortal aux the histogram refuses to explain.
**RFC:** 0016.001 §2.3.

`charged_bytes` (`gc.rs:310-323`) is nursery + old + external + template watermark + host arena + `aux_bytes`. `collect_major` compacts the cage and rebuilds `external_bytes`; it does not drop atoms. `AtomTable::try_intern` (`string.rs:971-994`) only `charge_aux`s. Shapes do the same (`shape.rs:167-175`). A turn that mints a fresh string or property key grows `charged_bytes` forever after the object graph is collected.

The leak rule is `growth_2 > max_growth_bytes` with default `0` (`0016.001` §2.3 step 6). The histogram walks user roots and excludes `Atoms` (`0016.001` §2.3, matching `inspect_hooks.rs:889-893`). Ordinary guest code fails, and the retainer path does not name the bytes that failed.

**Change:** Decide the leak on post-`collect_major` user-reachable bytes only (compacted old-space + live `external_bytes`, or the histogram's own `total_self_bytes`). Report atom and shape aux growth as a separate advisory counter. Keep default `0` for the user graph, where a cache of size `≤ k` still plateaus.

No other directional issue. Boundary checks, canaries, `PureReplay`, and the `CapManifest` split are buildable as written.
