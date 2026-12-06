# Panel Review — LLP 0016 Sub-RFCs (Pass 2, fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model fable --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel RFC review (`skills/panel/SKILL.md`, Pass 2, HEAD `162063e`)

---

**Verdict: Ready with targeted fixes** — 0016.000 needs two amendments before build; 0016.001–.004 are directionally sound. **Confidence: 75.**

Nothing was built or run; these come from reading the six documents against HEAD `162063e`. The Pass 1 reshapes hold up: the HEAD facts in research §2 are accurate. Five issues remain, most serious first.

## 1. The `NativeHostHooks` half of `HostBoundary` cannot be built as specified
**Affects:** 0016.000 §2.2; inherited by 0016.002 ("`NativeRuntime` batch-drain") and 0016.003 (stacks on `NativeHostHooks` transcripts).

**Issue**, all in `crates/ibex-native-abi/src/runtime.rs`:
- **No VM access.** `before_call` (`:59-68`) receives no `&Vm`, so `vm.capture_raw_stack()` at the call is impossible.
- **No per-call identity.** `on_async_settled` is passed `p.op_decl_id` (`:1207-1211`, `:1243-1247`), the op declaration id. Two concurrent calls to the same op are indistinguishable, so `PromiseSettle{seq}` cannot be attributed.
- **No pending decision.** Async `ReplayOk`/`ReplayErr` return an already-settled promise (`:861-886`). A hook-backed model can never hand the `SchedulePolicy` a pending native promise.
- **Second event loop.** Real pending settlements arrive only through `NativeInbox` and `drain_turn` (`:1144`), outside `TurnDriver`; `ibex-agent` does not depend on `ibex-native-abi`. `poll_replay_events` injects events only (`:1187-1194`).
- **No room to patch.** `runtime.rs` is 1,483 lines, and research §2.6 omits it from the near-cap list.

**Why fundamental:** the suite's unifying claim is one witness for Exact3 modules and agent turns, and Exact3 modules are the product (`RULES.md:3`). The research doc's "ibex-native-abi (read-only hooks)" is wrong: schedule exploration, per-call stacks and replay all need API changes there.

**Change:**
- Scope 0016.000's `HostBoundary` to `ToolRegistry` for both `CodeSpec::Module` and `AgentSnippet`; modules can call `tools.*`, so the witness is still unified.
- Move native interception to a separately dated deliverable that:
  - extracts the async/`drain_turn` code out of `runtime.rs` first;
  - adds a per-call `call_id` and `&Vm` to `before_call` and `on_async_settled`;
  - adds `NativeCallDecision::ReplayPending`, settled through the inbox;
  - defines the `WirePayload` to `ReplayValue` mapping, including handles.
- Delete the native claims from 0016.002 and 0016.003 until that lands.

## 2. Two async paths survive, so production async turns stay unrecordable
**Affects:** 0016.000 §2.1; 0016.003 §2.4.

**Issue:** §2.1 keeps `ToolOutcome::Async(Value)` "for external worker RPC" beside the new `PendingAsync`. On HEAD that is the only async tool implementation:
- `crates/ibex-agent/src/bin/ibex3-agent.rs:468-486` creates the host promise.
- The binary's own `'drive` loop (`:673-910`) settles it at `:831` and `:867`, outside `TurnDriver`.
- The `Async` arm in `tools.rs:539-551` records nothing to the replay sink.

**Why fundamental:** `PromiseSettle` would be recorded only for `HostModel`-fabricated turns. The "prod-to-regression capture" in 0016.003 cannot capture a real agent turn. It also contradicts 0016.002's "one queue, zero duplicate event loops" and "Delete; don't deprecate" (`RULES.md:57`).

**Change:**
- Delete `ToolOutcome::Async(Value)`.
- Make `TurnDriver` own every host promise: handlers return `PendingAsync(seq)`, and the driver exposes `settle(seq, Result<ReplayValue, String>)` plus a "blocked on external settlement" return.
- Have the worker binary feed `tool_result` frames into that queue. This records `PromiseSettle` in one place and shrinks the 1,453-line `ibex3-agent.rs`.

## 3. The crash-at-commit mechanism is catchable on HEAD
**Affects:** 0016.002 §2.4.

**Issue:**
- `set_fuel_budget(0)` only zeroes counters (`crates/ibex-vm/src/fuel.rs:34-38`).
- `budget_exhausted()` tests `timed_out || interrupted_abort || overdraw_exceeded || status == DISPATCH_BUDGET`, not remaining fuel (`fuel.rs:63-72`). Its doc comment says an ordinary throw never sets it, "even one raised after the turn's last fuel unit was spent."
- So the `SIMULATED_CRASH` denial goes through `record_throw` as an ordinary throw, and guest `catch` runs until the next fuel check.

**Why fundamental:** a guest that compensates in `catch` turns the "crash" into a handled fault. The runner then reports convergence for code that would corrupt state on a real crash — a false negative in the one oracle meant to catch that.

**Change:**
- Do not use fuel. `CommitTrackedHostModel` latches `crashed` after commit *c* and refuses every later operation.
- The runner discards the VM unconditionally, whatever the guest's outcome.
- Remove the `end_turn_if_spent` claim from the RFC.

## 4. `RetentionChecker`'s default decision is likely a false positive in snippet mode
**Affects:** 0016.001 §2.3.

**Issue:**
- `charged_bytes()` includes `aux_bytes`, the atom, shape and symbol tables (`crates/ibex-heap/src/gc.rs:310-323`, `crates/ibex-vm/src/vm.rs:826`).
- Every `run_module` appends a `LoadedModule` plus `mod_strings` and template roots (`crates/ibex-vm/src/modules_rt.rs:381-388`). Nothing unloads them outside template reset (`realm_template.rs:833`).
- A persistent realm running snippet turns therefore accumulates per-turn module state, so the default `max_growth_bytes = 0` is likely to trip.
- That growth sits in `ModuleStrings`/`Templates`/`Atoms`, the categories §2.3 step 5 filters out, so the report would be `RETENTION_LEAK` with an empty retainer diff.

**Why fundamental:** an unexplainable `Error` at default configuration undermines the oracle the first time it is used.

**Change:**
- Load code once; each turn is a `call_value` on one export, with snippets wrapped as a function export.
- Decide on user-root byte growth from the histogram, which can be explained.
- Report the raw `charged_bytes()` delta as advisory "unattributed growth".

## 5. Rules: one buildable spec, four speculative ones, and an unmeasured gate
**Affects:** all five RFCs; research §5.

**Issue:**
- **Dates.** `RULES.md:60-65` requires an implementer and a date, and only implemented specs bind. All five carry the authoring date 2026-12-06 and no build date. 0016.001–.004 specify about 20 files against a `TestWorld` API that does not exist; issues 1–3 show that detail already drifting.
- **Gate.** Research §5 asserts `cargo test --workspace` stays "strictly inside" 60s (`RULES.md:12`) with no measurement. The new crate adds compile and test time to the gate, with defaults of 64 schedules, 256 trials and five scaling sizes "in unit tests".
- **Scope trade.** `NOT-DOING.md:9` says everything not required by the Hermes bar does not exist, and `:51-52` requires naming what comes off the doing-list. Research §5 names nothing; archiving the 0014 links frees slots, not work.

**Why fundamental:** this is the cross-check the rules exist to enforce, and it is cheap to satisfy now and expensive after 20 files exist.

**Change:**
- Give 0016.000 a real landing date and treat it as the only binding spec.
- Mark 0016.001–.004 as proposals, re-validated against the landed API before each is built.
- State the current measured gate time and a hard budget for `ibex-verify`'s blocking tests; everything exploratory goes behind `#[ignore]` or the CLI.
- Add the one-line "unblocks X / takes Y off" to research §5.
