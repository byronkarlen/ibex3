# Panel Review — LLP 0016 Sub-RFCs (Pass 2, opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel RFC review (`skills/panel/SKILL.md`, Pass 2, HEAD `162063e`)

---

I found four load-bearing problems and one smaller but real one. The overall direction holds up and nothing needs another suite-wide reshape. The fixes sit in 0016.000 §2.1–2.2, 0016.002 §2.4–2.5 and 0016.001 §2.3.

**Verdict: Ready with minor targeted fix**, though fixes 1–3 are more than cosmetic. Confidence: 78.

---

### 1. The production async path still bypasses the new queue, so real captures never record `PromiseSettle`
**Affects:** 0016.000 (Deliverable 1), 0016.003 §2.4, 0016.002 §2.2

- 0016.000 §2.1 adds `ToolOutcome::PendingAsync` but keeps `ToolOutcome::Async(Value)` "for external worker RPC".
- On HEAD that worker path is the only real async tool path in the repo:
  - `ibex3-agent.rs:465-483` mints a `HostPromise` and returns `ToolOutcome::Async`.
  - `ibex3-agent.rs:827` and `:863` call `vm.resolve_host_promise` / `reject_host_promise` directly from the binary's own `'drive` loop, outside `TurnDriver`.
- `tools.rs:539` records no journal event on that branch.
- **Result:** production turns are exactly the ones that need recording (S6 / C6), and they still emit no `PromiseSettle`. The explorer in 0016.002 explores settlement orders in a loop production doesn't run. Pass 1 tried to remove the two-event-loop split; this keeps it.

**Change:**
- Delete `ToolOutcome::Async(Value)`; this is pre-1.0, so delete rather than deprecate.
- Let `PendingAsync` be completed from outside the driver: `TurnDriver::complete(seq, Result<ReplayValue,String>)`.
- Migrate the binary's `tool_result` handling to call `driver.complete(...)`.
- Make `TurnDriver` the only caller of `resolve_host_promise` / `reject_host_promise` in `ibex-agent`.
- Add a test: a capture from the real worker protocol round-trips through `StrictSeq`.

### 2. `HostBoundary` bridges the wrong pair for Exact3 modules
**Affects:** 0016.000 §2.2, plus every module-mode use in 0016.002 and 0016.003

The native half (`NativeHostHooks`) can't deliver what the suite promises:
- **No stack capture:** `before_call` and the other hooks get no `&Vm` (`runtime.rs:59-66`), so per-call `capture_raw_stack()` is impossible.
- **No scheduling control:** for async ops, `ReplayOk` / `ReplayErr` return an already-settled promise (`make_resolved_promise`, `runtime.rs:869-884`). There is nothing pending to reorder, delay or crash-cut.
- **A separate queue:** native settlement order comes from `NativeRuntime::drain_turn`'s inbox batch (`runtime.rs:1144-1195`), not from `TurnDriver`.
- **`HostModel` can't back it:** the trait only has `register_tools(&mut ToolRegistry)`.

Meanwhile, the Exact3 module host path that does exist on HEAD — `exact:*` imports through `CapabilityResolver::resolve(&mut Vm, pkg, cap)` (`modules_rt.rs:71-104`) — is bridged by neither adapter. 0016.003's `AuthorityDiffer` assumes those bundles exist, but `TestWorld` has no way to run them.

**Change:**
- Make the single interception point the CapTable `CapCallback` wrapper. It has `&mut Vm`, and `ToolRegistry::make_callback` already builds one.
- Ship a `VerifyCapabilityResolver` that resolves `exact:*` caps to `HostModel`-backed callbacks through that same wrapper.
- Replace `register_tools` with `HostModel::call(key, args) -> Sync | Pending | Err`.
- Defer the `NativeHostHooks` adapter until an in-repo Swift/Kotlin module exists; research §4.2 #6 already says there is none. If you keep it anyway, budget it as an `ibex-native-abi` change (`&mut Vm` in the hooks plus a pending replay decision), not "read-only hooks".

### 3. The crash cut in `CrashRestartRunner` doesn't stop the guest, so the oracle's ground truth is wrong
**Affects:** 0016.002 §2.4

The RFC says returning `SIMULATED_CRASH` plus `vm.set_fuel_budget(0)` makes the crash uncatchable. On HEAD it doesn't:
- `set_fuel_budget` (`fuel.rs:34-38`) changes neither `state.status` nor the in-flight slice (`fuel_budget_left`).
- `budget_exhausted()` (`fuel.rs:66-71`) never looks at `fuel_remaining`.
- So `record_throw` → `end_turn_if_spent` (`fuel.rs:85-106`) records the crash as an ordinary catchable throw.
- The guest's `catch` then runs until the slice drains, and can make more tool calls that write durable state after the "crash". The restarted world inherits an impossible state, which corrupts `UPGRADE_NON_IDEMPOTENT_MIGRATION` in both directions.
- Commits that happen inside `PendingAsync` settlements run at idle, with no JS frame to abort at all.

**Change:** cut inside the model, not the VM.
- At commit *c*, snapshot `D_c = state_snapshot()` and latch the model dead: every later operation errors and leaves state unchanged.
- Restart from `D_c` no matter what the abandoned VM does.
- Delete the fuel latch.

### 4. `RetentionChecker` will report a leak on every clean agent snippet
**Affects:** 0016.001 §2.3

- In one persistent realm, each snippet "turn" compiles and loads a new module.
- Per-module roots are kept for good: `mod_strings` and `obj_tmpl_slots` (`vm_config.rs:363-376`). The only place they are cleared is a realm-template reset (`realm_template.rs:834`).
- So `charged_bytes()` grows on every turn, `growth_2 > 0`, and `RETENTION_LEAK` fires.
- The histogram also excludes `ModuleStrings` and `Templates`, so the report would point at no growing user path.

**Change:**
- Define a retention "turn" as one more call to the same loaded entry point: a module export or a handler closure, loaded once.
- Reject snippet re-evaluation in this mode, or measure only bytes reachable from user roots.

### 5. `PerturbationSweep`'s headline attribution says nothing useful
**Affects:** 0016.002 §2.5

- Changing `now_ms` makes `ClockRead #0` differ on every run by construction, and distinct seeds do the same to `RngDraw #0`. "First diverging `ClockRead` index" will always be 0.
- `HostClock::Callback` is a plain `Fn() -> i64` with no VM access (`driver.rs:60-63`), so there's no stack to attach to a clock read either.

**Change:**
- Attribute at the first observable that differs (`CapInvoke` arguments or response, the return value, or a throw), using the stack already captured for it.
- List the `ClockRead` / `RngDraw` journal indices consumed before that point as the likely inputs.

---

**Checked and fine:**
- **Rules:**
  - The working set really is 13/15 in `llp/current/`.
  - All new code is in new files.
  - Default `.ibc` output and the mobile binary are unchanged.
  - No `dispatch*.c` edits.
- **Retention measurement:** `charged_bytes()` (`gc.rs:310-323`) and relocation-invariant path histograms are the right measure.
- **Cut ideas stay cut:** `bisect.rs` and `HostModelFallback` are both deleted.
- **0016.004:**
  - `--check-boundaries` stays separate from fuel and replay comparisons, which is the right call.
  - Its `x!` hooks will land in `expr.rs` and `ts.rs`. Those are the files that strip `TSNonNullExpression` on HEAD, and they aren't on the RFC's "zero edits" list.

**Scope note:** the research doc doesn't add the line to `NOT-DOING.md` naming what the suite unblocks against the Hermes bar. Add it in the same commit that lands 0016.000, and treat 0016.001–.004 as not started until 0016.000 has shipped against one real agent or Exact3 workload.
