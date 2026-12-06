# Panel Review — LLP 0016 Sub-RFCs (Pass 1, grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -p ... -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel RFC review (`skills/panel/SKILL.md`, Pass 1, HEAD `162063e`)

---

I'll review the 0016 research note and all six sub-RFCs against RULES.md, NOT-DOING.md, and the HEAD code, read-only.The RFCs are loaded. Next I’ll check their load-bearing claims against the VM, compiler, agent, and seam code on this commit.**Needs major reshape.** Confidence: 82.

The shared kernel is right: one opt-in `ibex-verify`, per-trial `HostModel` (fork really does share `TaskBudget` and tool closures, `sandbox.rs:654-665`), legal host-order exploration only, static `CapManifest` diffs, and an honest in-file TypeScript subset. Five mechanisms the suite treats as load-bearing do not match HEAD, and they will either miss the bug they advertise or fail every real run.

No RFC is clean. These parts have no fundamental concern: `0016.000`'s world/oracle split, `0016.003`'s twin-template diff and `CapManifest` diff (`manifest.rs:40-59` matches the RFC), `0016.004`'s "unchecked, never guessed" rule for generics and imported types (`ts.rs:26-52` still has the types at lower time), and `0016.005`'s seam targets (`TypedSlab`, `DetachedBufferScope`, `HandleTable`, `end_seam_turn`, `IBW1`), which exist as described.

## 1. The cost meter cannot see the work it exists to catch

**RFCs:** `0016.001`, and any fuel signal in `0016.003` and `0016.005`.

`Array.prototype.includes` / `indexOf` on a dense array of length ≤ 4096 never enters Rust. `dispatch.c:691-694` returns from `ibex_try_call_native_fast` before `ibex_slow_call_native`. The C loop is `dispatch_native.c:512-537`, and it charges no fuel. Per-element fuel exists only on the slow path (`array_generic.rs:56-60`, called from `775`). `0016.001` §2.4 puts `charge_builtin_work` behind a Cargo feature and forbids `dispatch*.c` edits. That counter is not called on the path the verification plan uses (`arr.includes` inside a loop).

This is the oracle's reason to exist, and the rule that keeps it off the hot path also makes it blind. Shipping it reports "linear" for the quadratic case. `0016.003`'s `fuel_regression_warn_ratio` and `0016.005`'s branch side-table (extra guest opcodes, so fuel changes) then compare a number that is not element work.

**Change:** Delete `builtin-work-meter`. Keep absolute `max_cap_calls` and allocation ceilings. For complexity, diff `ibex-inspect` stacks only where fuel is already honest (bytecode, RegExp, the Rust slow path). Do not add a VM counter unless you are willing to edit `dispatch_native.c`, which this program should not do.

## 2. Retention identity does not survive the GC you call

**RFC:** `0016.001`.

`collect_major` is a semi-space evacuation of every reachable cell (`crates/ibex-heap/src/gc.rs:839-843`). `HeapNodeRef` is `Cell(HeapPtr32)` (`inspect_hooks.rs:93-97`). Snapshotting `S_k` and subtracting it from `S_2k` treats every survivor as newly retained and every old address as freed. The shortest-path story is also stronger than the graph: closures are named with `pc: 0` and only `fn_name` (`inspect_hooks.rs:739-746`), not `file:line:col`.

`external_gc_bytes` is not a live-byte counter. After a major GC it is rewritten as a trigger threshold, `live * 2`, floored at 4 MiB (`gc.rs:1081-1086`). The live total is `charged_bytes()` (`gc.rs:310-323`), which includes external bytes. Plateauing the threshold field stays stuck at the floor for small leaks and jumps when the threshold formula changes.

**Change:** After one `collect_major`, aggregate bytes by retainer-path string (root category + property/index labels, which the visitor already emits). Diff those histograms between the `k` and `2k` snapshots. Do not diff `HeapPtr32`s. Read `charged_bytes()`, not `external_gc_bytes`.

## 3. Canary taint flags its own journal

**RFC:** `0016.003`.

A secret source is a tool return (`0016.003` §2.3). The handler records that return in the bundle (`tools.rs:506-520`, `SyncCapReturn`). The scanner then walks `ReplayBundle` serialized output as a forbidden sink (`0016.003` §2.3 step 4). Every injected canary is a `CANARY_LEAK`. The watch set makes the remaining hits untrustworthy: reversed strings, base64 at three alignments, and every `≥ 8` character substring will collide with hashes, ids, and unrelated tokens.

**Change:** Scan only sinks that are not the injection record: other tools' arguments, console, thrown messages, and the turn result. Match the full canary plus its standard encodings. Drop substring, reverse, and interior-base64 matching.

## 4. Abort is not a commit barrier, and `plan()` is not an effect oracle

**RFCs:** `0016.002`, `0016.005`.

`InterruptHandle::Abort` is polled from `charge_fuel` / `charge_runtime_fuel` and from slice refill (`interrupt.rs:44-45`, `138-144`, `149-160`). `Pause` lands on the next top-level refill, not on the cap return (`interrupt.rs:161-174`). `DEFAULT_FUEL_SLICE` is 16,384 (`vm.rs:34`). The tool charges 1 fuel and then runs the handler (`tools.rs:486-491`), which returns a JS value into the guest. Abort requested inside the handler is observed later, after the guest has the result and has continued. `0016.002` §2.4 and `0016.005` §2.4 both require "commit, then stop before the guest sees it." That does not exist. `resolve_host_promise` also refuses to run while a frame is active or fuel-paused (`host.rs:890-894`), so a pause point is not a place to inject settlement either.

`plan()` is the wrong authority for `PLAN_EXECUTE_MISMATCH`. `EffectMode::StageDryRun` returns a placeholder `{staged, tool, args}` for both `Effect` and `Idempotent` tools (`tools.rs:395-447`) instead of the real result. Any later effect gated on that result differs from `execute()` on ordinary code.

**Change:** Crash and upgrade cuts belong in the `HostModel`: the Nth mutating op commits, then the harness drops the VM and retries against the saved model. Do not call `InterruptHandle` for this. Delete plan-vs-execute parity. Effect honesty is "this `Effect` ran twice on resume" and "this `Read` mutated the model," which the scripted host can see directly.

## 5. Boundary mode reintroduces the trap the research deferred

**RFC:** `0016.004`, against `0016` §4.2 item 1.

The research closes NaN-birth traps until real apps show they are worth the false positives (`0016` lines 61 and 83). `0016.004` §2.1 then defaults `number` to `typeof === "number" && !Number.isNaN`. TypeScript's `number` includes `NaN`, so `as number` on a real NaN fails a correct program.

`readonly` / `Readonly<T>` is implemented as `Object.freeze` on the parameter (`0016.004` §2.1). That freezes the caller's object for the rest of the turn. Test `.ibc` then throws on later writes that production `.ibc` allows, including writes that are not the callee's bug. `readonly` is not a runtime freeze.

**Change:** At an `as T` or `x!` site, test the value and throw. `number` means `typeof === "number"`. Do not freeze, and do not special-case NaN. Keep the unchecked diagnostic for everything else.

## 6. Async replay events are never recorded, and the rest of the suite assumes they are

**RFCs:** `0016.000`; blocks `0016.002`, `0016.003`, and `0016.005`.

`ClockRead` and `PromiseSettle` exist on the enum (`replay.rs:523-528`) and offline replay rejects them (`sandbox.rs:1321-1324`). Nothing emits them. `Date.now` is `clock.now_ms()` (`builtins.rs:74`) through a callback that only loads an atomic (`driver.rs:62-64`). Async tools record `CapInvoke` and return the promise (`tools.rs:539-550`); they do not record `PromiseSettle`. Playback, `MatchByToolArgs`, fuel-bisect, and prod-to-regression export therefore have no async witness to shrink. Existing bundles cannot become async-replayable by teaching the player a new arm.

Settlement is only legal once the frame is idle (`host.rs:890-894`), which is the yield loop in `drive_timers_and_microtasks` (`driver.rs:288-312`), not an arbitrary point in the journal.

**Change:** Specify two recorders before any consumer RFC: one clock wrapper that appends `ClockRead` while the VM is in the native call, and an async tool wrapper that appends `PromiseSettle` only when the driver settles at that idle loop. `0016.002` schedules choices at that same loop. Do not start `0016.003` capture or `0016.005` shrinking until a recorded async turn round-trips.

## 7. Branch instrumentation fights the other oracles

**RFC:** `0016.005`, coupled to `0016.001` and `0016.003`.

`--instrument-branches` stores into `globalThis.__ibex_cov` with ordinary guest opcodes (`0016.005` §2.2). `0016.001` flags new global keys as `HYGIENE_GLOBAL_POLLUTION`. Those opcodes also change `fuel_spent`, which `0016.001` and `0016.003` treat as a regression signal. Coverage-guided mutation is not required for the adversarial schema corpus.

**Change:** Ship exploration as the deterministic adversarial set plus `ddmin`. Leave the side-table out until a run shows the fixed corpus is too weak. `0016.004` before `0016.005` is the right order for `BoundaryType`; do not interleave instrumentation into that dependency.

`0016.002`'s calendar list, four effect predicates, and "no microtask reshuffling" can stay once issue 4's host script is the only scheduler. `0016.001` quiescence for leaked timers, unhandled rejections, and cap slots can stay. Do not default it to "every rooted pending promise is a deadlock" without excluding the turn's returned promise.
