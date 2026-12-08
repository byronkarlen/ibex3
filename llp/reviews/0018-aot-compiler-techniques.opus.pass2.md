# Panel Review (Pass 2): LLP 0018 & 0018.000–0018.004 — Opus

- **Documents:** `llp/0018-aot-compiler-techniques.research.md`, `llp/0018.000`–`0018.004` (Pass 2 Revised Draft)
- **Reviewer:** Seat 4 (Weight 4) — Opus (`claude -p --model opus --effort xhigh ...`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

Not ready to implement. I found four fundamental problems; the first is directional and the other three are soundness gaps.

### 1. The program targets the wrong tier, so it doesn't fix the binding Hermes misses (directional)
- **Issue:** The binding bar is "interpreter-first, shippable bytecode" (LLP 0000 §4) and "from AOT bytecode" (NOT-DOING). Against that bar, two of the three cited misses don't hold up:
  - **`exact3-spring` and `exact3-sumtree` are measured on a control arm.** In the Gate 1 harness, `ibex3-aot` is labelled "Fable's 4th control arm" (`bench/gate1-exact3-bench.mjs:13-15`). The production arm, `ibex-ts-native`, already runs these at 0.54 / 1.87 ms, 12–16× under Hermes.
  - **The real misses are on tiers this program barely touches** (`bench/results-gate1-exact3.json`, ratios vs Hermes):

    | Workload | Plain interpreter | `ibex-ts-ibc` OTA fallback |
    |---|---|---|
    | `exact3-spring` | 15.60 ms (1.77×) | 21.24 ms (2.41×) |
    | `exact3-sumtree` | 36.17 ms (1.60×) | 43.19 ms (1.91×) |
    | `exact3-pair-b` (not cited) | 5.67 ms (1.09×) | 6.12 ms (1.18×) |

    None of 0018.000, 0018.001, 0018.002 or 0018.003 §2.1 touches the interpreter.
  - **`j6-marked`'s "miss" is not caused by RegExp.** The interpreter is at 1.018 ms (0.77× Hermes) and AOT at 1.342 ms, both running the same VM RegExp code. The gap is in the AOT tier, most likely the non-PGO runtime library that 0018.004 already identifies.
  - AOT is currently slower than the interpreter on spring and j6. That breaks LLP 0005.006's "AOT MUST beat interpreter-only" success bar.
- **Why it's fundamental:** The headline justification ("fixes the real Hermes-bar misses") is false for the tier that binds, and work goes to kernels that Fork A assigned to `ibex-ts`.
- **Fix:**
  - Move 0018.004 §2.3 (PGO runtime-library parity) to step 0 and re-baseline before setting any targets.
  - Make `Math.*` speedups work in both tiers: add exp/cos/sin/min/max/log/floor/ceil/trunc/round/fround/clz32 to `ibex_try_call_native_fast`. `dispatch_native.c` already has sqrt/abs/imul/pow.
  - Rewrite the exact3 acceptance criteria as "`ibex3` and `ibex-ts-ibc` ≤ 1.0× Hermes on spring/sumtree/pair-b".
  - Justify 0018.000–0018.002 on real-app selective-AOT workloads under LLP 0005.006, not on `ibex-ts`-owned kernels or micro-benchmarks already at 0.22–0.36× Hermes.

### 2. 0018.003: "Math is frozen" does not mean "Math's methods are the real built-ins" (soundness)
- **Issue:** Lockdown freezes whatever is on `Math` at that moment. Snapshot restore treats snapshot bytes as untrusted, then calls `lockdown_intrinsics()` or `harden_restored_intrinsics()` (`snapshot_restore.rs:425-430`). A snapshot saved from a `--no-lockdown` run with `Math.min = f`, or crafted bytes, leaves a guest function in place. The flag gets set anyway, the AOT code inlines native `min`, and the interpreter calls `f`.
- **Why it's fundamental:** This breaks interpreter == AOT parity, which is the core differential check. The `fast_leaf` change in 0018.000 and the loop work in 0018.001 inherit the same assumption.
- **Fix:** At lockdown/harden time, check that each inlinable `Math.<m>` slot is a data property holding the native function with the expected `BuiltinId`. Publish a per-method pristine bitmask (the spare bits of `vm_fast_flags` are enough) and guard on that method's bit. Never derive it from snapshot bytes.

### 3. 0018.000: the int32 path has no overflow exit, and the self-binding misses ES modules (soundness and applicability)
- **Overflow:** The `i32` entry checks `Add`/`Sub` overflow but never says what happens when it fires. There is no frame to fall back into mid-recursion, and restarting the outer call would charge fuel twice.
  - **Fix:** On overflow, tail-call the `f64` version, which is total over the same inputs, sharing `budget_io` and `depth`. Alternatively, allow `i32` only when every non-bitwise op is range-proven or immediately truncated with `|0`.
- **Self-binding:** The recursion only works when the function refers to itself as a global (`GetGlobalById`), which only happens in scripts. In modules, every root symbol becomes a captured cell (`scope.rs:557-559`), so `num_upvalues == 0` rejects module `fib`. The `m-fib36` speedup is script-only, and Exact3 runs modules.
  - **Fix:** Allow exactly one upvalue, the function's own declaration cell, when scope analysis proves it is never reassigned. Check `cell == current closure` once at entry.

### 4. 0018.003: the RegExp fast path's own example breaks its no-backtracking rule (soundness)
- **Issue:** The RFC lists `^##\s+(.+)$` (with the `m` flag) as covered by a linear, non-backtracking plan. But `\s` overlaps `.` (space, tab, NBSP, U+2000–200A, U+3000, U+FEFF), and `\s` also matches line terminators. The greedy `\s+` therefore has to give characters back: `"##   "` at end of line should capture `" "`, and `"##\nfoo"` matches across lines.
- **Why it's fundamental:** This is wrong match results on the exact pass that motivates the work (the `j6-marked` headings), so Test262/ES behaviour diverges.
- **Fix:**
  - The plan builder must prove that each greedy run's character class doesn't overlap whatever can start the next segment, using full ES `\s`, `.` and line-terminator sets for UTF-16. Otherwise fall back to the existing engine, or add an explicit bounded give-back rule.
  - Today fuel is charged per engine step, and exceeding `MAX_BACKTRACK_STEPS` throws a catchable RangeError. Define the fast path's fuel charge explicitly instead of claiming "exact `fuel_spent` parity".

### Claims I checked that hold
- When fuel is unlimited with no deadline, interrupt handle or profiler, `ibex_slow_budget` never pauses.
- Native calls are not charged fuel, so inlining `Math.*` keeps fuel parity.
- `math_obj` can be kept current after GC through the existing `sync_state_from_heap`.
- The write barrier is purely generational, so skipping it for objects still in the nursery is sound.
- Values written back from loops pass through `f64_to_u64`, which canonicalizes NaN.

### Per-RFC verdicts
- **0018.000 — FIX:** issue 3, plus the pristine-`Math` guard from issue 2.
- **0018.001 — FIX:** the loop mechanics are sound; re-anchor its acceptance criteria (issue 1) and use the pristine-`Math` bit (issue 2).
- **0018.002 — READY:** sound, but lowest priority because its targets are already at 0.22–0.33× Hermes.
- **0018.003 — FIX:** issues 2 and 4, plus the both-tier `Math.*` fast paths from issue 1.
- **0018.004 — READY:** run its benchmark-hygiene fix first.

Confidence that these four are real and blocking: about 85%.
