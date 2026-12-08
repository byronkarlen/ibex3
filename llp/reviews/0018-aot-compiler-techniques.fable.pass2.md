# Panel Review (Pass 2): LLP 0018 & 0018.000–0018.004 — Fable

- **Documents:** `llp/0018-aot-compiler-techniques.research.md`, `llp/0018.000`–`0018.004` (Pass 2 Revised Draft)
- **Reviewer:** Seat 2 (Weight 2) — Fable (`claude -p --model fable --effort xhigh ...`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

**Not ready as a set: four of the five RFCs need fixes, and only `0018.004` is ready.** The overall direction (lean unboxer, cut SINK, C1-only RegExp) holds up against the code. Nothing was built or run; these findings come from reading the code and the committed bench results.

## 1. `0018.000` §2.1–2.3: zero-frame recursion has three holes

- **Failed speculation has no exit.** The i32 entry checks overflow on non-bitwise ops, and the JS `fib` calls `fib(n - 1)` with no `| 0` (`bench/ibx-bench.mjs:177`). The only sentinel is `DISPATCH_STACK_OVERFLOW`, which becomes a `RangeError`. There are no frames to rematerialize, and re-running framed double-charges fuel already debited through `budget_io`.
- **The gate is a cached bit over inputs mutated outside any setter.** `Vm::profiler` is `pub` (`vm.rs:175`) and is `take()`n and restored around every sink callback (`inspect_hooks.rs:210-214`). A refresh inside a callback sees `None` and latches the bit on. With a stale bit, `ibex_slow_budget` can return 0 and `--(*budget_io)` wraps, so fuel, deadline and interrupt are ignored.
- **The predicate only matches benchmark-shaped bytecode.** `num_upvalues == 0` plus `GetGlobalById(self)` holds only for single-file non-module compiles. In any module graph, top-level functions are captured (`scope.rs:558`), so the self-call is an upvalue. `ibex-agent` also sets fuel, deadlines and interrupt handles, which turns the gate off.

**Fix:** land §2.4 (4-arg `Math`-capable `fast_leaf`) now. Defer §2.1–2.3: `m-fib36` has no Hermes number, and int32 recursion is `ibex-ts`'s tier. If kept, it needs all of:
- an abort sentinel that restores `budget`, `fuel_spent` and `fuel_slice_granted`, or an i32 entry limited to bodies where a dominating compare proves no overflow;
- a 0 grant treated as abort;
- the bit recomputed in `sync_state()`, with `profiler` made private;
- upvalue self-references accepted when they equal `fp->closure`.

## 2. Research §1, `0018.001`, `0018.003`: the two Hermes misses are misattributed

- **Both are interpreter misses too.** `bench/results-gate1-exact3.json` has the interpreter at 15.60 vs 8.80 ms (1.77×) on spring and 36.17 vs 22.60 ms (1.60×) on sumtree. The bar in `NOT-DOING.md` is "from AOT bytecode", which I read as covering `.ibc` in the interpreter; apart from RegExp, every RFC here changes only native AOT.
- **Spring's shared cost is not `loop_opt`.** `Math.exp/cos/sin` (builtin ids 99/100/102) are absent from `ibex_try_call_native_fast` in `dispatch_native.c`. Each iteration makes three `ibex_slow_call_native` round trips in both tiers. I did not profile this.
- **The sumtree loop is rejected as specified.** The bench compiles non-module, so `splitSum` is a `GetGlobalById` inside the loop and `Math` is a `GetGlobalById` inside the leaf. Neither is in §2.1's whitelist or in `is_fast_leaf_op` (`fast_leaf.rs:39-104`).

**Fix:**
- Make step 0 of `0018.003` adding exp/cos/sin to the shared C fast path. It needs no lockdown gate, helps both tiers, and AOT `emit_call` already routes through it. Re-measure before setting `0018.001`'s targets.
- Add interpreter acceptance rows for both workloads, or state that they are out of scope.
- Specify global hoisting: the preheader resolves an own-data slot on `global_obj`, and the loop has no `PutGlobalById` and no calls except pure leaves. In the leaf, any PIC miss bails.

## 3. `0018.003` §2.2: `SegmentPlan` breaks its own "no backtracking" rule

The flagship pattern `/^##\s+(.+)$/gm` has overlapping classes: `\s` and `.` both match spaces, and `\s` crosses newlines. A linear `SpacePlus` then `DotPlusToLineEnd` gives wrong answers on two inputs:
- `"##  \nfoo"` must match across the newline with `$1 = "foo"`.
- `"##   "` must match with `$1 = " "` after a one-character give-back.

**Fix:**
- Accept a run segment only when its class is disjoint from what follows.
- Handle `\s+` then `.+` with an explicit rule: the rightmost non-line-terminator whitespace in the run.
- Gate the module on a differential test against `exec_at_budgeted` for every accepted plan shape, in both encodings.
- Make `NegBytePlus.stop` a byte set, since `[^&\s]` is listed as covered.

## 4. `0018.001` §2.2: direct typed-pointer access is undefined behaviour

The AOT translation unit is compiled without `-fno-strict-aliasing` (`lib.rs:343-355`) and is documented as strict-aliasing-clean through `memcpy`. JS allows a `Float64Array` and an `Int32Array` over the same buffer, so two specialized loops in one function let Clang reorder across them. Host buffers resolved through the external pointer table also carry no alignment guarantee; the Rust side uses `read_unaligned`.

**Fix:** keep `memcpy` loads and stores, which Clang vectorizes the same way, or use `may_alias, aligned(1)` element typedefs. `restrict` on the byte pointers is still fine.

## 5. `0018.002` §2.1, last bullet: barrier elision keyed on the wrong branch

`pack_sv_noalloc` also succeeds for object, string, cell and bigint pointers (`dispatch_abi.h:545-548`). Eliding the barrier on its success branch leaves an unremembered old-to-young edge. The listed GC-stress test covers only the `BoxedDouble` case, so it would not catch this.

**Fix:** delete the bullet. `check_write_barrier` already costs one not-taken branch for immediates. The fused upfront-reserved init is sound as written.

## Verdicts

| RFC | Verdict | Note |
|---|---|---|
| `0018.000` | FIX | §2.4 is ready; defer or repair §2.1–2.3 |
| `0018.001` | FIX | Aliasing fix and global-callee hoisting; the mechanism is right |
| `0018.002` | FIX | One-line cut; the rest is ready |
| `0018.003` | FIX | Shared C fast path first; `SegmentPlan` disjointness and differential test |
| `0018.004` | READY | |

I am about 80% confident these can be fixed in the documents without another design round.
