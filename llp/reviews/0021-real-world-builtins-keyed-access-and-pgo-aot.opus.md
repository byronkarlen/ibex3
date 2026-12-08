# LLP 0021 Blind Review — Opus (Seat 4, weight 4)

- **Date:** 2026-12-06
- **Command:** `claude -p --model opus --effort xhigh`
- **Reviewed:** `llp/0021-real-world-builtins-keyed-access-and-pgo-aot.research.md` + `llp/0021.000`–`0021.003`

I found five fundamental issues. The two most serious break hard invariants: deterministic fuel (#1) and spec soundness under `--no-lockdown` (#2). The headline AOT RFC (0021.003) mostly targets the wrong cause (#3, #4). Several other sub-designs rest on premises that the code contradicts (#5). Everything below was checked directly against the current working tree; no fuel or parity tests were run.

## 1. The proposed C RegExp fuel charge makes fuel totals depend on slice size (0021.001 §2.4)

**Issue.** The C path would charge `1 + (slen >> 6)` and run only `if budget > cost`. Rust charges a different amount: the matcher's own `steps_used`.
- Rust charges through `charge_runtime_fuel` (`regexp_js.rs:599-627`, `regexp_js.rs:183-216`).
- Its per-pattern formulas look like `((len - pos) >> 3).max(1)` (`regexp_fast.rs:472-548`).
- Which path runs would depend on how much of the slice is left. Under `--step-fuel 1` the budget is never greater than the cost, so it is always Rust. On large or unlimited slices it is mostly C (`slow.rs:85-93`).

**Why it's fundamental.** The same program would spend different total fuel, and pause at different points, under `--step-fuel 1`, `--fuel N`, and unlimited runs. It would also shift whenever a slice boundary lands near a RegExp call. That breaks deterministic resumable fuel.

There is a related existing gap: today's C path (`dispatch_native.c:911-972`) charges nothing, while Rust adds `steps_used` to `fuel_spent` even with unlimited fuel (`fuel.rs:167-169`).

**Instead.**
- Port the Rust per-kind step formula to C exactly.
- Take the C path only when `exact_units < fuel_budget_left`; otherwise defer to Rust, which charges the same amount.
- Before lifting the `UINT64_MAX` gate, require a test showing identical `fuel_spent` across `--step-fuel 1`, `--fuel N`, and unlimited.

## 2. The new symbol `sym_val_put` cache would skip the prototype-epoch bump the RFC relies on (0021.000 §2.1)

**Issue.** The only thing that bumps `proto_epoch` on an in-place symbol-keyed write to a prototype is the Rust slow path (`object.rs:913-919`). The RFC cites this as its soundness argument. But a C put cache that records prototype shapes would skip that bump on every later hit.

**Why it's fundamental.** Consider patch → restore → patch of `Array.prototype[Symbol.iterator]` under `--no-lockdown`:
- After the restore, `refresh_array_proto_clean_epoch` succeeds and caches the epoch. Note it doesn't check `Symbol.iterator` identity today (`ic_cache.rs:270-304`).
- The second patch goes through the C cache with no bump.
- The proposed four-instruction fast path then returns the stale `%Array.prototype.values%`.

The existing `by_val_put` recorder avoids this only because it records when `proto_epoch == epoch_before` (`slow.rs:776-784`). The RFC never states that rule.

The same leak already exists for `"next"`: `ibex_slow_put_by_id` installs the site PIC and the `mega_put` entry even when the write bumped the epoch (`slow.rs:622-628`). No C code checks the prototype flag.

**Instead.**
- Make it a global rule: no put-cache entry, anywhere, for prototype shapes (`SHAPE_FLAG_IS_PROTO`). Enforce it once, in Rust, at record time.
- Do the `Symbol.iterator` identity check as a live slot read, like `is_promise_ctor_clean` (`ic_cache.rs:375-388`), not as an epoch-cached flag.

## 3. The PGO-AOT regression is pinned on a cheap Rust shim; the bigger cost is AOT code losing C fast paths the interpreter has (0021.003 §2.1/§2.2)

**Issue.** The Rust part of `ibex_aot_dispatch_interpreted` is small:
- one store, a bounds check plus a bool load in `ensure_verified` (`modules_rt.rs:435-436`), and setting `vm_ptr` (`aux_budget.rs:184-186`).
- The proposed C seam still pays the nested `ibex_dispatch_enter` start-up (`dispatch.c:488-510`), the return when `fp == entry_fp` (`dispatch_call.inc.c:13,32`), and the AOT spill/reload around each call (`emit.rs:1337,1367`).
- No counter in the tree measures crossings, so "95%+ of calls" was never measured.

A larger gap, which I confirmed:
- AOT call sites pass native callees straight to `ibex_try_call_native_fast` (`emit_ic.rs:354-358`, `emit.rs:1376-1384`). That function has no case for `Function.prototype.call`/`apply` (bid 131/132).
- The interpreter handles those in C by pushing a frame (`ibex_try_fn_call_fast`, `dispatch.c:267-356`, called at `:581-596`).
- So every `.call`/`.apply` from AOT code goes through Rust `ibex_slow_call_native` (`slow.rs:1095`) and a nested `call_value`. React and Prettier both use `.call`/`.apply` heavily.

Also, compact ICs are forced for every loop-free function once a module has more than 32 functions, and for any function with more than 24 labels (`emit.rs:295-298`). So widening `is_full_tier` to 32 labels (§2.2) won't produce inline ICs for those functions.

**Instead.**
- First, instrument: count AOT→interpreter and interpreter→AOT crossings. Diff `slow_call_cnt`, `top_native_calls`, and `slow_get` between interpreter and AOT runs of the same app. Any counter that rises under AOT is a parity gap.
- Close the gaps. `_compact_call` already pushes frames, so giving AOT the `.call`/`.apply` path is small.
- Treat `compact_ics`, not `is_full_tier`, as the setting that controls inline ICs.

## 4. PGO selection throws away the call-graph data it already has (0021.003 §2.3, Q3)

**Issue.** `parse_folded_profile` keeps only the innermost frame of each stack (`select.rs:374-378`). The knapsack then ranks functions independently (`select.rs:1069-1091`). The proposed fixed 0.5× discount for "call-heavy non-loop" functions is a static guess at data the profile already holds.

**Why it's fundamental.** Crossing cost is a property of caller/callee edges, not of single functions. Ranking per function will keep picking hot callers whose callees stay interpreted.

**Instead.**
- Build an edge-weighted call graph from adjacent frames in the `.folded` stacks.
- Score candidate sets as fuel covered minus the weight of selected↔unselected edges, so a hot function pulls in its hot callees (`toBBox`/`intersects`/`_link`).
- Ideally add per-edge call counts to `--fuel-profile`, since fuel weights only approximate call frequency.

**Is this the right target?** The binding bar is ≤1.0× Hermes, covering boot and execution (`RULES.md` time-budget table, `NOT-DOING.md`). 0021 only compares against Node. `bench/run.mjs` has a Hermes baseline; `real-apps.mjs` does not. Measure that before spending 128 KiB of `.text` per app.

## 5. Several sub-designs fix things the code shows aren't the cause

- **`a?.length` (0021.000 §1.4/§2.4).** Optional chaining already emits `GetLength` (`ts.rs:650` → `lower.rs:520-523`). The slow `GetById(".length")` reads come from `get_key(Key::Id)` callers that bypass `get_id`:
  - compound assignment and update (`lower.rs:895`)
  - destructuring (`pattern.rs:266,699`)
  - resumable (async/generator) code (`resumable.rs:839`)

  The simpler fix is a compiler change: route the `length` atom to `GetLength` inside `get_key`. That avoids adding `PIC_ARRAY_LEN`/`PIC_STRING_LEN` to both the interpreter and AOT.
- **`CallSuper` (0021.002 §2.3).** Builtin 412 allocates no `Vec`; it slices `&args[2..]` (`modules_rt.rs:887-891`). The cost is the nested `construct_closure` re-entry (`modules_rt.rs:855`), so a stack buffer saves nothing.
- **`Function.prototype.call` (0021.001 §2.3).** The proposed interpreter C path already exists (`dispatch.c:267-356`). The 5.7k remaining misses are that function's bail-outs: cross-module closures (`:324`), class constructors (`:328`), and native targets it doesn't handle (`:350-353`). Find out which one dominates, and fix AOT as in #3.

## Answers to the §3 questions

**0021.000**
- **Q1 (sharing one table, bit 31 for integer keys):** Sound, because `MAX_SMALL_ID` is 2^28−1 (`ibex-value/src/lib.rs:346`). Separate tables are still cleaner, since sharing halves capacity for both.
- **Q2 (`dict_epoch`):**
  - Dictionary shapes are always fresh and never shared (`shape.rs:753-771`).
  - Adds mutate in place without moving slots (`object.rs:411-419`).
  - Deletes always create a new dictionary shape ID (`object.rs:1288-1307`).
  - Only attribute changes (`shape.rs:673-682`) and freeze/seal (`shape.rs:591-602`) mutate in place, and those must bump `dict_epoch`.
  - Cache only found properties for dictionaries, never `PIC_ABSENT`.
- **Q3 (`PIC_FN_NAME`):** `delete fn.name` only sets `FLAG_FN_NAME_DELETED` in the cell header (`descriptor.rs:1153-1163`), so checking `props == null` alone is unsound. Also check that flag, bail on cross-module closures, and bounds-check `fn_id`/`name_str` as `T1b` requires.

**0021.001**
- **Q1 (clear-on-GC vs rooting for `ShapeKeysCache`):** Neither. Store atom IDs, which are plain integers. The atom string cells already live in a GC-updated root table (`object_fast.rs:220-237`). Expose a pointer and length to C, kept in sync the way the EPT is (`aux_budget.rs:149-163`), and the GC question goes away.
- **Q2 (bump `proto_epoch` on `constructor`/species writes):** Epoch bumps are only reliable once the no-prototype-put-cache rule from #2 is enforced. Until then, keep the live two-load check (`ic_cache.rs:393-430`).
- **Q3 (does the RegExp charge match):** No; see #1.

**0021.002**
- **Q1 (write barrier granularity):** It is per container (`gc.rs:361-384`). But `write_barrier_sv` only records the container when the stored value is a nursery pointer (`gc.rs:343-351`), so a bulk copy must call `remember_container` directly.
- **Q2 (callbacks mutating the array):** The `fast_array_map` pattern holds. Gate on `builtin_is_fast_array` (`iter_ops.rs:1191`), and match the generic path's `charge_loop_fuel` order exactly, including on holes. Note that today's spread fast path charges no per-element fuel (`iter_ops.rs:1193-1201`), so adding `1 + len/64` changes existing fuel totals.
- **Q3 (`CallSuper` in C):** Drop it from this wave.

**0021.003**
- **Q1 (what the C seam bypasses):** Nothing essential. Deadline, profiler, and interrupt checks live in `ibex_slow_budget` (`slow.rs:65-95`), which the nested dispatch still calls, and `nested_rust_depth` isn't involved. Restore `entry_fp` unconditionally, as `aot_rt.rs:413` does today.
- **Q2 (frame-backed memory loads as the bottleneck):** Unlikely. The compact helper runs the same PIC probe as full tier (`emit_ic.rs:152-197` vs `580-598`); see #3 for the real gaps.
- **Q3 (bonus for hot callees):** Yes, but derived from profile edges; see #4.
