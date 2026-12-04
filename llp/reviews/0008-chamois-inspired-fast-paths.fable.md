# Panel Review: LLP 0008 — Seat: Fable (xhigh)

**Date:** 2026-12-04
**Command:** `claude -p --model claude-fable-5-2 --effort xhigh`

# LLP 0008 review

Three fundamental concerns, all in Parts 2 and 3; Part 1 is sound. I read source only: no builds, benchmarks or disassembly, so claims about what Clang emits are from reading the emitters.

## Fundamental issues

### 1. Part 2's diagnosis does not match the code
- **`j1` is already call-free and global-free.** The live gate test at `crates/ibex-compile/src/optimization_tests.rs:78-98` asserts zero calls in `benchMain` and zero `GetGlobalById`/`GetLength` in the inner loop. `ibex-compile` already inlines `dot` and hoists `ITEMS` and its length, so Option 2B as specified would change nothing on `j1`.
- **"External calls force reloads" is not the mechanism.** `cage` and `ics` are already cached locals, re-read only after slow calls (`crates/ibex-aot/src/emit.rs:96-100`, `220-223`). `nursery_ptr`/`nursery_end` are read through `vm->`, and heap stores via `uint8_t*`/`memcpy` may alias `*vm` with no `restrict` anywhere. Removing calls from the loop will not stop those reloads.
- **The size of the gap does not fit either.** A reload chain costs roughly 1 ns per iteration; the `m-alloc-obj4` gap is about 8 ns.
- **A likelier cost is in the allocation itself.** AOT `NewObjectWithBuffer` copies slots with a runtime-length `memcpy` (`emit.rs:587`, `fast_leaf.rs:472`), probably a libc call per object. The interpreter helper special-cases this (`dispatch_abi.h:789-800`).
- **`j7` is admittedly undiagnosed** in the RFC itself.

**Instead:** dump the emitted C and disassembly for the three loops first. Then add `nursery_ptr`/`nursery_end` to the existing cached-local set, synced at the `spill`/`check_slow` choke point, and emit constant-size template init. That is small and helps all allocating AOT code, not only innermost loops of 48 instructions or fewer.

### 2. Option 2A's bailout model is unsound for the loops it targets
- **Its op list excludes its own headline benchmarks.** Every `m-alloc-*` body does `last = o`. Top-level `let` appears to lower to a global property, so that is a `PutGlobalById` into an old-gen cell with a write barrier. I inferred this from `lower.rs:568` and the `j1` test rather than dumping bytecode. `last` is also read in the loop, so it cannot be hoisted to the preheader.
- **Restart-the-iteration breaks once any such store is admitted.** An allocation that matters must escape the iteration. After a bailout, the global points into rolled-back nursery memory while the general path runs GC, and re-execution reads the aborted iteration's state.
- **The listed gates cannot catch this.** Every inline allocation path is guarded by `!vm->gc_stress`, so `IBEX_GC_STRESS=1` never executes the fast loop.

**Instead:** if loop versioning is ever built, use resume-at-pc side exits with no snapshot and no rollback, keeping `FL_BAIL` as the only rollback. Add a forced-bailout differential mode against the interpreter.

### 3. The RFC serves a bar the rules do not name
- **ibex3 already beats Hermes on every targeted workload.** The committed results show roughly 1.5× to 80× (`bench/results-8engine-aot-450a.json`, `bench/results-android-pixel5.json`). For example, `j3` is 4.8 ms against 9.3 ms, and `m-alloc-obj4` AOT is 25.7 ms against 59.7–85.7 ms.
- **The binding bar is ≤ 1.0× Hermes** per `rules/RULES.md`, and `rules/NOT-DOING.md` says everything not required by that does not exist. Chamois parity is substituted without saying so.
- **The one app-shaped workload is tied.** `j4-schema` shows no gap, and LLP 0007 routes large payloads away from `JSON.parse` entirely.

**Instead:** if the intent is to tighten the bar, say so in `RULES.md` with a reason, and gate Part 2 on an app-shaped workload rather than `m-alloc-*`.

## Panel questions

1. **Part 1: Option 1A, 92%.**
   - No load-bearing reason Rust cannot close the gap: the hot paths are already raw-pointer `unsafe` through the same LLVM, and the diagnosis checks out in source (`crates/ibex-vm/src/json.rs:1189`, `446/456`, `376-392`).
   - I put about 60% on reaching ≤ 1.3 ms.
   - Make key prediction per-parse by extending the existing `trans_cache`, not a 1,024-entry `Vm` table with GC/shape invalidation; `j3` cannot tell the two apart.

2. **Part 2: neither as written; of the two, 2B's scope (no `AllocLoopOpt`), 85%.**
   - 2B's stated mechanism is a no-op for `j1`, so replace it with the emitter fixes in issue 1.
   - Yes, there are hidden traps: those in issue 2, plus hoisted pointers that must be re-derived after any bailout because major GC compacts (`crates/ibex-heap/src/gc.rs:785`).

3. **Part 3: Option 3A, 90%.**
   - 3B does not literally violate `NOT-DOING.md`, which covers Contract rows, but it cuts against LLP 0007 §3.4 and has no ibex3 measurement behind it.
   - It is more than one PIC kind: `Pic4` has no accessor kind today, and I found no `HostObject`/`NativeObj` in `crates/ibex-heap/src/cell.rs`.
   - It is a footgun: a no-allocation getter can only return scalars, which excludes the RFC's own `URL.href` example.

4. **Sequencing, 80%.**
   - Part 1 first, staged: clone fix and persistent stringify cache, measure, then the rest.
   - Then profile the AOT loops and land the emitter fixes.
   - 2A and Part 3: not now.
   - Only Part 1 plausibly moves real app workloads.
