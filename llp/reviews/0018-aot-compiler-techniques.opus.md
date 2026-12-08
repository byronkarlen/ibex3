# Panel Review (Pass 1): LLP 0018 & 0018.000–0018.004 — Opus

- **Documents:** `llp/0018-aot-compiler-techniques.research.md`, `llp/0018.000`–`0018.004` (Pass 1 Draft)
- **Reviewer:** Seat 4 (Weight 4) — Opus (`claude -p --model opus --effort xhigh ...`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

I found five fundamental issues. Two are soundness bugs as the RFCs are written, two RFCs are built on a wrong root-cause diagnosis, and the program as a whole is aimed at the wrong target. I only read files; nothing was built or run.

## Fundamental issues (most serious first)

### 1. Fork B's zero-frame calls: B1's gate doesn't stop pauses, and the boxed direct ABI has no fallback path (`0018.000`)
- **Pauses still happen with unlimited fuel and no deadline.** `ibex_slow_budget` (`slow.rs:82`) can return 0 because of `InterruptHandle::Pause`. `interrupt.rs:183-191` describes that as "preserving the live JS call stack" so the host can resume. A zero-frame `ibex_aot_num_*` recursion would return `DISPATCH_BUDGET` with no frames to resume from. The profiler hook in the same function also reads frames.
- **The deadline flag doesn't exist in C.** The deadline lives only in Rust (`self.deadline`). `VmState` has no deadline field, and its only spare slot, `pad2`, is the one 0018.003 also claims.
- **The cited precedent doesn't transfer.** The guard at `dispatch_native.c:882` protects a bounded leaf loop (input ≤ 4096 bytes), not unbounded recursion.
- **B1 makes behaviour depend on fuel mode.** The zero-frame path checks only `IBEX_AOT_MAX_DEPTH`. The frame path also checks `frames_end` and `reg_stack_end` (`emit.rs:1060`). So the same program could throw `RangeError` under `--fuel` and succeed without it.
- **The boxed `ibex_aot_direct_*` entry has nowhere to go when a guard fails mid-recursion** (a PIC miss, a getter, a type change). It has no frame to fall back to, and "`!may_gc`" excludes almost every function that touches objects.
- **Hoisted callee checks (§2.4) can go stale.** If a hoisted fast-leaf call fails and runs a real call, the GC may move the closure, so the hoisted offset is wrong.

**Instead:** keep only the numeric ABI, scoped to call-graph cycles (SCCs) whose parameters are guarded as numbers at entry. Write frames lazily: on the cold path, when `DISPATCH_BUDGET` or a throw unwinds, each level writes the same `CallFrame` it would have written eagerly (`emit.rs:1068-1088`) at a depth-computed address. Check depth against the same limits as the frame path. Drop the boxed direct ABI. Treat hoisted callee facts as valid only while every fast-leaf call in the loop succeeds; any fallback exits to generic code.

### 2. 0018.001 diagnoses the main target wrongly, and its SSA IR duplicates Clang
- **The real cause of the k-saxpy gap.** It runs 90 ms because the kernel is written `for (i = 0; i < x.length; i++)` (`ibx-bench.mjs:233`). `TypedNumericLoop` rejects any `GetLength` in the loop body (`loop_opt.rs:495`, `_ => return None`), so the loop runs fully generic. Keeping every variable as `double` is a secondary factor.
- **The IR rebuilds what Clang already does.** LuaJIT needs FOLD/CSE/LOOP because nothing optimizes after it; ibex-aot has Clang `-O3` behind it. What Clang can't work out is (a) that NaN-boxed loop-carried values stay numbers or int32, and (b) that loads through `cage` don't alias other stores. Those are dataflow facts plus hoisted locals.
- **The hard part is underspecified.** Once you peel, run LICM or CSE, a precise bailout to `L_pc_{pc}` needs a full map from bytecode registers to values at every guard (LuaJIT snapshots). The RFC covers this in one line.
- **Several cited targets contradict its own rule.** `m-alloc-*` and `m-call*` contain safepoints, which the RFC's "zero safepoints in the loop" invariant forbids.

**Instead:** first generalize the existing matcher: treat `.length` as loop-invariant, narrow induction variables to int32, and specialize the array element kind once before the loop. Measure. Then add a type/range dataflow over the existing bytecode control-flow graph that emits versioned multi-block loops with an explicit bailout-state map, and leave CSE, LICM and vectorization to Clang.

### 3. SINK has no real targets, and the barrier elision is unsound as written (`0018.002`)
**SINK:** every allocation the RFC cites escapes.
- `m-alloc-*` assigns `last = o` (`workloads.mjs:282-284`); these benchmarks were written to defeat sinking.
- `j4-schema` returns `{ ok, value }` through a dynamic call and passes `path + "." + k` as an argument (`:107`, `:129`).
- `j5-gen` yields its object across the generator boundary (`:174`).
- Without interprocedural inlining, the only hit left is `(a + b).length`.

**Barrier elision:** "fresh ⇒ in the nursery" is false.
- Allocations larger than `nursery_size / 4` go straight to old gen (`gc.rs:612-619`). That covers `NewArray(n)` with a dynamic `n`, large literal tables (likely in data modules), and array backing stores, which are separate cells.
- The gain is near zero anyway: for a container already in the nursery, the barrier's first test is one subtract and compare (`dispatch_abi.h:626`).

**Instead:** cut SINK. Keep fused concatenation, fresh-template `PutOwnBySlot` initialization, and own-slot forwarding. Limit barrier elision to small templates whose size is known at compile time, and to stores of small integers or immediate values.

### 4. 0018.003 misdiagnoses `j6-marked`, and two of its mechanisms don't hold
- **Check the build before redesigning RegExp.** AOT is slower than the interpreter on both runtime-bound workloads (Zen 5: j6 1.30 vs 1.02 ms, j3 1.37 vs 1.25 ms). `bench/run.mjs:61` links `target/release/libibex_aot_rt.a` by default, while the interpreter is the PGO build. If no PGO runtime was passed in, that explains the gap, not "call/icache overhead". Rule this out first.
- **Runtime compilation conflicts with RULES.** RegExp literals already compile at runtime (`regexp.rs:463`), and RULES says nothing should be compiled at runtime that could be built ahead of time. C1 adds more runtime compilation.
- **A fast-matcher table already exists.** `regexp_fast` / `build_regexp_fast_entry` (`regexp.rs:383`) is a fast-matcher table that a new `FastMatcher` would duplicate.
- **The locked-prototype PIC shortcut is unsound for longer chains.** Under lockdown, a frozen holder doesn't make the lookup stable if a mutable user prototype sits between the receiver and the holder. It also doesn't help `m-call-method`, whose method lives on a user class prototype.
- **`hook_mask` is not readable from C.** `Shape` is a Rust-side table (`shape.rs:92`); C only sees `shape_id`. Own-key masks also don't answer prototype-chain questions: `toString` and `valueOf` are always on `Object.prototype`.

### 5. The program is aimed at Bun/Node JIT microbenchmarks, not the binding bar
- **The Hermes bar is already met.** NOT-DOING's bar is ≤ 1.0× Hermes. The interpreter already beats Hermes on every row of `results-7engine-zen5-pgo.json` (for example j4-schema 3.55 vs 9.33 ms, m-call0 6.5 vs 8 ms).
- **Several proposals add code size.** Dual entry points, loop versions, kind-specialized copies and inline concat paths all grow `__TEXT`, which is the LLP 0005.006 budget that matters on mobile.
- **0018.004's partitioning solves an unmeasured problem.** The 15 s rule governs the repo's own edit loop, not users' AOT builds, and 1.7 s fits the 30 s test budget. The 312 ms floor on tiny modules is most likely driver, header and static-link overhead, which partitioning doesn't touch. Splitting into partitions also undercuts the same-file inlining 0018.000 relies on.

**Instead:** set acceptance criteria on real Exact3 workloads plus a `__TEXT` budget, and have each RFC state what it unblocks.

## Verdicts

**Implementation order:** 0018.004 (explain + bench hygiene only) → 0018.001 step 1 → 0018.000 (numeric ABI) → 0018.003 (Math inlining, then RegExp after profiling) → 0018.002 (the kept small optimizations) → partitions, only if measured.

| RFC | Verdict | Confidence | Scope |
|---|---|---|---|
| 0018.000 | REVISE | 75% | Keep the numeric ABI for SCCs with lazy frames. Cut the boxed direct ABI and the general multi-part type analysis: the runtime entry guard makes the static proof that the global is never rewritten unnecessary. Move §2.4's hoisting into 0018.001. |
| 0018.001 | REVISE | 80% | Extend the matcher in steps, then add dataflow plus versioned loop emission. No custom SSA/FOLD/CSE layer. It shares nothing with 0018.002. |
| 0018.002 | REVISE (shrink heavily; could fold into 0018.001 or the LLP 0008 work) | 80% | Cut SINK and the nursery-watermark reset. Restrict barrier elision as in issue 3. |
| 0018.003 | REVISE and split | 75% | Keep lockdown `Math.*` inlining. Allow the PIC shortcut only when a "whole chain frozen" bit is recorded when the cache entry is filled. Move RegExp to its own RFC after profiling. Cut `hook_mask` until a profile shows a need for it. |
| 0018.004 | REVISE | 80% | Keep `--aot-explain`, small and early, so it can show why each later optimization did or didn't fire. Make the bench fixes as a plain edit: link the PGO runtime library and fix the `bun-aot` label. Cut partitions and the `.o` cache until a compile-versus-link breakdown justifies them. Note the real `bun --aot` mode can't be confirmed from the repo, so the new arm needs a pinned Bun version that actually has it. |

**Fork A — don't add `0018.005` (85%).** Keep ibex-aot driven by `.ibc` and let ibex-ts own the typed tier. TypeScript's structural types don't give object layouts, and checked casts add the same entry guards that speculation already provides. It would also duplicate ibex-ts, which runs at 0.91× rustc. The better bridge is calling ibex-ts kernels from untyped JS.

**Fork B — neither as written (70%).** Use B2, implemented as the lazy per-level frame write on unwind described in issue 1, for the numeric ABI only. That is simpler than it sounds, keeps Pause and fuel behaviour identical, and needs no gate. If forced to pick between the two literal options, B2 over B1.

**Fork C — C1's placement, but compiled at build time (75%).** Keep the matchers in `ibex-vm` so both tiers benefit, and extend the existing `regexp_fast` table rather than adding a parallel one. Do the pattern classification and compilation in `ibex-compile` and store it in `.ibc`. Prefer general techniques over the RFC's hand-picked pattern shapes, which fit the benchmark: memchr-style scanning for a literal prefix, and no-backtrack matching when a negated class can't consume the delimiter that follows (`[^*]+\*`). Fuel should be charged per input position so it doesn't depend on SIMD width. Cut C2.

**Fork D — cut SINK (85%); never add identity-tag tracking (95%).** Tracking identity tags would mean special-casing exactly what those benchmarks were written to block.
