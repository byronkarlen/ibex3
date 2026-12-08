# Panel Review (Pass 1): LLP 0018 & 0018.000–0018.004 — Fable

- **Documents:** `llp/0018-aot-compiler-techniques.research.md`, `llp/0018.000`–`0018.004` (Pass 1 Draft)
- **Reviewer:** Seat 2 (Weight 2) — Fable (`claude -p --model fable --effort xhigh ...`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

**Bottom line:** the program is aimed at the wrong gaps. Four of the five RFCs chase Bun/Node on workloads where ibex3 already beats Hermes by 3–5×, while the one place the Hermes bar is actually missed (Exact3 kernels) gets one RFC with an over-built mechanism. I'd do `0018.001` first with a simpler design, keep the RegExp work, shrink `.000` and `.002`, and cut `.004`.

Everything below is from reading the code and result files; I did not build or run anything, and I could not check the external prior-art claims (Bun `--aot`, `scriptc`, Perry).

## Fundamental issues

**1. The motivating table measures against JITs, not the binding bar.**
- **Issue:** `bench/results-m5ultra-pgo.json` has no Hermes arm, so LLP 0018 §1 never shows the bar from `rules/RULES.md`. The repo's Hermes-inclusive runs say:

| Workload | ibex3-aot | ibex3 | Hermes | AOT ÷ Hermes |
|---|---:|---:|---:|---:|
| `m-call0` (Zen 5) | 2.64 | 6.50 | 8.00 | 0.33 |
| `m-alloc-obj4` | 7.51 | 13.29 | 24.33 | 0.31 |
| `m-alloc-concat` | 9.91 | 17.68 | 30.00 | 0.33 |
| `j4-schema` | 2.07 | 3.55 | 9.33 | 0.22 |
| `j6-marked` | 1.30 | 1.02 | 1.33 | 0.98 |
| `exact3-sumtree` (gate1) | 31.06 | 36.17 | 22.60 | **1.37** |
| `exact3-spring` (gate1) | 17.74 | 15.60 | 8.80 | **2.02** |

- **Why fundamental:** `NOT-DOING.md` says everything not required by ≤ 1.0× Hermes does not exist, and moving work onto the doing-list needs a named unblock plus something taken off. §3 audits JIT, crates, checks and caps, but not this; its trade is a `llp/current` slot swap.
- **Instead:** restate every acceptance criterion against Hermes on the gate1 workloads. Either change the bar in `RULES.md` explicitly, or scope the program to the two real misses. Also explain why AOT is slower than the interpreter on `exact3-spring` and `j6-marked` before designing around them.

**2. `0018.000`: the call frame is load-bearing for more than fuel, and B1's gate has a hole.**
- **Issue:** `ibex_slow_budget` returns 0 for a deadline or a pause/abort interrupt before it looks at fuel (`crates/ibex-vm/src/slow.rs:65`, `interrupt.rs:174`). The RFC's own `ibex_aot_num_*` body returns `DISPATCH_BUDGET` from mid-recursion in that case, which cannot be resumed.
- **Why the gate can't fix it:** the deadline lives on the Rust `Vm` (`fuel.rs:47`), and neither `deadline_active` nor `has_deadline` exists in `VmState`. Interrupts are asynchronous, so no entry check excludes them.
- **Boxed `direct` entry:** GC finds roots through frames, and handler dispatch reloads from `fp->regs` (`emit.rs:302`). So the boxed entry is only sound for code that never reaches a slow path, which is today's `fast_leaf` contract. "`!may_gc` (or explicit-root safe)" hides that.
- **Reach:** agent sessions always run finite fuel (`ibex-agent/src/pool.rs:486`), so B1 switches the feature off there.
- **Instead:** keep only the numeric entry plus calls between pure leaves and self-recursion. Because those regions have no side effects, a zero grant can unwind to the framed caller and pause at the call instruction, which re-executes on resume. Drop the boxed ABI and the lattice fixpoint. Callee identity already exists upstream in `ibex-compile/src/facts.rs` (`callables`, `inline`, `returns`).

**3. `0018.001`: a LuaJIT-style optimizing IR in front of Clang is the wrong layer.**
- **Issue:** LuaJIT needs FOLD, CSE and peeling because it is the backend. ibex-aot hands C to Clang `-O3`, which already does SSA, GVN, LICM and vectorization, as §2.1 of the research itself argues.
- **Why fundamental:** three new modules and four passes duplicate the compiler downstream, on the RFC that matters most.
- **Instead:** do only what Clang cannot. That is multi-block loop region selection, forward per-PC register typing (verifier-style, no PHIs or dominators), preheader guards with loop versioning for kind and index range, and the bailout map. Emit typed C locals and let Clang do the rest.
- **Check first:** `analyze_typed_numeric_loop` rejects any op outside its list (`loop_opt.rs:495`), and the saxpy loop is `i < x.length`. The 90 ms is probably "pattern not matched", not "matched but slow"; confirm with `--emit-c` before attributing it to missing narrowing.
- **Narrowing:** keep integers only where proven by construction (a counter bounded by an int32 limit, bitwise results), not speculative narrowing with overflow bailouts.

**4. `0018.002`: the headline wins are misattributed, and SINK cannot fire on the cited workloads.**
- **Barrier:** `check_write_barrier` already exits on its first branch for a nursery container (`dispatch_abi.h:624`). Eliding it saves about three instructions, not 1.5×.
- **`m-alloc-obj4`:** it has one `PutOwnBySlot` per iteration; the other three fields come from the template.
- **SINK:** every cited object escapes. `last = o` stores it, the `j4-schema` results are returned through an indirect call, and `j5-gen` yields them. Rematerialising at every throw and pause exit is the same machinery as B2.
- **GC hazard as written:** `fresh_nursery` is a static fact, but the allocation's fast and slow arms merge (`emit.rs:559`). If the slow arm can return an old-generation object, the elided barrier loses a remembered-set entry.
- **Instead:** fuse allocation and initialisation into the fast arm, as `fast_leaf.rs:486` already does. Keep fused concat and the dead `(a+b).length` peephole. Cut SINK and §2.5.

**5. `0018.003`: the locked-prototype shortcut is unsound as stated, and the hook mask is unmotivated.**
- **Shortcut:** prototype-hit cache entries are recorded at any chain depth, keyed on receiver shape (`object.rs:736`). `proto_epoch` is the only guard on intermediate prototypes. With `instance → mutable user prototype → frozen Object.prototype`, adding a shadowing method leaves a stale hit that calls the wrong function.
- **Instead:** restrict it to receivers whose whole chain is frozen (primitive strings, default-prototype typed arrays), or drop it. The check is one predictable compare, and hoisting it is loop work.
- **Hook mask:** `Shape` is a Rust-side table (`shape.rs:92`), not readable from AOT C. Prototypes are stored per object, and the hooks live on prototypes, so "a single test" does not hold. No workload or acceptance criterion cites it. Cut.

## Sub-RFC verdicts

| RFC | Verdict | Priority | Confidence |
|---|---|---:|---:|
| `0018.001` | REVISE: keep the goal, change the mechanism; absorb `.000` §2.4 and Math inlining | 1 | 80% |
| `0018.003` | REVISE: keep C1 RegExp only; Math moves to `.001`; cut hook mask and PIC shortcut | 2 | 85% |
| `0018.002` | REVISE: fresh-init fusion and fused concat only | 3 | 80% |
| `0018.000` | REVISE: pure numeric recursion and leaf calls only | 4 | 75% |
| `0018.004` | CUT as an RFC | — | 75% |

- **`0018.004`:** 1.7 s is far inside the 15 s budget. The selective path already runs two to three full Clang compiles (`select.rs:876`, `:928`, then `lib.rs:458`); reusing the measured object is the simpler fix.
- **Cache assumption:** the emitted C embeds module-global ids, so I expect one edit to renumber other partitions and miss the cache; I did not confirm the pool ordering.
- **What survives:** the `bun-aot` relabel is a plain commit. A per-loop blocker reason belongs in `.001`.
- **Process:** five RFCs with one implementer and one date is not "about to build"; write each as it is picked up.
- **§5.1 question:** with the simpler `.001` there is no SSA module for `.002` to share.

## Forks

- **Fork A:** no `0018.005`; keep ibex-aot `.ibc`-driven and let ibex-ts own the typed tier (85%). TypeScript annotations are unsound, so each hint needs the same guard ibex-aot already emits. If hints are wanted later, carry the frontend's existing `Facts`.
- **Fork B:** B1, corrected as in issue 2 (75%). The unlimited-fuel gate is right for determinism, but it must add the unwind-and-re-execute path for deadline and interrupt. Not B2 (90%).
- **Fork C:** C1 only (85%). It extends the existing `RegExpFastEntry` path (`regexp.rs:382`) and helps both tiers. Do the single-pass streaming replace first; the three named matcher shapes are fitted to the five `j6-marked` patterns and should become one literal-prefix plus negated-class scanner.
- **Fork D:** cut SINK (80%). Identity-tag tracking would be benchmark-fitting (95% against).
