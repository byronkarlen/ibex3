# Panel Review (Pass 1): LLP 0018 & 0018.000–0018.004 — Astra

- **Documents:** `llp/0018-aot-compiler-techniques.research.md`, `llp/0018.000`–`0018.004` (Pass 1 Draft)
- **Reviewer:** Seat 3 (Weight 3) — Astra (`codex exec -s read-only -m gpt-6-astra -c model_reasoning_effort=max`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

Keep the overall direction, but revise `0018.000`, `0018.002`, and `0018.003`. I found four fundamental issues, most serious first.

1. **`0018.000`: zero-frame recursion is neither guaranteed unpausable nor GC-free.**

   B1’s unlimited-fuel/no-deadline guard does not exclude cross-thread interruption. [`ibex_slow_budget`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/slow.rs:65) polls interrupts **before** its unlimited-fuel branch; [`Pause`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/interrupt.rs:183) requires resumable frames. Returning `DISPATCH_BUDGET` would discard the recursive C continuation.

   Separately, the proposed depth check calls [`ibex_slow_stack_overflow`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/aot_rt.rs:315), which allocates a `RangeError`. That contradicts the promise that the caller need not spill: even a numeric callee can trigger collection while its caller holds live heap references only in C locals.

   **Instead:** start with direct-symbol calls using the existing `CallFrame` ABI, plus fast-leaf guard hoisting. Any zero-frame extension needs a stronger eligibility gate excluding attached interrupt handles and an explicitly rooted exception path. B2 is unnecessary complexity at this stage.

2. **`0018.003`: lockdown is not a substitute for prototype-cache validity.**

   The proposed epoch omission overlooks that `proto_epoch` also protects against **GC relocation**. [`Vm::alloc_gc`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/vm.rs:857) explicitly bumps it because prototype-holder pointers moved; [`PIC_PROTO_INLINE`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch_abi.h:914) then dereferences the cached holder offset. Frozen holders still move.

   The semantic proof is also incomplete: a frozen holder can sit behind mutable intermediate prototypes. Likewise, an own-property `Shape::hook_mask` cannot prove inherited `then`/`toJSON` absence. `Object.create({ then: f })` remains a thenable under lockdown. Freezing also preserves any hooks installed during the supported shim window.

   **Instead:** retain epoch validation for generic PICs. Specialize only verified builtin identities and complete, validated prototype paths; hoist checks within regions that cannot invalidate them. Use rooted intrinsic references across GC. The existing [`JSON.stringify` prototype checks](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/json_stringify.rs:551) provide a narrower starting point.

3. **`0018.002`: general `SINK` requires additional GC-visible state, and its cited workload coverage does not justify that machinery yet.**

   [Cold rematerialization before spilling](/Users/ccheever/projects/ibex3/llp/0018.002-aot-alloc-barrier-elision-sinking-and-concat.rfc.md:64) can itself collect. References retained only in scalarized fields must survive both ordinary safepoints and rematerialization allocations. Current [`spill`/dead-slot clearing](/Users/ccheever/projects/ibex3/crates/ibex-aot/src/emit.rs:68) operates on bytecode-register liveness; it has no representation of these additional roots. Unobserved identity alone does not establish GC safety.

   Moreover, `j4-schema`’s result objects [return across calls](/Users/ccheever/projects/ibex3/bench/workloads.mjs:104), and `j5-gen`’s objects [cross yield/return boundaries](/Users/ccheever/projects/ibex3/bench/workloads.mjs:169). They fail the proposed non-escape definition. The allocation microbenchmarks explicitly observe identity and store the allocation into `last`.

   **Instead:** ship fresh-allocation barrier elision, forwarding, concat fusion, and dead-concat-length elimination independently. Defer general `SINK` until a measured eligible workload warrants virtual-object liveness and rooted rematerialization. Do not make those simpler wins depend on the SSA project.

4. **`0018.003`: Latin-1-only matchers miss the benchmark used to justify them.**

   [`j6-marked`](/Users/ccheever/projects/ibex3/bench/workloads.mjs:200) includes an em dash in every heading, making the joined input UTF-16. The existing [`replace` path](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/regexp_js.rs:985) preserves that representation through subsequent replacements. Thus the proposed Latin-1 scanners would miss the central workload.

   The baseline diagnosis also overstates per-character opcode dispatch: [`regexp_exec.rs`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/regexp_exec.rs:1) already has prefix prefilters, bulk class/dot scans, and zero-backtrack opcodes.

   **Instead:** extend the existing matcher with streaming capture consumption and targeted scanners for **both** encodings. Measure those changes before introducing another matcher IR or claiming the proposed speedup.

My implementation priorities are:

| Priority | RFC | Verdict | Confidence | Direction |
|---:|---|---|---:|---|
| 1 | `0018.000` | **REVISE** | 97% | Summaries and guarded direct calls; preserve existing frame semantics initially. |
| 2 | `0018.001` | **KEEP** | 89% | No fundamental architectural concern. Start with loops containing no calls or allocations. |
| 3 | `0018.002` | **REVISE** | 95% | Keep the local allocation/concat wins; defer general `SINK`. |
| 4 | `0018.003` | **REVISE** | 98% | Correct the lockdown proofs and target the actual RegExp representation. |
| 5 | `0018.004` | **KEEP** | 86% | No fundamental concern. Ship diagnostics/benchmark hygiene early; prioritize partitions using measured bundle build times. |

The forks:

- **A — Keep `ibex-aot` `.ibc`-driven; let `ibex-ts` own the typed tier. 95%.** No sixth RFC now. Checked casts introduce another semantic boundary; the proposed bytecode analyses already address the demonstrated gaps.
- **B — Prefer the simpler existing-frame direct-call path initially; strengthened B1 for later zero-frame specialization. 98%.** B1 as written is insufficient. Do not build synthetic pause-frame reconstruction now.
- **C — C1 only. 98%.** Keep matching and replacement semantics in the VM, supporting Latin-1 and UTF-16. C2 duplicates runtime semantics and adds module text without demonstrated necessity.
- **D — Cut general `SINK` from this implementation round. 93%.** Keep the simpler wins. If later evidence warrants sinking, begin with strict unobserved identity and explicit GC/OSR state; avoid identity-tag tracking.
