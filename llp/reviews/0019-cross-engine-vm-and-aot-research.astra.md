# Panel Review: LLP 0019 & 0019.000–0019.004 — Astra

- **Documents:** `llp/0019-cross-engine-vm-and-aot-research.research.md`, `llp/0019.000`–`0019.004` (Pass 1 Draft)
- **Reviewer:** Seat 3 (Weight 3) — Astra (`codex exec -m astra -c model_reasoning_effort=xhigh -s read-only ...`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

Three fundamental concerns, most serious first:

1. **0019.000 — The packed-object path assumes an object tag guarantees ordinary-object layout.**  
   [§2.1](/Users/ccheever/projects/ibex3/llp/0019.000-loop-cfg-packed-objects-cells-and-methods.rfc.md:28) checks `STAG_OBJECT`, then interprets the header as `(inline_capacity, shape_id)`. Arrays, TypedArrays, and closures also carry that tag; their corresponding header fields mean length, element kind, or function ID. Those values can accidentally satisfy the proposed shape/slot guards, causing reads from the wrong layout. The existing dense-object path explicitly checks `CELL_OBJECT` ([code](/Users/ccheever/projects/ibex3/crates/ibex-aot/src/loop_opt.rs:940)).  
   **Instead:** require `CELL_OBJECT` before interpreting the shape or inline slots, retaining the exact-PC bailout for other kinds. This is a representation-soundness prerequisite.

2. **0019.001 — Zero-frame TypedArray writers need recovery after partial execution.**  
   [§2.3](/Users/ccheever/projects/ibex3/llp/0019.001-aot-typed-leaf-views-and-direct-calls.rfc.md:42) admits mutating loops but specifies only entry rejection followed by an ordinary call. `VM_FLAG_FAST_DIRECT_OK` prevents scheduling pauses; it does not prevent data-dependent guard failures. Existing CFG array accesses can [bail inside the loop](/Users/ccheever/projects/ibex3/crates/ibex-aot/src/loop_emit_cfg.rs:400). For example, `for (let i=0; i<3; i++) a[i] += 1` on a two-element Float64Array reaches an out-of-bounds guard after two writes. Restarting the function repeats those writes.  
   **Instead:** admit writers only with a proof that execution cannot bail after the first observable write, or materialize a callee frame and continue at the precise failing PC. Entry guards alone do not establish the promised fallback semantics.

3. **0019.004 — `(pc, position)` omits repetition state in the actual matcher.**  
   The [eligibility exclusions](/Users/ccheever/projects/ibex3/llp/0019.004-regexp-bitstate-onepass-and-teddy.rfc.md:26) leave counted repetitions eligible, but the compiler implements them using [mutable counters](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/regexp.rs:758). Consequently, identical `(pc, position)` pairs can have different remaining repetition counts and different possible outcomes. For `/^(a|aa){3}$/` on `"aaaaaa"`, the split at position two is first explored with one repetition remaining; pruning its later visit with two remaining removes the successful match. An in-memory model confirmed this counterexample.  
   **Instead:** reject counter-dependent programs initially, or lower eligible expressions into an automaton whose state explicitly represents repetition progress. Establish eligibility against the actual opcode semantics before adding selective memoization.

**READY: 0019.002 and 0019.003 — no fundamental concerns.** LLP 0019 has no additional independent concern beyond the affected RFCs above.
