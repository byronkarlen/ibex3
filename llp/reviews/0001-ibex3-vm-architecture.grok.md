**Reviewer family:** Grok (grok-4.7, effort xhigh)
**Provider / runtime:** grok CLI (`grok -p ... -m grok-4.7 --effort xhigh`)
**Date:** 2026-12-02
**Redacted:** no
**Method:** cli-runner (panel pass 1, commit `ca0de1e76b6d993b2adfbf056d574ab20b2d2d19`)

---

The overall approach is right: an interpreter-first AOT register machine, NaN-boxed registers, a compressed cage, a generational garbage collector (GC), hidden classes, Oxc, no Contract interpreter, and no just-in-time compiler (JIT). Four Phase 1 locks would freeze the wrong artifact, and the RegExp fork is a second product.

## 1. The architecture lock measures the layer you already know is not the bottleneck

Issue: Phase 1's exit gate is hand-assembled microkernels, and it blocks the compiler. Phase 2 then builds a static single assignment (SSA) pipeline together with the seam and the core built-ins, and treats that bundle as the Hermes proof.

Why it is fundamental: LLP 1189 already says this layout closes most of the microkernel gap, and that codegen quality is about a 4–5× factor on the composite workloads that define the product bar (Zod, Effect, JSON). A green microkernel gate can still leave the product 4× behind, and an instruction set architecture (ISA) tuned for hand-written bytecode can be hostile to the compiler that has to emit it. An SSA intermediate representation (IR) is the long way to the passes that actually move that number: literal buffers, number specialization, call-window coalescing, and flat closures. `hermesc -O` gets there with bytecode-level optimization.

Instead: Keep hand-assembled kernels as a spike that can kill a bad interpreter. Lock the architecture only when a real compiler emits `.ibc` from source for J1 and the object, call, closure, and array kernels at ≤ 1.0× Hermes. Make that compiler a `hermesc`-style bytecode optimizer, not an SSA pipeline, until a profile names a missing SSA-quality pass. Split the later gates so the compiler, the seam, and the built-ins can fail separately.

## 2. Heap slot width is the ABI, and 64-bit slots are the wrong default

Issue: Registers are 64-bit NaN-boxes, and heap slots start as 64-bit `Value`, with Hermes-style 32-bit `SmallValue` deferred until J4/J5 resident set size (RSS) is measured.

Why it is fundamental: The J4/J5 bar is ≤ 1.2× Hermes incremental RSS. Hermes meets its speed bar with 32-bit heap slots. On object-heavy runs, 64-bit slots are a layout ceiling, not a tuning problem. The slot encoding is baked into every property access, inline cache (IC), write barrier, snapshot, and seam view. Changing it after the Phase 1 interpreter is a new VM.

Instead: 64-bit `Value` in registers, 32-bit `SmallValue` in heap slots from the first cage implementation (compressed pointer, 29-bit small int, immediates, boxed double). Widen only if a profile shows the expand instruction is why a speed gate failed.

## 3. A hand-written assembly interpreter for two instruction set architectures (ISAs) should not be the Phase 1 engine

Issue: The fast path is hand-written `global_asm!` or `.S` for arm64 and x86-64, kept in lockstep with a Rust `match` interpreter, and Phase 1 cannot exit until they match. Nightly `become` is the other candidate.

Why it is fundamental: Stable Rust tail calls do not pin `PC`, frame, cage base, and the IC table, so `become` cannot be the JavaScriptCore (JSC) LLInt-style loop. A full interpreter written three times, before the ISA is frozen by a compiler, is how the semantics drift and how agents lose the ability to change opcodes. Hermes meets this same bar with one computed-goto dispatch loop. Raw `.S` also drags in the Windows ABI, which is not a target in LLP 0000.

Instead: One opcode list is the semantics. Phase 1 ships the portable Rust loop plus a single Clang `musttail` or computed-goto translation unit for arm64 and x86-64. Drop to a short `global_asm!` stub only for the dispatch, allocation, or IC sequence that misses the gate. Keep Windows off that matrix.

## 4. The wire format and the execution format are different machines

Issue: Section 3.4 runs the assembly interpreter directly on variable-width `.ibc`. Predecode is left as a later measurement.

Why it is fundamental: The same prior art says predecoded wide immediates were part of closing the microkernel gap, and mmap of compact bytecode is part of winning cold boot. Those are both real, and they are not the same representation. An assembly dispatcher built around variable-width program-counter updates gets rewritten if predecode wins. Two full interpreters for the experiment costs more than the experiment is worth.

Instead: `.ibc` stays compact and variable-width, mmap-able, verified at load. The interpreter executes fixed-width predecoded ops with side-table ICs. Predecode per function on first call so unused code does not tax boot. Measure eager versus lazy versus no predecode as a loader policy on that one execution ISA.

## 5. A from-scratch RegExp engine will sink the spec tail

Issue: Open question 5 treats "write a fast bytecode or NFA+DFA RegExp engine" as a peer of porting one. J6 (Marked) and full ECMAScript RegExp both depend on that choice. RegExp is also specified as link-by-use, which is right, but the engine behind it is the risk.

Why it is fundamental: Unicode sets, lookaround, backreferences, and Annex B, at Hermes speed, are a second compiler project. It lands in Phase 3 next to the rest of the spec tail. Engines that write this themselves spend years on it and still miss either conformance or the benchmark.

Instead: Put a proven JS-compatible matcher behind the built-in (a Rust port of QuickJS `libregexp`, or a maintained equivalent). SIMD-prefilter literal prefixes for Marked. Leave it link-by-use, in the same bucket as `Intl`.

## Decisions

1. Dispatch: one Clang `musttail` or computed-goto translation unit, fed by one opcode list. Assembly only for a measured hot stub. Confidence **0.78**.
2. Heap slots: 32-bit `SmallValue` in the heap from day one, 64-bit NaN-boxes in registers. Confidence **0.70**.
3. Bytecode: variable-width wire format, lazy fixed-width predecode for execution. Confidence **0.74**.
4. Old-generation GC: stop-the-world generational collector. Concurrent marking only if a measured Exact3 pause requires it. Confidence **0.86**.
5. RegExp: port a proven engine, do not write one. Confidence **0.83**.
