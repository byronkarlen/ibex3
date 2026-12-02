I would keep rooting safety first and substantially narrow the rest of the programme. These are my five fundamental concerns, most serious first.

1. **#1 needs a safepoint safety model; scoped root lifetimes alone do not provide one.**

   A rooted slot can be updated by GC while a copied `Value` previously read from it remains stale. Conversely, tying every root to a borrow of the mutable scope can prevent subsequent allocations. “Require explicit reload” preserves the discipline-based failure mode the proposal aims to eliminate.

   Use an indexed handle table with RAII scope cleanup, and restrict access to movable values through a `NoGc` borrow that cannot survive a collecting call or host reentry. Root handles must remain usable across allocations without borrowing the allocation interface exclusively. `Cell` can support slot updates; it does not make escaped copies safe. Lints should supplement this boundary.

   Prove the API on nested allocations, argument slices, and reentrant callbacks before committing to a wholesale migration. Include the C/AOT safepoint contract: traced frame registers do not automatically protect copies held in C temporaries. The promised safety and zero additional hot-path cost depend on that boundary.

2. **The missing Exact3 execution and ownership contract belongs ahead of #4’s feature expansion.**

   The document does not establish who runs promise jobs, whether host calls can reenter the VM, how cancellation releases retained values, or how externally owned strings and buffers survive asynchronous work. These decisions connect rooting, zero-copy sharing, module evaluation, and weak-reference semantics.

   A `ModuleLoader` returning bytecode plus an async execution wrapper is insufficient to define module identity, dependency evaluation, cycles, and asynchronous completion. Adding these features independently risks incompatible lifetime and scheduling assumptions.

   Define the smallest execution contract needed by one real Exact3 application, including persistent host roots, external-data ownership, job scheduling, cancellation, and module evaluation. Split #4’s internationalization compatibility work from that runtime work. Drop its optional runtime compiler unless a concrete requirement establishes why the code cannot be compiled ahead of time; granting a capability does not resolve that constraint.

   Use the same application to establish the required debugging workflow. #6 should deliver usable source locations, profiles, and retention diagnostics early; the proposed CDP surface needs a demonstrated adoption requirement.

3. **#3 conflates repairing language lowering with building an optimizing compiler.**

   Source-text rewriting creates a credible correctness and source-location problem. A full typed SSA architecture is not a necessary remedy, and SSA itself does not solve JavaScript binding, suspension, or abrupt-completion semantics. Making that rewrite the prerequisite for specialization couples two substantial projects without establishing the dependency.

   Replace problematic text transformations with structured AST or CFG lowering that preserves bindings and spans. Separately, pursue measured optimizations in `ibex-aot`: bytecode dataflow analysis, known-callee specialization, unboxed numeric regions, and guarded shape specialization. Build-time profiling can inform those choices without introducing a JIT.

   **Yes, useful AOT specialization can happen without rewriting the frontend into SSA.** The supplied evidence does not establish that it will close *most* of the polymorphic gap. Judge it against Hermes on Exact3 workloads; the V8/Bun gap alone does not justify this programme. Introduce SSA where a demonstrated optimization requires it.

4. **#5 combines existing semantic correctness with an unestablished real-time collector requirement.**

   Incorrect exposed `WeakMap` semantics belong with current correctness work. They should not wait behind internationalization, tooling, or a compiler rewrite. Conversely, a 100+ MiB live heap competing with rendering on the UI thread is an architectural assumption that the document has not established for Exact3.

   Incremental marking also does not establish a `< 2 ms` collection bound: root processing, evacuation, and other indivisible work remain relevant. That promise would require a collector-wide design spanning Rust, C, AOT stores, and host boundaries.

   Split this item. Fix existing weak-collection semantics early. Add LOS only after measuring which large payloads actually move and their contribution to pauses. Establish Exact3’s heap sizes, execution thread, and latency budget before selecting incremental collection. Add `WeakRef` and finalization alongside the job/lifetime contract when required.

5. **#2 and #7 overextend a useful consistency fix into a generator and verification programme.**

   Encoding duplication is a strong reason to centralize opcode layouts and ABI declarations. It does not by itself justify generating interpreter and AOT control flow. Their exception handling, safepoints, and execution contexts still require distinct reasoning. File-size pressure is also insufficient justification for a new generation layer.

   Start with generated encoding metadata and ABI declarations, shared handwritten C fast-path helpers, and differential conformance tests. **Prefer that narrower header/conformance approach initially.** Generate larger C templates only if remaining duplication demonstrably causes defects or materially slows changes.

   Merge #7’s immediate assurance work into the relevant implementation changes: sanitizer runs, malformed-bytecode fuzzing, interpreter/AOT comparison, and focused verification of small safety kernels. Preserve an independent semantic oracle. Generating both implementation tables and Lean tables from the same mistaken definition prevents drift but does not establish correctness. Defer the broad verification pipeline until its connection to production code is concrete.

The resulting disposition of all seven items is:

| Item | Disposition for Exact3 |
|---|---|
| **#1 Rooting** | **Keep first; re-scope around a demonstrated safepoint API**, including host and C/AOT boundaries. |
| **#2 ISA generation** | **Narrow to encoding/ABI generation and shared helpers.** Do this early where it removes demonstrated duplication; defer full template generation. |
| **#3 Compiler/AOT** | **Split.** Bring forward structured lowering where correctness or source locations require it. Cut full frontend SSA as a prerequisite; specialize AOT from measurements. |
| **#4 Intl/modules** | **Split.** Prioritize the host execution contract and module features needed by actual packages. Select Intl/Unicode work from concrete compatibility blockers. |
| **#5 GC** | **Split and reprioritize.** Existing weak semantics move alongside #1; LOS follows measurements; incremental collection remains conditional. |
| **#6 Tooling** | **Re-scope and keep early.** Establish trustworthy source locations and useful profiling/retention diagnostics; expand debugger compatibility to meet Exact3’s actual workflow. |
| **#7 Verification** | **Merge targeted assurance into #1/#2 and ongoing correctness work.** Defer the standalone multi-tool pipeline. |