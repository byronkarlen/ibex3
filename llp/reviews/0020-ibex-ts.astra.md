# Panel Review — LLP 0020 (astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -s read-only -m gpt-6-astra -c model_reasoning_effort=max -`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

I see four fundamental issues.

1. **The stated cross-target equality does not follow from the proposed numeric implementation.** Disabling FMA and fast-math does not make native `sin`/`cos` agree bit-for-bit with browser `Math.sin`/`Math.cos`. Likewise, the existing type-erasing bytecode frontend cannot preserve Ibex-specific integer arithmetic unless those operations are explicitly lowered first. This affects the central promise of one portable language.

   **Instead:** Define one operational semantics in TypedIR and lower it consistently into all backends, including `.ibc`. Restrict bit-identical certification to a specified deterministic numeric core. Other math operations must either use a common implementation, accepting generated helper code, or have a weaker equivalence contract. Differential testing belongs in Phase 1.

2. **A per-call arena and thin boundary wrappers cannot implement the unrestricted heap and sharing semantics described.** Mutable class graphs can escape calls and form cycles. Resetting their arena invalidates live objects; retaining module arenas indefinitely avoids reclamation. Separately, validating arguments does not establish ownership, preserve aliases between two heaps, or keep Rust-owned memory alive across suspension. These are prerequisites for soundness and capability safety.

   **Instead:** Start with allocation-free kernels over explicitly borrowed buffers and slabs, with ownership retained through completion or suspension. For unrestricted standalone class/array graphs, choose precise non-moving tracing GC. Embedded integration needs an explicit representation and rooting protocol for shared objects and handles; ordinary VM objects cannot automatically become direct-layout native objects through argument unboxing.

3. **Exact resumable fuel and snapshots cannot be supplied solely by an entry/exit wrapper.** A recursive native kernel can exhaust fuel with multiple live C frames, unboxed locals, and borrowed pointers. Preserving the existing VM contract requires reconstructing that entire execution state. Chunking fuel changes interruption points unless it is tied to the bytecode accounting and existing OSR protocol.

   **Instead:** Make resumable execution a TypedIR/backend obligation and reuse the existing AOT/OSR machinery, with explicit mappings for frames, values, roots, and fuel accounting. Initially, typed programs can execute as `.ibc` inside the VM while standalone native and browser targets ship. Enable embedded native execution when its suspension and resumption mappings pass parity tests.

4. **The recursive `Expr` example cannot have the universally inline representation promised for `Value<T>`.** Its recursive fields cannot contain complete `Expr` values inside their own C tagged union: that would require infinite size. Forbidding identity observation permits representation changes, but does not eliminate the required indirection or storage. This matters directly to the promised tree/union workloads, FFI layouts, and allocation certificates.

   **Instead:** Distinguish finite inline value records from recursive immutable data. Represent recursive edges using explicit references or arena indexes—or specify automatic boxing and expose its allocation effects. Reserve the unconditional contiguous-layout and direct Rust ABI promises for types whose complete layout is finite and known.

My architectural choices are:

| Question | Choice and rationale | Confidence |
|---|---|---:|
| **Fork 1: 1A vs. 1B** | **1A.** A deliberately bounded Rust checker fits the independent soundness requirements and compiler-speed goal. Use `tsc` to check compatibility of accepted programs, rather than as the soundness authority. The latency figures remain targets to measure. | **93%** |
| **Fork 2: 2A vs. 2B; memory model** | **2A**, with a narrower initial surface. For its unrestricted standalone heap, choose **(iii) precise non-moving mark-sweep with explicit roots**. Use arenas where confinement is established. Keep VM objects VM-managed until an explicit bridge supports their lifetime and identity. | **82%** |
| **Fork 3: 3A vs. 3B** | **3A**, with the deterministic numeric scope corrected above. Defined cross-target semantics are essential; undefined behavior cannot support this product’s verification promise. | **98%** |
| **Fork 4: 4A vs. 4B** | **4A.** Certify concrete, transitive TypedIR properties under stated target and boundary assumptions. Keep allocation, GC safepoints, and fuel suspension distinct. Treat actual vectorization and machine performance as backend evidence, not consequences of type soundness. | **95%** |
| **Open Question 5: simplest shape** | **A typed kernel core:** scalar functions, finite immutable records, typed contiguous storage, and borrowed slab views, lowered from one TypedIR to C, JS, and `.ibc`. Use `.ibc` for initial VM integration. Add general heap graphs and resumable native integration as separate extensions. This delivers a complete slice of the four goals without first building another general object runtime. | **94%** |
