# Panel Review — LLP 0015 (Pass 2, astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -s read-only -m gpt-6-astra -c model_reasoning_effort=max`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 2)

---

**Not ready for `Accepted` yet. Four fundamental issues remain.**

1. **`T1b` requires more than an External Pointer Table and a guard cage.** Cage corruption can affect host addresses through ordinary metadata. For example, [`TRY_CALL_CLOSURE`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch.c:55) reads `_fn_id` from a cage-resident closure and indexes `vm->funcs[_fn_id]` without checking `num_funcs`. Removing `data_ptr` fields leaves this escape path intact. Likewise, scaled array offsets require containment beyond checking their starting pointer.

   This matters because `T1b` is the proposed protection **when normal heap invariants have already failed**, including the fallback if migration stops. Proofs assuming a valid heap cannot establish that property.

   **Instead:** define a separate corruption model and audit every cage-derived host-table index, address, length, and external-buffer lifetime against it. Keep EPT deployment as useful hardening, but claim containment only after that independent boundary is established, separately for mobile and server configurations.

2. **The proposed crate restrictions do not make resource, panic, or state-isolation violations unexpressible.** Safe `no_std` Rust still permits an infinite loop, unchecked recursion, panicking operations, and process-global atomic state. A metered iterator cannot bound arbitrary computation inside its loop body. These restrictions therefore cannot justify excluding built-in implementations from the corresponding proof obligations. [`core` includes panic and synchronization facilities](https://doc.rust-lang.org/core/index.html).

   This undermines the central promise that a built-in logic bug cannot defeat containment. The budgeted allocator solves an important allocation problem, but does not establish bounded execution or host-process survival.

   **Instead:** specify an enforced execution subset or instrumentation covering all control-flow cycles, recursion, panic paths, and persistent state. Alternatively, explicitly retain built-in control flow in the `T1a`/`T2`/`T3` trust boundary and narrow those guarantees. The existing build/lint gate can enforce restrictions without adding a sixth check.

3. **Manifest consistency does not establish compiler-independent package authority.** [`HostCapResolve`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/modules_rt.rs:888) takes a package identity from guest arguments and checks membership in the enclosing artifact’s declared capabilities. Moving that check into the verifier establishes consistency with the manifest; it does not establish which package owns the calling code.

   An authenticated artifact digest authenticates the bytes. It does not prove that a faulty compiler preserved package boundaries when producing those bytes. A bundle containing an authorized privileged package can still contain incorrectly attributed calls. Proving the package-graph gate alone does not prove the compiler preserves its decision.

   **Instead:** either state that arbitrary-bytecode guarantees cover the artifact’s authorized capability set while package isolation still trusts compilation, or introduce authenticated bytecode principals and enforce their capability and cross-principal call boundaries. The narrowed `T5(1)` is useful, but cannot carry the stronger isolation claim.

4. **The proof plan still needs a compositional safe-API pilot.** Verus checks contracts at verified callers; it does not automatically establish that an exported API is safe for arbitrary ordinary-Rust clients. Its documentation explicitly distinguishes verification from Rust-style unsafe encapsulation. [Verus memory-safety documentation](https://verus-lang.github.io/verus/guide/memory-safety.html).

   The three-file migration pilot tests ergonomics and performance, while Phase 1 concentrates on comparatively pure code. Neither necessarily exercises the load-bearing proof boundary: moving cage storage, branded values, rooting, and suspended C re-entry. Also, until C-body proofs exist, the trusted scope includes the unproved opcode bodies, not merely computed-goto glue.

   **Instead:** include one actual Verus proof of a representative allocation/rooting/re-entry path in the pilot. Require every exported precondition to follow from ordinary Rust types or runtime checks, and enumerate every trusted C body and pointer/FFI primitive. This is the evidence needed before committing to whole-kernel verification.

| Pass 2 question | Verdict | Confidence |
|---|---|---:|
| **1. Verus + Lean oracle split** | **Conditional yes.** A reasonable foundation, subject to the compositional pilot and explicit C trust boundary above. | **0.86** |
| **2. EPT + cage + three-file pilot resolves soundness/staging** | **No.** Useful hardening and staging, but the claimed corruption containment does not follow. | **0.98** |
| **3. Ready for `Accepted`** | **No.** Revise these theorem boundaries and pilot obligations first; the focused hardening work remains worth doing. | **0.95** |