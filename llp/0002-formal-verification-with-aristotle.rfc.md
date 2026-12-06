# LLP 0002: Formal Verification with Lean 4 and Aristotle

**Type:** RFC
**Status:** Active
**Systems:** Verification, Value, Bytecode, Heap, VM, CapSec
**Author:** Charlie Cheever
**Date:** 2026-12-02
**Related:** LLP 0000, LLP 0001, LLP 0015

## Summary

**ibex3** uses `unsafe` Rust, a C `musttail` dispatch kernel, compressed 32-bit heap pointers, generational copying GC, and capability-security invariants to beat Hermes on speed and memory. Those are precisely the components where subtle bugs are catastrophic (memory unsafety, GC corruption, tag confusion, prototype-chain IC unsoundness, or capability forgery).

This RFC lays out how we formally verify ibex3's load-bearing invariants in **Lean 4** (pinned via `lean-toolchain`, matching Exact3's Lean workflow) using **Aristotle** (Harmonic's automated Lean 4 prover) to synthesize machine-checked proofs — **with zero runtime cost on the VM hot path** and **without adding to the 60-second blocking gate**.

## 1. Core principle: verify what justifies `unsafe` and security, not the entire JS library

Trying to formally verify every line of ECMAScript built-ins (`Intl`, `Date`, `RegExp`, `Array.prototype.sort`) would stall the project and duplicate Test262. Instead, formal verification targets the **small, high-leverage kernel** whose correctness underpins memory safety, security, and fast-path optimizations:

| Target | What is proved in Lean 4 | Why it pays off |
|---|---|---|
| **1. `Value` & `SmallValue` encoding** | Bit-level disjointness of all NaN-boxed `Value` tags (`f64`, immediates, `HostCap`, `HeapPtr32`) and 32-bit `SmallValue` tags (`Smi`, compressed pointers, `BoxedDouble`, immediates); canonical NaN and `-0.0` preservation; round-trip `pack`/`unpack` bijection; **no arithmetic or coercion can forge a `HeapPtr32` or `HostCap`**. | Justifies branch-free tag checks and `unsafe` pointer/double bitcasts in the hot loop and proves type-confusion/capability-forgery impossibility. |
| **2. `.ibc` bytecode verifier soundness** | Any `.ibc` function accepted by `verify()` has valid opcode boundaries, in-bounds jump targets, register indices `< frame_regs`, valid constant/IC/function indices, and well-formed exception-handler ranges. | Formally justifies eliding per-instruction register/jump bounds checks in the fast `musttail` dispatch kernel. |
| **3. Generational GC & write-barrier completeness** | On the cage model (`[0, TEMPLATE_END)`, nursery `[TEMPLATE_END, NURSERY_END)`, old gen): Cheney evacuation preserves reachability with zero dangling pointers; the single-compare write barrier `(obj_off - TEMPLATE_END) >= NURSERY_SIZE && is_nursery_ptr(val)` captures every old→young edge; hard byte-cap accounting never silently overflows. | Eliminates the hardest-to-reproduce class of VM bugs (missing barriers, forwarding bugs, GC corruption). |
| **4. Capability security invariants** | `HostCap` values are unforgeable (cannot be synthesized by any bytecode op or value conversion); `immutable_prototype` shapes reject all direct prototype mutations while allowing derived-object shadowing `[[Set]]` without mutating the prototype; capability-free `globalThis` and scoped `eval` cannot escalate authority. | Turns capability security from "hoped-for discipline" into a machine-checked theorem. |
| **5. Shape transitions & 4-entry PIC equivalence** | A polymorphic inline cache hit (matching receiver `ShapeId` and `proto_epoch`, including absent-property and prototype-holder entries) yields the exact same result as full ECMAScript `OrdinaryGet` / `OrdinarySet` lookup — including when intermediate prototypes are mutated. | Proves the fastest property-access path cannot silently diverge from JS semantics. |
| **6. Executable Lean 4 core ISA semantics** | A small executable Lean 4 step function for the core `.ibc` register machine compiled natively via `lake build`, run differentially against **both** the Clang `musttail` kernel and the Rust `match` oracle (following Exact3's `semantics/` pattern). | Anchors both fast and reference interpreters to one mathematical specification. |

## 2. How Lean 4, Aristotle, and Rust fit together

1. **Specifications & theorem statements live in `formal/`** (a self-contained Lean 4 package with `lakefile.toml` and `lean-toolchain`, zero heavy external proof dependencies unless needed).
2. **Aristotle discharges proofs automatically:**
   - Authors and coding agents write the Lean 4 definitions and theorem statements (starting with `sorry` stubs) alongside the corresponding Rust/C design.
   - **Aristotle** is invoked to synthesize full Lean 4 proof terms for each theorem.
   - **Local machine verification is the only trust root:** every proof returned by Aristotle is checked locally by `lake build` with `#print axioms` asserting **zero `sorry` and zero custom axioms** (only Lean's standard kernel axioms). A proof is never trusted until the local Lean 4 kernel accepts it.
3. **Bridging formal proofs to the Rust implementation (amended by LLP 0015):**
   - **Direct Rust-level verification (Verus + Z3 `QF_FPBV`)** (`formal/verus/` + `formal/z3/`) replaces the earlier speculative Charon/Aeneas extraction plan for pure-Rust core modules (`ibex-value` bit-level layout & IEEE-754 `f64` Z3 bit-vector proofs, `ibex-heap` External Pointer Table containment, `ibex-bc` verifier & `(bid, argc)` `CallBuiltin` allowlist, extracted pure `CapTableCore`, `PackagePolicy` `T5(2)` confinement, and compositional safe-API rooting/re-entry protocols) with zero third-party shipping runtime dependencies.
   - **Lean 4 meta-theory & executable differential oracle** (`formal/IbexFormal/` + `crates/ibex-vm/tests/lean_differential.rs`) continues to own GC Cheney reachability, `CapSec` unforgeability/lockdown, `ShapePic` equivalence, and executable differential checking against the C `musttail` dispatch kernel (alongside `IBEX_GC_STRESS=1`, Clang UBSan, and Miri).
   - **One-command offline audit (`./scripts/verify-proofs.sh`):** runs `lake build`, `formal/CheckAxioms.lean` (asserting zero `sorryAx` / zero custom axioms), Verus (`formal/verus/lib.rs`), and Z3 `QF_FPBV` (`formal/z3/ieee754_value.smt2`), wired into `scripts/verify-async.sh`.
4. **Loop budget discipline (`rules/RULES.md`):**
   - Formal proof verification (`lake build` + Aristotle proof runs) runs **asynchronously** — never as a sixth blocking check and never slowing down the 60-second local edit-verify gate.
   - Recorded proof verdicts and theorem checklists are tracked beside the code so regressions are caught per commit without blocking inner-loop speed.

## 3. Phasing

- **Phase 1 (alongside core VM & compiler):**
  - Initialize `formal/` (`lean-toolchain` pinned to `leanprover/lean4:v4.34.1`, matching this machine).
  - Formalize and prove **Target 1 (`Value` / `SmallValue` encoding)**, **Target 2 (`.ibc` verifier soundness)**, and **Target 4 (`HostCap` unforgeability & `immutable_prototype` soundness)** with Lean 4 + Aristotle.
- **Phase 2 (alongside compiler/seam/core JS):**
  - Formalize and prove **Target 3 (GC & write-barrier completeness)** and **Target 5 (Shape/PIC equivalence)**.
  - Wire **Target 6 (executable Lean 4 core ISA differential checker)** against the Rust oracle and C `musttail` kernel.
- **Phase 3 (hardening — superseded and executed under LLP 0015):**
  - Replaced speculative Charon/Aeneas extraction with direct offline **Verus + Z3 `QF_FPBV`** verification (`formal/verus/`, `formal/z3/`) alongside Lean 4 (`formal/IbexFormal/`, `formal/CheckAxioms.lean`), `TCB.md`, `VERIFICATION.json`, and `./scripts/verify-proofs.sh`.

## 4. Non-goals

- Do not block Phase 1/2 speed milestones on proving properties of full ECMAScript built-ins (`Intl`, `Date`, `RegExp`, etc.) — Test262 and Hermes/Bun/V8 differential testing govern those.
- Do not constrain the hot `musttail` / SIMD runtime paths to be pure-extractable Rust; keep the extractable/provable boundary clean so proofs *justify* the fast paths rather than handicapping them.

## 5. Verification ledger (2026-12-02)

All **6/6** formal verification targets are implemented in `formal/IbexFormal/` (`leanprover/lean4:v4.34.1`) and machine-checked locally by `cd formal && lake build` with **0 `sorry`** and zero custom axioms:

- **Target 1 (`Value.lean`):** Bit-level tag disjointness of `Value` and `SmallValue`, canonical NaN / `-0.0` preservation, `pack`/`unpack` bijection, and unforgeability of pointers and `HostCap`.
- **Target 2 (`Verifier.lean`):** Bytecode verifier soundness — accepted functions satisfy opcode-boundary, jump-target, register-index, constant/IC/function-index, and exception-range invariants.
- **Target 3 (`GC.lean`):** Generational GC Cheney evacuation reachability preservation and single-compare write-barrier completeness (`old → young` edge capture).
- **Target 4 (`CapSec.lean`):** `HostCap` unforgeability, `immutable_prototype` direct-mutation rejection with override-safe derived `[[Set]]`, and `indirect_eval_cannot_escalate`.
- **Target 5 (`PIC.lean`):** 4-entry polymorphic inline cache (`PIC_OWN_INLINE`, `PIC_PROTO_INLINE`, `PIC_ABSENT`) equivalence with `OrdinaryGet`/`OrdinarySet` under `proto_epoch` invalidation.
- **Target 6 (`CoreISA.lean` + `crates/ibex-vm/tests/lean_differential.rs`):** Native-compiled executable Lean 4 register-machine oracle tested differentially against `ibex-vm` (passing in normal, `IBEX_GC_STRESS=1`, and Clang UBSan modes).
