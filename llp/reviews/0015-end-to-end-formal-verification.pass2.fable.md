# Panel Review — LLP 0015 (Pass 2, fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model fable --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 2)

---

**Verdict:** the revised direction is sound, and Phases 0–1 are worth doing, but I would not move it to `Accepted` as worded. The work items are right; three of the claims attached to them do not hold against the code. This needs one editing pass, not another directional round.

This was read-only: no builds, benchmarks or Verus runs. The RFC's citations I checked (PIC branches, `data_ptr` cells, cage sizing, `vm_from_state`, statics, `fuel.rs`) are accurate.

## Fundamental issues

### 1. `T1b` does not deliver containment as stated
The External Pointer Table removes one forgery vector, but §4.2's payoff ("any single cage bug can corrupt only the guest's own heap") is false on the default configuration.
- **No boundary on mobile:** `Cage::reserve` maps exactly `max_heap_bytes` with no guard (`cage.rs:17`). `ptr_to_raw` and `raw_unchecked` add an unchecked `u32` offset in release (`gc.rs:209,238`), and C does `cage + (uint32_t)ov` (`dispatch_obj.inc.c:55`). With a 64 MiB cage, one corrupted in-cage offset reaches about 4 GiB of host memory.
- **In-cage values carry out-of-cage authority:** `NativeFnCell.bound_cap` plus a 16-bit generation tag selects the `CapTable` slot (`cap_table.rs:53`) and the external-native module/op (`builtins.rs:103`). Cage corruption therefore forges capabilities, so `T3` depends on full heap integrity.

**Instead:** state `T1b` as an explicit in-cage-attacker theorem (arbitrary cage bytes cause no out-of-cage access and no authority beyond the VM's grants), scoped to `hardened_va_cage`. That requires:
- a guard sized for the largest scaled index;
- re-validation of every in-cage value that indexes out-of-cage state;
- a cage-corruption fuzz mode under ASan.

On mobile, claim only "no host addresses stored in the cage".

### 2. The real seam is Rust↔C, and `TCB.md` understates it
`dispatch*.c` is not just dispatch glue; it mutates the heap alongside the kernel. It bump-allocates and writes cell headers (`dispatch_abi.h:791`), implements the write barrier (`:530`), and reads cells by raw offset. Every Verus heap or GC proof will assume a heap-well-formedness invariant that this unverified C must preserve.

That invariant would be stated separately in Verus, Lean and (optionally) CN with no mechanical link. Nothing proves that "the verifier accepts" is sufficient for the checks C elides. So `T1a` is an assurance case with proved components, not a theorem at the attacker boundary.

**Instead:**
- List all of `dispatch*.c` as a named assumption in `TCB.md`.
- Generate the well-formedness predicates for Verus and Lean from the single ISA table.
- Make the Verus heap invariant executable and assert it at every C→Rust transition in stress and fuzz builds.
- Say what happens to the existing Lean proofs (`Verifier`, `Gc`, `CapSec`, `ShapePic`); they are the natural home for the sufficiency theorem.

### 3. The binding scope proves none of `T1a`/`T2`/`T3`, and the pilot fallback voids them
Sealing `Value(pub u64)`, `HeapPtr32::new` and `HostCap(pub u32)` is all-or-nothing. One unmigrated file keeps forgery reachable, so a 3-file pilot can measure ergonomics and speed but not soundness. `T1a`, `T2` and `T3` all need the full Phase 2 migration, which is non-binding. If the kill criterion fires, "restrict to security-sensitive modules" yields no theorem at all.

**Instead:**
- Add a per-phase claims ledger. Phases 0–1 deliver named component lemmas; `T1`–`T3` are goals.
- Make the fallback the cage-attacker model from issue 1, which needs no built-in migration.
- Give "disproportionate ergonomic friction" a number.

Separately, Phase 0 item 4 mostly exists already. `HostCapResolve` is `CallBuiltin(405)` with register arguments (`cap_manifest.rs:178`) and is already checked fail-closed at runtime (`modules_rt.rs:887`). A static check needs constant-operand dataflow in the verifier; proving the runtime check is simpler.

### 4. Crate-graph isolation makes only half of `T2` and `T1a` structural
`#![no_std]` plus `#![forbid(unsafe_code)]` makes ambient authority and unbudgeted allocation unexpressible. It does not prevent unbounded loops, unguarded native recursion, or panics.
- **Panics:** `ibex-vm/src` has 1,089 `.unwrap()` calls and both release profiles set `panic = "abort"` (`Cargo.toml:32`). The "never aborts the host" clause has no mechanism, because Verus will not cover the built-ins.
- **Migration size:** it is larger than "~480 sites" suggests: 151 `format!` calls, `HashMap`/`BTreeMap` uses, and `f64` transcendentals that `core` lacks.

**Instead:** split `T2` into memory (structural) and time (tested, or lint-enforced). For panics, decide now between a `catch_unwind` boundary on the hardened build and declaring abort an availability outcome on mobile.

### 5. Verus is an untested assumption that contradicts an Active foundation document
- **No spike:** nothing in the repo exercises Verus, and `rust-toolchain.toml` pins 1.99.1.
- **My understanding of Verus, not checked against a current release:**
  - it pins its own `rustc`;
  - it needs `vstd` and macro dependencies, against the "zero-dependency core" claim;
  - it needs ghost permissions threaded through raw-pointer code, against "without forcing rewrites".
- **TCB gap:** Verus and Z3 are missing from the `TCB.md` list.
- **Conflict with LLP 0002:** it is Active, in `llp/foundation/`, and specifies Lean + Aristotle + Charon/Aeneas to match Exact3's workflow. The RFC lists it only as Related.

**Instead:** make a one-day Verus spike on `ibex-value` and `CapTable`, with a kill criterion, the first step of Phase 1. Amend LLP 0002 in the same change.

## Section 7 verdicts

| Question | Verdict | Confidence |
|---|---|---|
| 1. Verus + Lean oracle split | Right foundation for the Rust kernel, conditional on the spike. The seam is not fatal, but it is Rust↔C and spec↔spec, and it is currently unnamed (issues 2 and 5). | 0.6 |
| 2. `T1b` + Phase 0 pilot | Not cleanly. Both are the right work, and the staging concern is resolved. The containment claim is overstated, and the pilot cannot establish soundness (issues 1 and 3). | 0.75 |
| 3. Overall readiness | The direction is sound (0.8). It is not ready for `Accepted` as written; fix the `T1b` wording, the TCB line, the claims ledger and the LLP 0002 conflict first. | 0.7 |
