# `ibex3` Trusted Computing Base (`TCB.md`)

**Governing RFCs:** [LLP 0015](./llp/0015-end-to-end-formal-verification.rfc.md) (Phases 0–1 implemented & verified), [LLP 0002](./llp/0002-formal-verification-with-aristotle.rfc.md)  
**Machine-readable ledger:** [`VERIFICATION.json`](./VERIFICATION.json)  
**Offline verifier:** [`./scripts/verify-proofs.sh`](./scripts/verify-proofs.sh) (audit self-test: [`./scripts/verify-proofs.test.sh`](./scripts/verify-proofs.test.sh))

This document states **exactly** what `ibex3` proves offline today (Phases 0–1), what is tested empirically, and every component that remains unproved inside the Trusted Computing Base (TCB). No claim beyond the verified Phase 0–1 tier may be made without first landing the corresponding proof and updating this ledger.

---

## 1. Verified Configuration

- **Formally verified profile:** Interpreter-only `.ibc` bytecode execution (`ibex-cli` / `ibex-vm` default configuration, zero JIT, zero third-party runtime Rust dependencies).
- **Primary Host-vs-Guest boundary (`T1b`, 64-bit servers):** `VmConfig { hardened_va_cage: true, lockdown: true, .. }` (enabled by default in `ibex-agent` / `ibex3-agent` / `VmPool` on 64-bit non-iOS Unix) — reserves a 4 GiB guest cage followed by a 40 GiB `PROT_NONE` OS guard (`44 GiB` total VA; fails closed if requested on non-64-bit or non-Unix platforms), removes all raw native `data_ptr`s from guest-cage cells via the kernel-owned External Pointer Table (`ibex-heap/src/ept.rs`) with generation-checked GC handles and GC-invalidated borrowed arena slots, clamps all C/Rust external-string & TypedArray accesses against EPT lengths, and bounds-checks cage-indexed host tables (`vm->funcs`, `shapes`, `atoms`, `mod_strings`, `externals`, `CapTable`).
- **Mobile / iOS profile (`hardened_va_cage: false`):** Retains EPT (`data_ptr`-free cage cells with kernel-owned bounds/kind/generation tags) and out-of-cage host-table bounds checks without the 44 GiB VA reservation. Full `T1b` scaled-offset containment requires `hardened_va_cage: true`.
- **Selective AOT (`ibex-aot`):** Explicitly **outside** the formally verified boundary (covered continuously by `--step-fuel` differential parity tests, Clang UBSan, and `IBEX_GC_STRESS=1`).

---

## 2. Machine-Checked Offline Proofs (Reproducible via `./scripts/verify-proofs.sh`)

Every proof below checks offline on `HEAD` (and is enforced on every push/PR in `.github/workflows/ci.yml` via the `formal-proofs` job) with **zero `sorry`**, **zero `assume`**, **zero `admit`**, **zero `assume_specification`**, and **zero hollow `external_body` / `external` / `truncate` axioms** (including static zero-cheat auditing of both `formal/verus/*.rs` and the shared production core files):

| Prover | Artifacts | Exact Scope Verified |
|---|---|---|
| **Verus** (`0.2026.11.29`) | `formal/verus/lib.rs` (6 modules + 2 directly-verified production cores, **202 verified obligations, 0 errors**) | `value_proofs.rs` (`Value`/`SmallValue`/`HeapPtr32` bit-level tag disjointness & 29-bit `Smi` bijection); `ept_proofs.rs` **directly compiling & verifying [`crates/ibex-heap/src/ept_core.rs`](./crates/ibex-heap/src/ept_core.rs)** (generation-checked EPT handle encoding/decoding, strict non-zero generation advance, kind-tag disjointness including fail-closed read-only `EPT_KIND_BUFFER_RO` write/subslice-mut rejection, recycled-slot ABA rejection, `T1b` arbitrary in-cage corruption subslice containment, borrowed-arena GC invalidation, O(1) arena reset); `cap_table_proofs.rs` (`CapTableCore` exact 3-way alive/free/retired partition, `max_caps` and `4 * max_caps` retired-slot ceilings, 16-bit `gen_tag` injectivity over `1..=65_535`, permanent slot retirement at `65_535`, `authorize_invoke`, `revoke`/`revoke_all` permanence, `clear()` monotonic epoch & generation advance, `bind_prelude_meta` bounds/duplicate rejection); `package_policy_proofs.rs` (`PackagePolicy` `T5(2)` relative-path confinement & default-deny import/capability gates); `verifier_proofs.rs` **directly compiling & verifying [`crates/ibex-bc/src/verify_core.rs`](./crates/ibex-bc/src/verify_core.rs)** (30-ID `(bid, argc)` `CallBuiltin` non-privileged allowlist excluding privileged IDs `0,1,2,7,160,333,459,555,566` for all `argc`, Stage 1–3 overflow-safe table/register/window/jump/handler bounds, `UpvalMask` bitset ops, Pass-4 `RegType` CFG merge lattice soundness, `PutOwnBySlot` fresh-object provenance & `UpvalCell` escape/type gates); `safe_api_rooting_proofs.rs` (protocol model of `Handle`/`Local<'a>` epoch preservation across GC, `VmScratch` `T2` budget bound, single-active-context C↔Rust re-entry ownership). |
| **Z3 `QF_FPBV`** (`4.16.0`) | `formal/z3/ieee754_value.smt2` (**5/5 `unsat`**) | Exact bit-level IEEE-754 `Float64` verification: every non-NaN `f64` satisfies `to_bits < FIRST_TAG_BITS`; `CANONICAL_NAN_BITS` is a quiet NaN `< FIRST_TAG_BITS`; `Value::from_f64` never collides with any tag or pointer; exact round-trip preserving `-0.0` vs `+0.0` and subnormals; 29-bit `Smi` `[-2^28, 2^28 - 1]` lossless embedding & strict `-0.0` rejection. |
| **Lean 4** (`v4.34.1`) | `formal/IbexFormal/*.lean`, `formal/IbexFormal.lean`, `formal/CheckAxioms.lean` (**20 audited headline theorems, 0 `sorryAx`, 0 custom axioms**) | `Value` / `SmallValue` tag disjointness; `Verifier` stream soundness + `verifyStream_callBuiltin_allowlisted` + `privileged_builtins_forbidden` (explicitly covering IDs `0,1,2,7,160,333,459,555,566`); `Gc` Cheney evacuation reachability + monotonic cap accounting; `CapSec` `HostCap` unforgeability, `immutable_prototype` mutation rejection, `indirect_eval_cannot_escalate`; `ShapePic` 4-entry PIC equivalence under `proto_epoch`; `CoreIsa` executable register-machine oracle tested differentially against `ibex-vm` (`lean_differential`). |

---

## 3. Empirical Assurance (Not Machine-Proved Theorems)

- **Miri (`cargo +nightly miri test`):** Validates the `StateBox(NonNull<VmState>)` + `NonNull<Vm>` single-active-context C↔Rust re-entry aliasing pattern on the `root::tests::miri_dispatch_reentry_single_active_context` harness under both Stacked Borrows and Tree Borrows (`-Zmiri-tree-borrows`). Production C/AOT entry points (`enter_closure_in`, `resume_with_fuel`, `ibex_aot_dispatch_interpreted`) all route through the shared `Vm::enter_c_dispatch` / `Vm::enter_aot_fn` helpers using that same pattern (Miri cannot execute the foreign C TU directly).
- **Executable C↔Rust Heap Well-Formedness (`IBEX_GC_STRESS=1`):** Asserts nursery bounds/alignment, cage base, and EPT table pointer/length synchronization at every C→Rust transition under aggressive GC stress, passing `test262-core.mjs` (107/107) and `real-libs.mjs` (5/5).
- **Phase 1 `Local<'a>` / `VmScratch` Ergonomic Pilot:** Piloted across `object_es2024.rs`, `json.rs`, and `array_generic.rs` (`1.01×` LOC delta) to bound scratch vectors under `Heap::charge_aux` and reduce manual root-stack churn; full borrow-checker elimination of raw `Value`/`HeapPtr32` escape across all allocating VM APIs remains Phase 2 work.
- **Structure-Aware Deterministic Fuzzers & Sanitizer Suites:** Fuzzing of malformed `.ibc` modules, `IBS0` snapshots, `CapTable` sequences, and arbitrary in-cage cell corruption (including corrupted `header.extra`, `byte_len`, cross-kind handles, and stale generations across C fast paths and Rust readers), run under AddressSanitizer (`-Z sanitizer=address`) and Clang UBSan.
- **Rust Lockstep Parity Tests (`crates/ibex-vm/tests/llp0015_hardening.rs`):** Exhaustively checks all `65,536 × 256` `(bid, argc)` `CallBuiltin` pairs, `ibex-value` constants, `ibex-heap` EPT constants, `CapTableCore` transitions, and `PackagePolicy` against the verified specifications on every `cargo test`.

---

## 4. Explicit Trusted Computing Base (Remaining Unproved Assumptions)

Every security claim in `ibex3` assumes the correctness of the following unproved components:

1. **Compilers & Linkers:** `rustc` (and its LLVM codegen backend), Clang/LLVM (compiling `dispatch*.c` and `ibex-aot`), and platform linkers. These are source-level proofs, not binary-level verified compilation (CompCert/CakeML).
2. **Proof Checkers, Compiled Reduction & SMT Solvers:** Lean 4 kernel (`v4.34.1`), Lean's compiled `decide` / `bv_decide` LRAT proof checker (`Lean.ofReduceBool` / `Lean.trustCompiler`), Verus (`0.2026.11.29`), and Z3 (`4.16.0`).
3. **Standard Libraries:** Rust `core` / `std` (heap allocator, `Vec`, `HashMap`) and platform `libc`.
4. **Unproved C Dispatch Kernel:** All of `crates/ibex-vm/src/dispatch.c`, `dispatch_abi.h`, `dispatch_arith.inc.c`, `dispatch_call.inc.c`, `dispatch_obj.inc.c`, `dispatch_native.c`, and `dispatch_coll.c` — including GNU computed-goto dispatch glue (`goto *jt[*ip]`) and every C fast path. C-side bounds checks (`vm->funcs[_fn_id]`, `ept_resolve*`, `str_raw_view`, `FLAG_FROZEN`, array/map/set capacity checks) are audited and ASan/fuzz-tested, not yet formally verified with CN/VST.
5. **Unproved Moving GC & Built-in Modules:** `crates/ibex-heap/src/gc.rs` (moving copying collector is verified on a Lean 4 model in `Gc.lean` and tested under `IBEX_GC_STRESS=1`, not yet Verus-proved directly at Rust source level) and built-in modules outside the 3-file `Local<'a>`/`VmScratch` pilot (`object_es2024.rs`, `json.rs`, `array_generic.rs`). Full in-cage integrity (`T1a`) and intra-realm per-package `T3` are **not** claimed in Phases 0–1 (mutually distrusting principals must run in separate VMs via `RealmTemplate` resets).
6. **Spec-to-Implementation Correspondence:** `ept_proofs.rs` and `verifier_proofs.rs` directly compile and verify the literal production core files ([`crates/ibex-heap/src/ept_core.rs`](./crates/ibex-heap/src/ept_core.rs) and [`crates/ibex-bc/src/verify_core.rs`](./crates/ibex-bc/src/verify_core.rs)) via single-source `#[path]` inclusion with zero mirror copies; the remaining Verus modules (`value_proofs.rs`, `cap_table_proofs.rs`, `package_policy_proofs.rs`, `safe_api_rooting_proofs.rs`) verify extracted pure Rust models checked against production crates via lockstep tests (`crates/ibex-vm/tests/llp0015_hardening.rs`). Full in-place Verus annotation of every production crate awaits Phase 2.
7. **Operating System & Virtual Memory:** OS `mmap` / `mprotect` enforcement of the 40 GiB `PROT_NONE` guard region (`hardened_va_cage: true`) and OS process/memory isolation.
8. **Hardware ISA & Microarchitectural Side Channels:** CPU ISA faithfulness is assumed. **Speculative execution and timing side channels (Spectre, Meltdown, cache/branch-predictor timing) are NOT mitigated by in-process sandboxing.** Mutually adversarial multi-tenant secrets in the same address space MUST pair `ibex3` with OS process isolation.
9. **Host Contract (`LLP 0015` §3.1):**
   - Host `CapCallback` implementations preserve host memory safety, do not unwind across FFI, and honor `vm.is_cancelled()` / host time bounds.
   - Policy digests (`LLP 0013`) and `exact-grants` admission gates are authenticated by the host.
   - Strict isolated sandboxes install `HostEnv::sandboxed(...)` or an explicit `HostConsole` so no ambient stdout/wall-clock authority is exposed.
10. **Compiler Attribution (`T5(2)`):** While `ibex-bc::verify_function` enforces the `.ibc` capability ceiling with zero trust in `ibex-compile` (`T5(1)`), intra-bundle per-package attribution (`T5(2)`) trusts `ibex-compile` to invoke `PackagePolicy` accurately on resolved module graphs.
