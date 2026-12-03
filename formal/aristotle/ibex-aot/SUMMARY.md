# Aristotle Audit: `ibex3-aot-loop-fuel-v3`

- **Run ID:** `12ebe354-0237-4bf4-a9de-1843082c5edf` (internal run `48d4570e-48b0-43bc-9cc1-dcb6d18a893e`)
- **Pinned Base Commit:** `4aad5cc` (pre-`LLP 0005.006` liveness-filtered spills)
- **Artifact Audited:** Concrete C11 functions emitted by `crates/ibex-aot` (`loop_opt.rs` + `emit.rs`) compiled for x86-64
- **Public Specs Archived:** [`AotLoopModel.lean`](./AotLoopModel.lean), [`GenU8Sum.lean`](./GenU8Sum.lean), [`GenNumeric.lean`](./GenNumeric.lean), [`GenBitmix.lean`](./GenBitmix.lean)
- **Outcome:** **3 / 3 concrete partial-correctness & zero-UB machine-checked proofs** + **2,000,000 randomized differential cases** per loop (0 mismatches, 0 UBSan/float-cast-overflow reports) + **2 code findings** fixed in `6176486`.

## Proved Concrete Loop Contracts (3 / 3)

For each generated `ibex_aot_fn_0(vm, fp, out_ret)` below (pinned to `4aad5cc`), Aristotle proved **zero undefined behavior** across the chunked fast path, general unboxed loop, and generic per-instruction fallback (no signed integer overflow, no out-of-range `double -> int32_t` cast), and **exact partial-correctness equivalence** to step-by-step execution (`RunsTo` in [`AotLoopModel.lean`](./AotLoopModel.lean), 1 fuel unit per taken backedge) — matching IEEE-754 register bit patterns, exact `ibex_slow_budget` refill count, final `vm->fuel_budget_left`, normal `DISPATCH_OK` result, and `DISPATCH_BUDGET` OSR pause state (`fp->regs`, `vm->cur_ip`, `vm->fuel_budget_left == 0`):

1. **`Uint8Sum` ([`GenU8Sum.lean`](./GenU8Sum.lean)):** Chunked `Uint8Array` sum loop (`for (; i < lim; i++) acc += ta[i]`), under well-formed `Uint8` typed array and integer bounds `i0 < len`, `lim ≤ len`, `≤ INT32_MAX`.
2. **`PureNumeric` step-1 ([`GenNumeric.lean`](./GenNumeric.lean)):** Chunked `MulN`/`AddN`/`IncAndJLessN` numeric loop for numeric register inputs.
3. **`PureNumeric` step-2 + `BitAndI8N` ([`GenBitmix.lean`](./GenBitmix.lean)):** Step-2 numeric loop with `BitAndI8N` and the `js_to_i32` / `fmod` fallback for numeric register inputs.

*Scope & post-`LLP 0005.006` delta caveat:*
- Proofs hold per concrete generated C file pinned at `4aad5cc` under the runtime entry invariant `vm->fuel_budget_left >= 1` and standard C semantics for `memcpy`/`floor`/`fabs`/`trunc`/`fmod`. General all-program proofs over Rust string-formatted C emission remain open.
- In `LLP 0005.006`, `loop_opt.rs` and `emit.rs` replaced full-register `SPILL_ALL` at `DISPATCH_BUDGET` OSR pauses with liveness-filtered spills of `live_in(loop_top)` plus clearing dead `fp->regs` slots to `ETAG_UNDEFINED` (for precise GC root cleanliness). Consequently, dead register slots in `fp->regs` on OSR pause now hold `ETAG_UNDEFINED` rather than stale dead values; live register parity, fuel counts, and OSR resume equivalence are continuously verified by `scripts/verify-async.sh` (`aot_stepped_osr_pause_resume_exact_fuel`, `aot_step_fuel_zero_rejected_and_step_fuel_one_completes`, `aot_liveness_filtered_spills_shrink_and_preserve_parity`) under full Clang UBSan and `IBEX_GC_STRESS=1`.

## Differential & Sanitizer Validation

- Randomized differential harness (`repro/diff/harness.c` in run bundle) ran **2,000,000 cases** on each of four emitted C loops (`u8sum`, `numeric`, `numeric2`, `bitmix`) under Clang UBSan with `-fsanitize=float-cast-overflow`: **0 mismatches, 0 sanitizer reports**.

## Findings & Resolutions in `ibex3`

1. **Precondition fragility when entered with `vm->fuel_budget_left == 0`:**
   - Entering `Uint8Sum` with `budget == 0` could read `_dp[_i - 1u]` out of bounds on pause, and `PureNumeric` could spill `0.0` into write-only loop registers.
   - **Resolution (`6176486`):** Added explicit `budget > 0u` guards to both chunked fast paths (`crates/ibex-aot/src/loop_opt.rs`), falling back safely to the generic step-by-step path if `budget == 0`.
2. **Pointer-addition UB in `emit_call` stack check (`emit.rs`):**
   - `_nr + _nregs > vm->reg_stack_end` formed an out-of-bounds pointer past the end of the register stack when nearly full (UB per C11 §6.5.6p8).
   - **Resolution (`6176486`):** Replaced with well-defined pointer-difference check `(size_t)(vm->reg_stack_end - _nr) < (size_t)_nregs` (matching `emit_direct_call`).
