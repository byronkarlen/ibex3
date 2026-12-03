# Aristotle Audit: `ibex3-aot-loop-fuel-v3`

- **Run ID:** `12ebe354-0237-4bf4-a9de-1843082c5edf` (internal run `48d4570e-48b0-43bc-9cc1-dcb6d18a893e`)
- **Artifact Audited:** Concrete C11 functions emitted by `crates/ibex-aot` (`loop_opt.rs` + `emit.rs`) compiled for x86-64
- **Public Specs Archived:** [`AotLoopModel.lean`](./AotLoopModel.lean), [`GenU8Sum.lean`](./GenU8Sum.lean), [`GenNumeric.lean`](./GenNumeric.lean), [`GenBitmix.lean`](./GenBitmix.lean)
- **Outcome:** **3 / 3 concrete partial-correctness & zero-UB machine-checked proofs** + **2,000,000 randomized differential cases** per loop (0 mismatches, 0 UBSan/float-cast-overflow reports) + **2 code findings** fixed in `6176486`.

## Proved Concrete Loop Contracts (3 / 3)

For each generated `ibex_aot_fn_0(vm, fp, out_ret)` below, Aristotle proved **zero undefined behavior** across the chunked fast path, general unboxed loop, and generic per-instruction fallback (no signed integer overflow, no out-of-range `double -> int32_t` cast), and **exact partial-correctness equivalence** to step-by-step execution (`RunsTo` in [`AotLoopModel.lean`](./AotLoopModel.lean), 1 fuel unit per taken backedge) — matching IEEE-754 register bit patterns, exact `ibex_slow_budget` refill count, final `vm->fuel_budget_left`, normal `DISPATCH_OK` result, and `DISPATCH_BUDGET` OSR pause state (`fp->regs`, `vm->cur_ip`, `vm->fuel_budget_left == 0`):

1. **`Uint8Sum` ([`GenU8Sum.lean`](./GenU8Sum.lean)):** Chunked `Uint8Array` sum loop (`for (; i < lim; i++) acc += ta[i]`), under well-formed `Uint8` typed array and integer bounds `i0 < len`, `lim ≤ len`, `≤ INT32_MAX`.
2. **`PureNumeric` step-1 ([`GenNumeric.lean`](./GenNumeric.lean)):** Chunked `MulN`/`AddN`/`IncAndJLessN` numeric loop for numeric register inputs.
3. **`PureNumeric` step-2 + `BitAndI8N` ([`GenBitmix.lean`](./GenBitmix.lean)):** Step-2 numeric loop with `BitAndI8N` and the `js_to_i32` / `fmod` fallback for numeric register inputs.

*Scope caveat:* Proofs hold per concrete generated C file under the runtime entry invariant `vm->fuel_budget_left >= 1` and standard C semantics for `memcpy`/`floor`/`fabs`/`trunc`/`fmod`. General all-program proofs over Rust string-formatted C emission remain open.

## Differential & Sanitizer Validation

- Randomized differential harness (`repro/diff/harness.c` in run bundle) ran **2,000,000 cases** on each of four emitted C loops (`u8sum`, `numeric`, `numeric2`, `bitmix`) under Clang UBSan with `-fsanitize=float-cast-overflow`: **0 mismatches, 0 sanitizer reports**.

## Findings & Resolutions in `ibex3`

1. **Precondition fragility when entered with `vm->fuel_budget_left == 0`:**
   - Entering `Uint8Sum` with `budget == 0` could read `_dp[_i - 1u]` out of bounds on pause, and `PureNumeric` could spill `0.0` into write-only loop registers.
   - **Resolution (`6176486`):** Added explicit `budget > 0u` guards to both chunked fast paths (`crates/ibex-aot/src/loop_opt.rs` lines 271 and 354), falling back safely to the generic step-by-step path if `budget == 0`.
2. **Pointer-addition UB in `emit_call` stack check (`emit.rs`):**
   - `_nr + _nregs > vm->reg_stack_end` formed an out-of-bounds pointer past the end of the register stack when nearly full (UB per C11 §6.5.6p8).
   - **Resolution (`6176486`):** Replaced with well-defined pointer-difference check `(size_t)(vm->reg_stack_end - _nr) < (size_t)_nregs` (matching `emit_direct_call`).
