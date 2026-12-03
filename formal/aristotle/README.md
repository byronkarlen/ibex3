# Harmonic Aristotle Code-Level Verification Archive

> **Scope & Honesty Framing (`LLP 0005.006`):**
> The artifacts archived in this directory are **pinned x86-64 release-binary code-level audits**
> produced by [Harmonic Aristotle](https://aristotle.harmonic.fun) against compiled Rust/C artifacts
> pinned to base commit **`4aad5cc`** (`ibex-value`, `ibex-aot`). They are **point-in-time
> verification audits**, NOT continuously re-proved CI gates, and they rely on Aristotle's
> Rust/C-to-Lean separation-logic libraries (archived externally in the full run bundles) rather
> than `formal/IbexFormal/`.
>
> Subsequent `LLP 0005.006` changes (sealed `HeapPtr32`, C `pack_sv_noalloc` alignment guard, and
> liveness-filtered safepoint spills with dead-slot clearing in `emit.rs`/`loop_opt.rs`) evolved
> the live implementation beyond the pinned `4aad5cc` binaries; see each `SUMMARY.md` for exact
> delta notes.
>
> These audits complement — and do not replace — two continuously maintained layers:
> 1. **`formal/IbexFormal/`** — the independent Lean 4 semantic oracle (`0 sorry`, built via
>    `cd formal && lake build`) differentially tested against the live VM on every commit.
> 2. **`scripts/verify-async.sh`** — continuous off-gate assurance running `IBEX_GC_STRESS=1`
>    (interpreter and AOT), `IBEX3_AOT_UBSAN=1`, deterministic `.ibc`/snapshot corpus fuzzing,
>    and interpreter == AOT `--step-fuel` differential checks.

## Completed Pinned Audits (Pinned to `4aad5cc`)

| Audit | Run ID | Target (pinned `4aad5cc`) | Result | Follow-up Hardening in `ibex3` |
|---|---|---|---|---|
| [`ibex3-value-encoding`](./ibex-value/SUMMARY.md) | `720f76f6-389a-4711-9d87-002305e64d4c` | `crates/ibex-value/src/lib.rs` (x86-64 release) | **6/7 proved**, 1 refuted (`SmallValue(47)` non-canonical immediate) + 1 alignment finding (`HeapPtr32(1)`) | Fixed in `ac263e7` (`SmallValue::is_canonical`), then sealed in `LLP 0005.006` across both Rust (`HeapPtr32(u32)` private with release-checked `new`/`try_new`), C (`dispatch_abi.h::pack_sv_noalloc` explicit alignment check), and `ibex-heap/src/gc.rs` (forwarding/snapshot alignment checks) |
| [`ibex3-aot-loop-fuel-v3`](./ibex-aot/SUMMARY.md) | `12ebe354-0237-4bf4-a9de-1843082c5edf` | `crates/ibex-aot` generated C loops (`u8sum`, `numeric`, `bitmix`) | **3/3 concrete partial-correctness & zero-UB proofs** + 2M randomized differential cases (0 mismatches, 0 UBSan reports) + 2 code-reading findings | Fixed in `6176486` (`budget > 0u` fast-path guard in `loop_opt.rs`, pointer-difference stack check in `emit_call`). Note: `LLP 0005.006` updated OSR pauses to liveness-filtered spills + dead-slot clearing (`ETAG_UNDEFINED`), changing the pause postcondition relative to this pinned run |
| [`ibex3-bc-verifier-v3`](./ibex-bc/SUMMARY.md) | `760412e1-69d7-4316-ad3c-6a3a94cd54ab` | `crates/ibex-bc/src/{verify.rs,format.rs,opcode.rs}` (x86-64 release) | **6/6 core safety properties PROVED**, **3 counterexamples REFUTED** (`code_within_code_section`, `exception_handler_try_end_boundary`, `name_str_in_bounds`) | All 3 counterexamples fixed & regression-tested on `main` in commit `9887d51`; Aristotle's note on `SetClosureUpval` upvalue bounds is enforced by Pass 4 `verify_heap_operands` on `main` |

## Directory Layout

- [`ibex-value/SUMMARY.md`](./ibex-value/SUMMARY.md) — Audit summary, proved properties, counterexample & Rust+C alignment hardening resolution.
- [`ibex-value/Model.lean`](./ibex-value/Model.lean), [`ibex-value/Properties.lean`](./ibex-value/Properties.lean) — Public Lean specifications from the `ibex3-value-encoding` run.
- [`ibex-aot/SUMMARY.md`](./ibex-aot/SUMMARY.md) — Audit summary, proved loop contracts, 2M differential results, findings fixed in `6176486`, and `LLP 0005.006` postcondition delta note.
- [`ibex-aot/AotLoopModel.lean`](./ibex-aot/AotLoopModel.lean), [`GenU8Sum.lean`](./ibex-aot/GenU8Sum.lean), [`GenNumeric.lean`](./ibex-aot/GenNumeric.lean), [`GenBitmix.lean`](./ibex-aot/GenBitmix.lean) — Public Lean specifications from the `ibex3-aot-loop-fuel-v3` run.
- [`ibex-bc/SUMMARY.md`](./ibex-bc/SUMMARY.md) — Audit summary, 6 proved bytecode verifier properties, and resolution of all 3 counterexamples in `9887d51`.

Note: `formal/lakefile.toml` builds only `IbexFormal` and `ibex-isa-oracle` (`CoreIsaMain.lean`), so these archived Aristotle specs remain cleanly isolated from `cd formal && lake build`.
