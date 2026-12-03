# Harmonic Aristotle Code-Level Verification Archive

> **Scope & Honesty Framing (`LLP 0005.006`):**
> The artifacts archived in this directory are **pinned x86-64 release-binary code-level audits**
> produced by [Harmonic Aristotle](https://aristotle.harmonic.fun) against specific snapshots of
> compiled Rust/C artifacts (`ibex-value`, `ibex-aot`, `ibex-bc`). They are **point-in-time
> verification audits**, NOT continuously re-proved CI gates, and they rely on Aristotle's
> Rust/C-to-Lean separation-logic libraries (archived externally in the full run bundles) rather
> than `formal/IbexFormal/`.
>
> They complement — and do not replace — two continuously maintained layers:
> 1. **`formal/IbexFormal/`** — the independent Lean 4 semantic oracle (`0 sorry`, built via
>    `cd formal && lake build`) differentially tested against the live VM on every commit.
> 2. **`scripts/verify-async.sh`** — continuous off-gate assurance running `IBEX_GC_STRESS=1`,
>    `IBEX3_AOT_UBSAN=1`, deterministic `.ibc`/snapshot corpus fuzzing, and interpreter == AOT
>    `--step-fuel` differential checks.

## Audit Status Table

| Audit | Run ID | Target | Result | Follow-up Fixes in `ibex3` |
|---|---|---|---|---|
| [`ibex3-value-encoding`](./ibex-value/SUMMARY.md) | `720f76f6-389a-4711-9d87-002305e64d4c` | `crates/ibex-value/src/lib.rs` (x86-64 release) | **6/7 proved**, 1 refuted (`SmallValue(47)` non-canonical immediate) + 1 alignment finding (`HeapPtr32(1)`) | Fixed in `ac263e7` (`SmallValue::is_canonical`) and sealed by construction in `LLP 0005.006` (private `HeapPtr32(u32)` with release-checked `new`/`try_new`) |
| [`ibex3-aot-loop-fuel-v3`](./ibex-aot/SUMMARY.md) | `12ebe354-0237-4bf4-a9de-1843082c5edf` | `crates/ibex-aot` generated C loops (`u8sum`, `numeric`, `bitmix`) | **3/3 concrete partial-correctness & zero-UB proofs** + 2M randomized differential cases (0 mismatches, 0 UBSan reports) + 2 code-reading findings | Fixed in `6176486` (`budget > 0u` fast-path guard in `loop_opt.rs`, pointer-difference stack check in `emit_call`) |
| `ibex3-bc-verifier-v3` | `760412e1-69d7-4316-ad3c-6a3a94cd54ab` | `crates/ibex-bc/src/verify.rs` | **Running in Harmonic Aristotle cloud** | Will be archived under `formal/aristotle/ibex-bc/` upon completion |

## Directory Layout

- [`ibex-value/SUMMARY.md`](./ibex-value/SUMMARY.md) — Audit summary, proved properties, counterexample & alignment hardening resolution.
- [`ibex-value/Model.lean`](./ibex-value/Model.lean), [`ibex-value/Properties.lean`](./ibex-value/Properties.lean) — Public Lean specifications from the `ibex3-value-encoding` run.
- [`ibex-aot/SUMMARY.md`](./ibex-aot/SUMMARY.md) — Audit summary, proved loop contracts, 2M differential results, and findings fixed in `6176486`.
- [`ibex-aot/AotLoopModel.lean`](./ibex-aot/AotLoopModel.lean), [`GenU8Sum.lean`](./ibex-aot/GenU8Sum.lean), [`GenNumeric.lean`](./ibex-aot/GenNumeric.lean), [`GenBitmix.lean`](./ibex-aot/GenBitmix.lean) — Public Lean specifications from the `ibex3-aot-loop-fuel-v3` run.

Note: `formal/lakefile.toml` builds only `IbexFormal` and `ibex-isa-oracle` (`CoreIsaMain.lean`), so these archived Aristotle specs remain cleanly isolated from `cd formal && lake build`.
