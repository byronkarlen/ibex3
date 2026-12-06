# Panel Brainstorm — LLP 0016 (fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model fable --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel brainstorm (`skills/panel/SKILL.md`, HEAD `162063e`)

---

**Grounding:** I read `rules/`, the `ibex-agent` replay/sandbox/tools surfaces, `ibex-compile` module headers, and the `ibex-inspect` profiler. I did not read `dispatch.c`, so anything needing instruction-level hooks is unverified.

## 1. New ideas

**N1. Quiescence audit: a zero-annotation oracle for hung and leaked async work.**
- **Gap:** an `await` that never resolves fails silently in Node (the process exits or the request hangs), and nobody writes an assertion for it.
- **Mechanism:** `TurnDriver` owns virtual time, and `checkpoint()` already refuses with `NotQuiescent`. Once no timer, microtask or pending cap settle remains, every still-suspended async frame is provably deadlocked. Report its resume pc as `file:line:col`, plus unhandled rejections, live intervals, and heap growth across N identical turns. It is a walk at turn end, so dispatch is untouched.
- **Flaw:** intentionally long-lived subscriptions need an allowlist, which is where noise enters.

**N2. Fuel-exact cost contracts: perf regression tests with zero noise.**
- **Gap:** wall-clock perf tests flake, so nobody writes them and accidental O(n²) ships.
- **Mechanism:** fuel is deterministic, and `Profiler::fuel_stacks` and `write_folded_fuel` already exist. Add a `fuel ≤ N` assertion, a per-function fuel diff between two builds, and a curve fit over n = 10/100/1000 to flag complexity-class changes.
- **Flaw:** fuel is not time (builtins, GC, IC misses, AOT tier). Baselines break whenever fuel accounting or the ISA changes, so they must be keyed to the VM version.

**N3. Crash-at-every-effect resume checker.**
- **Gap:** retry safety (double charge, double send) goes untested because it needs a crash harness.
- **Mechanism:** a turn with k cap calls has k+1 crash points, so enumerate rather than sample. Kill after each `CapInvoke`, `rollback()`, re-run, and compare effect ledgers. `EffectClass` is the oracle: a repeated `Effect` call is a bug, a repeated `Idempotent` call with identical args is fine.
- **Flaw:** it only matters where the host actually resumes turns. The ledger proves a call was reissued, not what the real service does with it.

**N4. Boundary shape truth (checked builds).**
- **Gap:** TS types are erased, so `as T` on a cap result or parsed JSON is a lie that surfaces 40 frames later.
- **Mechanism:** the single Oxc parse still holds the annotations, and `ContractShape` in `ibex-seam` is the target vocabulary. A `--checked` compile emits validation only at cap-return and seam ingress; release `.ibc` contains none of it. The dynamic half records observed shapes at those sites across the corpus and reports drift from the declared type.
- **Flaw:** `ibex-compile` strips types and has no checker. Generics, conditional types and mapped types need tsc. Restrict it to types that lower to `ContractShape`, or it becomes a second type system.

**N5. Calendar perturbation with dependence attribution.**
- **Gap:** month-end, leap-day and timezone bugs pass on the day the test was written.
- **Mechanism:** `ReplayBundle` carries `initial_now_ms` and `tz_offset_minutes`. Re-run tests under about 30 adversarial clocks and diff the outcomes. Every `ClockRead` is journaled, so the report can name the read that first diverged.
- **Flaw:** a fixed `tz_offset_minutes` cannot express a DST transition at all, as far as the bundle shows. Tests that legitimately format dates will diff, so this must be opt-in per test.

**N6. Semantic change set: per-function normalized `.ibc` hashes.**
- **Gap:** in an agent's 600-line "refactor", nobody can tell which functions changed behavior.
- **Mechanism:** hash each function's bytecode with debug info stripped and registers and constants canonicalized. An identical hash means unchanged, with no tests needed. The changed set drives test selection and review focus, and scopes S2 and S3.
- **Flaw:** it is sound but incomplete. `facts.rs` carries cross-function inlining facts, so a callee edit ripples into callers. I have not verified that compile output is stable under unrelated edits.

**N7. Proof-of-execution receipts.**
- **Gap:** agents claim "tests pass" with no evidence.
- **Mechanism:** the runner emits `{source_sha256, .ibc hash, per-test journal digest, changed-function coverage, fuel}`, and anyone can re-verify by replay in milliseconds.
- **Flaw:** it is apparatus, and RULES says agents add none. It proves tests ran, not that they were the right tests. It is worth having only as a free by-product of the runner.

## 2. Critique of the seeds

- **S1 (DST):** right substrate, wrong default.
  - The boundary is small, so enumerate promise-settle orders and response arms (ok, error, empty, timeout, taken from the tool schema that `emit_dts` already renders) on a fork tree before sampling randomly.
  - OOM and fuel faults test the VM, not user code; drop them from the developer-facing surface.
  - Without oracles, DST only finds crashes. It needs N1 and N3.
- **S2 (shadow replay):** `ReplayBundle` is a linear, seq-numbered journal bound to `source_sha256`. New code diverges at the first changed cap call, and everything after is noise. It needs a content-matched responder (match on tool and args, not seq) and an explicit divergence policy. `--diff-node` is engine conformance, which is Test262's job; cut it.
- **S3 (PBT + mutation):** build the PBT half, with generators derived from `ContractShape`. Defer mutation testing: equivalent mutants and bytecode-to-source attribution are noise. If it is ever built, scope it to N6's changed set.
- **S4 (SMT contracts):** trap. There is no type checker, float64 semantics are slow in SMT, aliasing and getters break purity, and the "pure subset" becomes a second language to maintain. Keep `requires/ensures` as runtime assertions that feed PBT, with no solver.
- **S5 (manifest diffs + taint):** split it. Manifest diffs are static and cheap on top of `CapManifest`; build them. Value-level taint is a trap: today's taint is one monotonic `u64` per turn, and per-value labels mean changing the value representation or adding a shadow heap, which is hot-path cost. Turn-level taint saturates after the first secret read.
- **S6 (capture and time travel):** capture-to-regression is the best seed, with one hole. With `record_tainted_outputs: false`, tainted values are redacted, so code that branches on a redacted value replays differently. It needs consistent pseudonymization, not redaction. The scrubbing UI is a product, not a VM feature. Rollback plus re-run to fuel N via `StopAtFuel` gives reverse-step without a recorder.

## 3. Ranking

**Build now:**
1. **Journal responder, then S6 capture-to-regression and S2 narrowed to effect-trace diffs.** One build; the highest signal per line, and mostly present already.
2. **N1 and N3, the free oracles.** They need zero developer annotation and catch bugs no JS tooling catches.
3. **N2 fuel contracts.** Nearly free given the profiler, and no other JS runtime can offer it.
4. **S1 as systematic boundary enumeration, plus the PBT half of S3.** Only after item 2, because exploration without oracles is a crash-finder.
5. **N4, `ContractShape`-lowerable subset only.** The seam is ibex3's actual differentiator; a types-lie detector at exactly that boundary is on-mission.

**Second tier (cheap, do opportunistically):** N6, S5 manifest diffs, N5, and N7 as runner output.

**Traps or premature:** S4's solver, S5's value-level taint, bytecode mutation testing, `--diff-node`, and the time-travel UI. One more beyond the seeds: Daikon-style invariant mining from `ShapeTable` sketches, which is noisy and which agents will rubber-stamp.

## 4. Shared foundation

Every winner is the same object: **a run = (`.ibc` hash, template, journal, oracle set)**. Each feature is either a journal perturbation or an oracle.

| Feature | Perturbation |
|---|---|
| S1 | settle order, response arms |
| N5 | clock, timezone |
| N3 | truncate and resume |
| S2 | swap the code under a fixed journal |
| S6 | the journal comes from production |

N1, N2, N3's ledger comparison and N4 are oracles.

That gives three pieces to build once:

1. **Journal responder.** A content-addressed event match with a declared divergence policy (`strict`, `match-by-args`, `synthesize-from-schema`). Strict seq replay is today's special case.
2. **Oracle trait.** `check(&RunOutcome) -> Vec<Finding>`, with every finding carrying `file:line:col` and a minimal journal. The first implementations are the quiescence audit, effect ledger, fuel budget and boundary shape.
3. **Per-function side tables.** Keyed by normalized function hash plus pc, joining fuel, coverage, the replay corpus and diffs. They are fed through the existing `ProfilerSink` attach point, so nothing links into default `ibex-vm`.

Three cautions:

- **Coverage is the one piece that could touch dispatch.** If edge coverage is wanted for guided exploration, make it an instrumented `.ibc` build variant, not a runtime hook. Function-level coverage from fuel stacks is enough to start.
- **The working set is at 12 of 15.** Five sub-RFCs breaks `caps`. Write one RFC with three sections (responder, oracles, side tables), each with an implementer and a date.
- **Do not build a test framework.** No assertion library, watch mode or reporter zoo; that walks into the Node/Bun fence in NOT-DOING. Ship a library API in `ibex-agent` or a leaf crate, plus one thin `ibex-cli` subcommand.
