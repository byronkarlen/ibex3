# Panel Review — LLP 0015 (fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model fable --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

**Verdict:** the scope instinct is right (prove safety and containment, leave JS semantics to Test262), but I would not accept the RFC as written. Two load-bearing claims fail against the repo, and the cost model covers only one of the five theorems. This was a read-only review; I ran no builds or benchmarks. The RFC's LOC and `unsafe` counts check out.

## Fundamental issues

### 1. `NoGc`/`GcRef` does not make safe built-ins memory-safe

- **Issue:** the hazard is a `Copy` `Value` or `HeapPtr32` held across a collection, not a held `GcRef`.
  - `Value(pub u64)` has a public field (`crates/ibex-value/src/lib.rs:112`).
  - `HeapPtr32::new` is a safe constructor that checks only alignment (`lib.rs:52`).
  - Natives receive raw values: `fn(&mut Vm, Value, &[Value], u16)` (`crates/ibex-vm/src/builtins.rs:24`).
  - A `#![forbid(unsafe_code)]` built-in can keep a `Value` across an allocating call and hand it back to the safe accessor.
  - A `CellKind` check at a stale offset reads whatever now sits in the reused nursery, including guest-controlled string or double bytes.
- **Why fundamental:** "Rust soundness covers 45K LOC" only holds if the kernel API is sound for every sequence of safe calls. The whole T1 scale argument and Phase 0 rest on that.
- **Precedent:** all three reviews of LLP 0005.001 raised this ("`Value` stays `Copy`, so a local can still cross a collection", `llp/reviews/0005.001-gc-rooting-and-host-contract.grok.md:5`). That LLP's revision note records the cell-view design as replaced by debug-only poisoning. 0014 reintroduces it without saying what changed.
- **Instead:** choose the soundness mechanism explicitly and price it. The options are lifetime-branded values with pointer-carrying constructors made kernel-private, handle-only natives, or validated dereference. None is both zero-cost and a small refactor. Pilot one on two files (`json.rs`, `array_generic.rs`) before committing to Pillar A.

### 2. There is no binary-level foothold, and whole-binary T1 does not compose

- **Issue:** the archived Aristotle statements are not about machine code.
  - `formal/aristotle/ibex-value/Properties.lean:48` quantifies over `Mir.Fn.«ibex_value::Value::…»` under `MiniRust.SepLogic`, which is MIR, before LLVM.
  - The AOT files import `C2lean.Public` and assume `LibCSpecs` (`formal/aristotle/ibex-aot/GenU8Sum.lean:4`), which is C source.
  - The repo holds statements only. They import `Mathlib`, `Spec.Rust` and `SepLogic.Public`, which `formal/lakefile.toml` does not build, so nothing is re-checkable locally.
  - I found no `lake` or Lean invocation in `scripts/verify-async.sh`.
- **Why fundamental:** §2 names model-vs-binary as trust gap #1, then recreates it at the composition seam.
  - The release profile is fat LTO with one codegen unit, plus PGO (`Cargo.toml:27`), so kernel accessors inline into the built-ins and no separate "microkernel binary" exists.
  - T1 for the whole binary then needs Rust type soundness and rustc/LLVM correctness for about 85% of the code. Neither is a Lean theorem, so "zero custom axioms" cannot be met.
  - `dispatch.c` uses labels-as-values (`dispatch.c:19`, `&&L_bad` in `build.rs`). As far as I know CompCert and CN do not accept that, so that alternative needs Fork 2(C).
- **Instead:** state T1 at source level (MIR plus C), with rustc, Clang, LLVM and `core`/`alloc` listed in `TCB.md`. First deliverable: the three existing audits re-proved at HEAD, vendored and passing `lake build`. Keep binary-level proof as a spike on one leaf with a kill criterion.

### 3. T2 and T3 are whole-VM properties; the split does not shrink them

- **Issue:** the "~8K LOC + 500 lines of statements" cost applies to T1 only.
  - `charge_aux` appears only in `ibex-heap`, `symbol.rs`, `vm.rs`, `string.rs` and `shape.rs`, while `ibex-vm/src` has about 480 Rust-side allocation sites (`Vec`, `String`, `format!`).
  - Fuel permits bounded nested overdraw (`crates/ibex-vm/src/fuel.rs:159`), so "halts within configured fuel" is not the current invariant.
  - With `panic = "abort"`, any kernel `assert!` or allocation failure reachable from guest bytes kills the host process. The theorems do not say whether that is allowed.
  - Every escape listed in §2.3 lived outside the proposed kernel.
- **Why fundamental:** termination, byte caps and non-interference quantify over every loop, allocation and recursion in the built-ins. The RFC prices five theorems at the cost of one.
- **Instead:** restate T2 and T3 as kernel-mechanism theorems.
  - **Memory:** all built-in allocation goes through a kernel-charged allocator.
  - **Time:** return to host within fuel plus the overdraw cap.
  - **Capabilities:** host callbacks are reachable only through a live `CapTable` entry.
  - **Everything else:** frozen primordials, web-core and reset non-interference stay under test, fuzz and audit until sized.

### 4. This is a multi-year program written as one binding spec

- **Issue:** the phases have no dates or cost, and nothing comes off the doing-list.
  - §5 claims consistency with `NOT-DOING.md`, yet Phase 0 is a 45K LOC safe-Rust rewrite against "no safe-Rust-only dogma".
  - The proof producer is a hosted third-party prover whose outputs for this repo currently live outside it.
  - `TCB.md` concedes that adversarial multi-tenant hosts still need process isolation, which undercuts the microVM motivation.
- **Why fundamental:** the rules say a spec needs an implementer and a date, and only implemented specs bind. From memory, seL4 took roughly 20 person-years for about 9K LOC of C; this proposes more with one implementer.
- **Instead:** split it into three documents.
  - A dated LLP for Phase 1 only, measuring proof-repair cost per kernel change.
  - A pilot LLP for the issue 1 mechanism.
  - A `.research.md` for the rest, binding nothing until the first two return data.

### 5. T4 puts proof search in the app build path

- **Issue:** the existing AOT work is three bespoke proofs of concrete loops. Its own summary says general proofs over the string-formatted C emission "remain open".
- **Why fundamental:** a per-compilation certificate needs either a deterministic validator that does not exist, or a networked nondeterministic prover on every `ibex3c --aot-select` build. The second contradicts the offline-verification promise.
- **Instead:** declare the verified configuration interpreter-only. AOT output is in the TCB when enabled, covered by the existing differential and UBSan checks.

## Forks

| Fork | Choice | Confidence |
|---|---|---|
| 1. Scope | Safety and containment only, no functional-semantics proofs. Narrow further to T1 plus mechanism-level T2/T3; defer T4 and T5. | 0.85 |
| 2. Architecture | (A), keeping `dispatch.c`. Conditional on the issue 1 pilot; I put the `NoGc` design as specified at about 0.25 of surviving it. | 0.70 |
| 3. Toolchain | (A) hybrid Lean 4, at source level, only if the Rust/C-to-Lean libraries and proofs can be vendored and checked offline. Otherwise (B) Verus for `ibex-heap`. | 0.55 |
| 4. Release gate | Continuous Tier 1 plus periodic pinned audits. Gate releases on reporting which theorems are stale, not on re-proving. | 0.85 |
| 5. Perf budget | Strict ≤2% on all 21 workloads. If a file cannot meet it, it keeps its `unsafe` and counts as kernel; shrink coverage, not the bar. | 0.75 |
