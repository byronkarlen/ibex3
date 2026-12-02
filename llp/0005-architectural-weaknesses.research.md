# LLP 0005: Structural Weaknesses and Post-MVP Architectural Hardening for ibex3

**Type:** Research
**Status:** Accepted
**Systems:** VM, Heap, Compiler, AOT, Bytecode, Seam, Tooling, Formal
**Author:** Charlie Cheever
**Date:** 2026-12-02
**Revised:** 2026-12-02 (Revised after three-seat blind panel review by Astra `gpt-6-astra max`, Fable `claude-fable-5-1 xhigh`, and Grok `grok-4.7 xhigh` — Muse `muse-wonder-full` unavailable; see `llp/reviews/0005-architectural-weaknesses.{astra,fable,grok}.md`. Corrected factual premises on `ExternalPayload` LOS and `WeakMap` ephemeron fixpoint already present in `crates/ibex-heap/src/gc.rs`; widened P1 to three-tier ownership + Exact3 Host Execution Contract; narrowed ISA generation to opcode/ABI tables only; split source-text desugaring removal from AOT optimization and cut frontend SSA rewrite; cut speculative incremental GC; split profiler/heapsnapshot from CDP stepping debugger; switched Intl direction to deterministic `icu4x` baked data over divergent OS backends; added binary text-size budget for selective AOT; integrated live Aristotle binary-level `ibex-value` proof results.)
**Related:** LLP 0000, LLP 0001, LLP 0002, LLP 0003, LLP 0004, LLP 0005.001, LLP 0005.002, LLP 0005.003, LLP 0005.004, LLP 0005.005, LLP 0005.006

## Context & Current Baseline

As of `fb0d2ff`, `ibex3` has cleared its initial MVP bar (`rules/RULES.md`, `rules/NOT-DOING.md`):

- **Performance & footprint:** Beats Hermes on **21/21** canonical benchmarks on Pixel 5 Android (`2.15×` geomean speed, `0.62×` geomean RSS, `0.80 MiB` vs `5.25 MiB` Hermes lean) and on x86-64; `ibex3-aot` sweeps Static Hermes (`shermes -O`) **21/21**, beats Bun/Bun-AOT on **9/21**, and beats Node V8 on **7/21**. Stripped `aarch64-apple-ios` net binary delta is **710 KiB** (`2.03×` smaller than Hermes lean).
- **Zero-copy seam:** `ibex-seam` moves 4,096 six-field rows in `0.067 ms` in / `0.043 ms` out on Apple Silicon (`0.177 ms` / `0.111 ms` on x86-64) with borrow-checked `&'a Vm` read views.
- **Correctness & diagnostics:** 42 of 52 audited correctness/safety issues closed on `main` (final 10 in flight in Lane F), `Error.prototype.stack` with `file:line:col` debug line tables landed (`fb0d2ff`), and `tests/conformance.mjs` (39/39), `tests/test262-core.mjs` (100/100 active in both interpreter and AOT), and `tests/real-libs.mjs` (5/5 in both interpreter and AOT) all pass.
- **Heap ground truth (`crates/ibex-heap/src/gc.rs`):** Stop-the-world generational collector with 2 MiB bump nursery (`Cheney` evacuation), two-semi-space compacting old-gen (`DEFAULT_MAX_HEAP_BYTES = 64 MiB`), non-moving >16 KiB `ExternalPayload` list swept at major GC and charged to the cap, and full transitive `WeakMap`/`WeakSet` ephemeron fixpoint marking in both minor and major GC.
- **Formal verification ground truth:** `formal/IbexFormal/` (`5,885` lines across 5 Lean 4 files, `0 sorry`) verifies core models + differential parity, AND Harmonic Aristotle just completed release-binary verification of `crates/ibex-value/src/lib.rs` (6 properties proved directly on the x86-64 release crate with no-panic/no-UB proofs; 1 non-canonical immediate slot edge case + 1 release-mode unaligned pointer assumption surfaced), with `ibex-bc` and `ibex-aot` verification in progress.

---

## Blind Panel Synthesis (Pass 1 — Astra, Fable, Grok)

All three panel seats independently converged on five foundational corrections to the initial 7-item draft:

1. **Missing elephant — Three-tier JS value ownership + Exact3 Host Execution Contract (Astra + Fable):** Scoping #1 only to transient builtin rooting misses both heap-owned native callback state (which caused `bound_callbacks` leaks) and persistent host handles + async execution lifecycle (who settles host Promises, fuel-charged microtask draining, turn/cancellation cleanup, `HostArena` / external buffer lifetimes across async turns). Meanwhile, all three seats rejected lifetime-branded `Root<'scope, T>` borrowing `&mut GcScope` because re-entrant `Vm::call_value` and nested allocations need `Copy` indexed handles; instead pair **`Handle` index newtypes + RAII scope truncation + `&'a Vm` / `&'a Heap` borrowed read views (replacing raw `ptr_to_raw` escapes) + debug GC-epoch assertions + C/AOT safepoint audit**.
2. **Narrow ISA generation to tables/ABI only — NO C fast-path template DSL (3/3 unanimous):** Generating shared C bodies for `dispatch.c` (`musttail` bytecode decoding) and `emit.rs` (constant-folded scalar locals with liveness spills) produces an undebuggable macro DSL and degrades AOT codegen. Generate **only** the declarative opcode enum, byte lengths, verifier operand shapes, decoder tables, and `dispatch_abi.h` constants into `OUT_DIR`; keep fast paths handwritten (sharing pure `IBEX_ALWAYS_INLINE` helpers in `dispatch_abi.h`), split `dispatch.c` cleanly into included handler groups, and lock parity via exhaustiveness + differential tests + an **independent** Lean semantic oracle. While touching the ISA, also lift the 65,536-atom and 256-register ceilings that real bundled apps will hit.
3. **Split Compiler Lowering from AOT Optimization — pull AST lowering forward, CUT frontend SSA rewrite (3/3 unanimous):** `lower_syntax`'s 7 `String -> String` reparse passes (`async_fn.rs`, `generator.rs`, `class_lower.rs`, `arguments_lower.rs`, `modules.rs`) are a real structural ceiling that destroys source spans (`Error.stack`, profiling) and multiplies edge-case bugs. Fix it by lowering directly from Oxc AST into existing `ir.rs` with original `Span`s intact — no new frontend SSA IR needed. Move any AOT optimization into `ibex-aot` over `.ibc` (`DecodedOp` CFG), governed by an explicit **shipping artifact & text-size budget** (`.ibc` default + selective AOT for hot loops/modules, never chasing V8 at the expense of iOS binary size).
4. **Cut speculative incremental major GC (3/3 unanimous + factual correction):** `ExternalPayload` (>16 KiB non-moving list) and transitive `WeakMap`/`WeakSet` ephemeron fixpoint marking already exist in `crates/ibex-heap/src/gc.rs`. Stop-the-world generational collection is a settled LLP 0001 decision (JS runs off UI thread at 64–256 MiB with large state behind `ibex-seam`). Adding a SATB write barrier + incremental old-gen would tax C/AOT hot paths, break Lean Target 3, and fight deterministic fuel/snapshots without a single measured pause violation. Replace with `WeakRef` + a deterministic GC pause-histogram harness with a numeric reopen trigger (`p99 > 8 ms` on real Exact3 heaps).
5. **Split Tooling, Intl, and Formal Verification to concrete, high-ROI slices (3/3 unanimous):**
   - **Tooling:** Ship opt-in read-only **fuel-safepoint Sampling CPU Profiler (`.cpuprofile`) + `.heapsnapshot` Retention Exporter** early; defer CDP trap-patching stepping debugger (immutable mmap'd `.ibc`, AOT frames, missing scope tables) to a later dedicated RFC if Exact3 demands it.
   - **Modules vs Intl:** Split capability-gated `import()` (pre-compiled `.ibc` chunks) + top-level `await` + `import.meta` (built on the Host Execution Contract + AST lowering) from `Intl`. For `Intl`, reject 3 divergent OS backends (breaks bit-identical cross-platform determinism from LLP 0001 §8 and the Node oracle); use opt-in pure-Rust **`icu4x` baked data** measured against the binary-size budget.
   - **Verification:** Fold ISA parity into `0005.002`, integrate Aristotle's release-binary proofs (`ibex-value`, `ibex-bc`, `ibex-aot`) and fix surfaced findings in `0005.006`, and keep heavy fuzzing/UBSan/proof jobs async (never on the 60s blocking gate).

---

## Synthesized Sub-LLP RFC Program (Priority Order)

Each surviving structural item is specified in its own sub-LLP RFC (each with implementer, date `2026-12-02`, and individual blind panel review before implementation):

| Priority | Sub-LLP RFC | Scope | Why This Order |
|---:|---|---|---|
| **P1** | **[LLP 0005.001](0005.001-gc-rooting-and-host-contract.rfc.md)** | **Three-Tier JS Value Ownership & Exact3 Host Execution Contract** (`Handle` + RAII scope + `&'a Vm` borrowed views + GC-epoch guard + heap-owned callbacks + persistent `HostRoot` + async Promise settlement / turn / cancellation / `HostArena` contract) | Foundation for every VM, module, and Exact3 host feature; eliminates use-after-move memory corruption and callback leaks |
| **P2** | **[LLP 0005.002](0005.002-single-source-isa-table.rfc.md)** | **Single-Source Declarative ISA Table & Encoding Ceilings** (`OUT_DIR`-generated opcode enum, byte lengths, verifier shapes, decoders, `dispatch_abi.h` constants; clean `dispatch.c` handler-group split; lifting 65k-atom / 256-reg limits; exhaustiveness + independent Lean parity check) | Locks opcode/ABI consistency before touching compiler lowering, AOT, or module bytecode |
| **P3** | **[LLP 0005.003](0005.003-ast-direct-es2024-lowering.rfc.md)** | **AST-Direct ES2024 Lowering (Eliminating Source-Text Reparsing)** (replace `lower_syntax` 7-pass text rewrites for `async`, generators, classes, private fields, `arguments`, modules with direct Oxc AST -> `ir.rs` lowering preserving original `Span`s) | Fixes the real compiler ceiling; makes `Error.prototype.stack` and profiler `file:line:col` exact across all ES2024 syntax |
| **P4** | **[LLP 0005.004](0005.004-profiler-and-heap-snapshot.rfc.md)** | **Opt-In `ibex-inspect`: Fuel-Safepoint CPU Profiler & `.heapsnapshot` Exporter** (`--features inspect`, zero release bytes; `.cpuprofile` + folded stacks at fuel boundaries in both interpreter and AOT; Chrome DevTools `.heapsnapshot` dominator/retention walk; CDP stepping debugger explicitly deferred) | High-leverage Exact3 dev/perf/leak observability with zero hot-path or binary-size cost |
| **P5** | **[LLP 0005.005](0005.005-modules-intl-and-gc-telemetry.rfc.md)** | **Capability-Gated Dynamic Modules, Deterministic `Intl` (`icu4x`), `WeakRef`, and GC Pause Telemetry** (pre-compiled `.ibc` `ModuleLoader` + `import()` + top-level `await` + `import.meta`; opt-in deterministic `icu4x` baked-data `Intl`; `WeakRef`; pause-histogram benchmark with numeric reopen gate) | Completes real-world Exact3 JS/TS app ergonomics without violating determinism or binary-size rules |
| **P6** | **[LLP 0005.006](0005.006-selective-aot-and-code-verification.rfc.md)** | **Selective AOT Text-Size Policy, Bytecode-Level Specialization & Release-Binary Formal Verification** (`.ibc`-default + selective AOT text-size budget; bytecode-level known-callee inlining, literal-template single-shape guards, short-lived allocation sinking; integrating Aristotle release-binary proofs + `ibex-value` canonical/alignment fixes + async fuzz/UBSan gates) | Closes performance/footprint discipline and model-to-code formal assurance |

---

## Explicitly Cut / Deferred (Not Building in This Program)

- **Lifetime-branded `Root<'scope, T>` borrowing `&mut GcScope`:** Incompatible with re-entrant `Vm::call_value`; replaced by `Handle` + RAII scope + `&'a Vm` borrowed read views in `0005.001`.
- **Generated C fast-path templates (`dispatch.c` / `emit.rs` macro DSL):** Hurts debuggability and defeats AOT constant folding; replaced by narrow table generation + handwritten fast paths in `0005.002`.
- **Frontend typed SSA IR rewrite in `ibex-compile`:** Unnecessary for eliminating text desugaring or for bytecode-level AOT passes; cut in favor of `0005.003` + `0005.006`.
- **Incremental / concurrent SATB major GC:** Unmeasured for Exact3, taxes C/AOT write barriers, breaks Lean Target 3 and deterministic snapshots; gated behind `0005.005` pause telemetry (`p99 > 8 ms` trigger).
- **OS-divergent `Intl` backends (Foundation / Android JNI / system ICU):** Breaks cross-platform determinism (LLP 0001 §8); replaced by opt-in deterministic `icu4x` baked data in `0005.005`.
- **Full CDP stepping/trap-patching debugger:** Deferred until Exact3 has a concrete live-breakpoint workflow and debug scope tables.
