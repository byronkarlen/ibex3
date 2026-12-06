# Panel Brainstorm — LLP 0016 (neon)

- **Family:** neon
- **Provider / Runtime:** Gemini / Neon (`agy --model gemini-4-neon-xhigh --effort xhigh --mode plan --sandbox --dangerously-skip-permissions`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel brainstorm (`skills/panel/SKILL.md`, HEAD `162063e`)

---

## 1. Seven Additional Ideas Beyond S1–S6

### N1. Boundary-Compiled TS & Seam Schema Guards (`--check-boundaries`)
- **Hook:** Compile existing TypeScript annotations and Exact3 seam schemas directly into opt-in dev/test `.ibc` runtime guards—catching unsound `as` casts, malformed JSON, and JS↔Rust/Native drift at the exact boundary.
- **Confidence gap:** TypeScript erases types at build time; `JSON.parse(x) as User`, `!` assertions, dynamic tool outputs, and `ibex-seam` / Swift / Kotlin payloads silently inject `undefined`/`NaN` that explode frames later. Maintaining parallel Zod schemas duplicates definitions and drifts.
- **ibex3 mechanism:** [ts.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-compile/src/ts.rs) already parses full TS ASTs in Oxc before erasing wrappers (`unwrap_ts`). Under an opt-in `ibex-compile` flag (0 bytes in prod `.ibc` and `dispatch.c`), lower first-order structural types (primitives, unions, arrays, records) at module exports, `TSAsExpression`/`TSNonNullExpression`, and `ToolMeta`/`ContractShape`/`NativeModuleSchema` boundaries into ordinary `.ibc` checks—using O(1) `ShapeId` fast-paths for [RegisteredRecordShape](file:///Users/ccheever/projects/ibex3/crates/ibex-seam/src/lib.rs#L90-L94) and compile-time structural checking against [ContractShape](file:///Users/ccheever/projects/ibex3/crates/ibex-seam/src/lib.rs#L64-L72) and [NativeModuleSchema](file:///Users/ccheever/projects/ibex3/crates/ibex-native-abi/src/schema.rs#L119-L127).
- **Biggest flaw:** Supporting full TS (conditional/mapped types, cross-file inference) means reimplementing `tsc`. Must strictly scope to concrete first-order types and emit explicit "unchecked complex type" diagnostics rather than pretending soundness.

### N2. Silent JS Footgun & `NaN`-Birth Trap Mode (`--paranoid`)
- **Hook:** An opt-in dev compile mode for `AppAuthored` modules that traps JS's silent data-corruption hazards at the exact `file:line:col` where corruption is born.
- **Confidence gap:** Passing unit tests and `tsc` still miss classic silent JS failures: arithmetic producing unexpected `NaN`, unawaited `Promise` in `if (p)` (always truthy), comparator-less `[10, 2].sort()`, `> 2^53` integer precision loss, `Invalid Date`, and typo/missing-key reads on closed record objects. Static linters miss dynamic values; V8/Node cannot trap `NaN` birth.
- **ibex3 mechanism:** Reuse [AdmitPolicy](file:///Users/ccheever/projects/ibex3/crates/ibex-compile/src/admit.rs#L19-L23)'s `ModuleOrigin::AppAuthored` split so `node_modules` stays untouched. Under `--paranoid`, `ibex-compile` wraps arithmetic, boolean branches, `.sort()`, and closed-shape property reads with opt-in dev-mode checks inspecting `Value` tags (`is_nan`, `is_promise`, `ShapeTable` misses)—0 branches in `dispatch.c` and 0 bytes in release `.ibc`.
- **Biggest flaw:** High false-positive risk on idiomatic JS (`if (obj.optionalField)` or intentional `NaN` parsing) if defaults are too aggressive; requires crisp, narrow rules (e.g., `NaN` created from non-`NaN` operands, `Promise` in `JumpIfTruthy`, missing keys only on `RegisteredRecordShape`/sealed literals).

### N3. Deterministic Asymptotic Complexity & Shape-Stability Oracle
- **Hook:** Prove $O(n)$ vs. accidental $O(n^2)$, ReDoS, or megamorphic shape decay in milliseconds with zero wall-clock jitter.
- **Confidence gap:** Tests pass at $N=10$ then freeze mobile devices at $N=5{,}000$. Wall-clock complexity tests on V8/Hermes are unusable in CI due to JIT tier-up cliffs, OS jitter, and non-deterministic GC.
- **ibex3 mechanism:** Combine platform-identical [fuel_spent](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/fuel.rs#L23-L25) (covering back-edges, calls, allocations, RegExp steps), GC allocation counters, [SHAPE_FLAG_DICT](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/shape.rs#L53) transitions, and ~33 µs `RealmTemplate` resets in an opt-in leaf crate. Run a workload across geometric $N \in \{16, 32, \dots, 512\}$, fit scaling exponents, and diff [Profiler](file:///Users/ccheever/projects/ibex3/crates/ibex-inspect/src/profiler.rs#L102-L120) `.folded` fuel flamegraphs between $N$ and $4N$ to blame the exact `file:line:col` loop or RegExp causing super-linear growth.
- **Biggest flaw:** Small-$N$ curve fitting can misclassify amortized hash growth or fixed setup costs unless baseline setup is isolated via `Checkpoint` and tolerances only flag clear class jumps (e.g., $> n^{1.5}$ when $O(n \log n)$ asserted).

### N4. GC-Exact Quiescent Leak, Handle & Retainer-Path Assertions
- **Hook:** Microsecond post-turn assertions proving zero leaked heap objects, `ExternalPayload`s, native handles, unresolved `Promise`s, or orphan timers—printing exact shortest GC retainer chains on failure.
- **Confidence gap:** Mobile apps and long-lived agent sessions die from silent retention (forgotten listeners, closures pinning Contract rows, leaked native handles, dangling promises). Node/V8 lacks fast synchronous compacting GC and exact retainer diffs in unit tests.
- **ibex3 mechanism:** After warmup + $k$ repeated calls, run `collect_major()` and diff [Vm::visit_heap_graph](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/inspect_hooks.rs#L6-L7) (`ShapeTable`-labeled edges + `ExternalPayload`), [HandleTable](file:///Users/ccheever/projects/ibex3/crates/ibex-seam/src/handle.rs) live native handles, pending `PromiseCell`s, and [TurnDriver](file:///Users/ccheever/projects/ibex3/crates/ibex-agent/src/driver.rs#L40-L47) timers against the pre-run baseline. Emits shortest retainer path (`globalThis.cache -> Map -> Closure(onRow) -> Array(4096)`). Zero hot-path cost.
- **Biggest flaw:** Legitimate bounded caches look like leaks unless comparing steady-state growth ($k$ vs. $2k$) or allowing declared cache roots; lacks allocation-site line numbers without a dev-only alloc table.

### N5. Schema-Driven Coverage-Guided `.ibc` Exploration (`ibex-explore`)
- **Hook:** Zero-boilerplate fuzzing that synthesizes typed inputs from Oxc TS types, `ContractShape`, and `ToolMeta` schemas, using `.ibc` edge/CmpLog coverage at 30k resets/s to uncover crashes and exact untested branches.
- **Confidence gap:** Hand-written PBT generators (S3) rarely get written; random fuzzers stall on magic checks (`status === "PAID"`). Both humans and AI agents write happy-path tests and miss edge branches.
- **ibex3 mechanism:** An opt-in `ibex-compile` instrumentation flag (or `.ibc` rewriter) emits edge-hit counters + comparison dictionaries into dev `.ibc` (0 bytes in prod). A leaf harness reads exported TS parameter types / `ContractShape` / `ToolMeta` JSON Schemas, drives 30k/s `RealmTemplate` executions, shrinks any throw/`OutOfFuel`/N1 violation to a minimal `ReplayBundle`, and reports exact uncovered TS source branches.
- **Biggest flaw:** Without assertions or N1/N2 guards, fuzzing only checks implicit oracles (crashes, hangs, OOM), missing silent wrong-number bugs; bytecode instrumentation must track pre-1.0 opcode churn.

### N6. Hostless Cross-Language Seam & OTA State-Evolution Harness
- **Hook:** Exercise real `ibex-seam` slabs, `ibex-native-abi` wire codecs, and v1→v2 persisted state/OTA migrations deterministically on CI without iOS/Android emulators.
- **Confidence gap:** Exact3's core differentiator is zero-copy JS↔Rust/Contract/Swift/Kotlin data sharing ([NOT-DOING.md](file:///Users/ccheever/projects/ibex3/rules/NOT-DOING.md#L7-L9)) plus OTA `.ibc` updates. Mocking native modules in Node/Vitest hides UTF-16 lone surrogates, `JS_MAX_SAFE_INT` truncation, `DetachedBufferScope` bugs, `OverflowPolicy` event bursts, GC-during-callback hazards, and old-state crashes after OTA updates.
- **ibex3 mechanism:** Leaf harness over [ibex-seam](file:///Users/ccheever/projects/ibex3/crates/ibex-seam/src/lib.rs) and [ibex-native-abi](file:///Users/ccheever/projects/ibex3/crates/ibex-native-abi/src/schema.rs) that generates adversarial boundary corpora (`-0`, `NaN`, `2^53+1`, lone surrogates, NULs, empty/huge `TypedSlab`s, mid-callback GC + buffer detachment, event-ring overflow), runs real `IBW1` encode/decode + `RegisteredRecordShape` against the user's `.ibc`, and replays v1 persisted state/`ReplayBundle`s against v2 `.ibc`.
- **Biggest flaw:** High leverage for Exact3 embedded apps, less immediately relevant for pure standalone JS snippets; mock native endpoint must track `IBW1` changes.

### N7. Effect-Algebra & Plan-vs-Execute Parity Verifier
- **Hook:** Metamorphically verify purity, crash-retry idempotency, and `plan()`-vs-`execute()` soundness by forking quiescent checkpoints across perturbed host environments.
- **Confidence gap:** Teams ship "pure" transforms that secretly depend on `Date.now()`/timezone/module globals, "idempotent" retry handlers that double-mutate on mid-flight failure, and preview/approval flows (`plan()`) whose actual execution triggers unplanned side effects.
- **ibex3 mechanism:** Built directly on [AgentSandbox](file:///Users/ccheever/projects/ibex3/crates/ibex-agent/src/sandbox.rs) `Checkpoint::fork()`, [EffectClass](file:///Users/ccheever/projects/ibex3/crates/ibex-agent/src/tools.rs#L21-L32), `plan()`, and `HostClock`/`HostRng`: (1) run twin forks with distinct clock/TZ/RNG seeds and pre-dirtied pooled VMs to assert bit-identical `ReplayValue` purity; (2) inject failures after every $k$-th `CapInvoke` and retry to check idempotent transcripts; (3) execute against the same recorded `Read` responses from `plan()` and assert executed `Effect`s $\subseteq$ `IntendedEffectPlan`.
- **Biggest flaw:** True end-to-end idempotency verification needs stateful fake tool backends (not just call transcripts), limiting zero-config coverage to purity, plan-subset parity, and idempotency-key hygiene.

---

## 2. Critique & Ranking (S1–S6 + N1–N7)

### Top 5 Highest-Leverage Winners Worth Building Now
1. **S1 — Deterministic Simulation Testing (scoped to async/timer/fault/boundary-OOM schedules + shrinking):** Highest differentiation. Uniquely enabled by `RealmTemplate` + `TurnDriver` + deterministic clock/RNG/fuel + `ReplayBundle`. Catches real concurrency/retry/timeout bugs normal tests miss and emits a one-command offline reproducer. *(Scope cleanly: inject faults at async `PromiseSettle`/`TimerFire`/`CapInvoke` and turn boundaries—not mid-opcode arbitrary OOM noise—and add simple event-list shrinking.)*
2. **N1 — Boundary-Compiled TS & Seam Schema Guards (`--check-boundaries`):** Closes TypeScript's single biggest real-world lie with zero new syntax, zero runtime schema duplication, and zero production cost. Directly prevents Exact3 JS↔Contract/Native drift and catches AI agents' `as Foo` hallucinations immediately.
3. **S2 — Shadow-Replay Behavioral & Authority Diffs *(absorbing S5's `CapManifest`/turn-taint diff and S6's prod-`ReplayBundle` capture)*:** Answers the #1 question for human PR reviewers and AI refactoring loops: *"What actually changed?"* Diffs return `ReplayValue`, thrown errors, outbound `CapInvoke`s, [CapManifest](file:///Users/ccheever/projects/ibex3/crates/ibex-bc/src/manifest.rs#L40-L43)/`EffectClass` authority, turn taint, and deterministic `fuel_spent`. *(Fix required: replace strict lockstep `ReplayEvent` index matching with keyed/memoized tool stubs so legitimate call reordering in `new.ibc` diffs cleanly instead of aborting.)*
4. **N4 — GC-Exact Quiescent Leak & Retainer-Path Oracle *(paired cheaply with N3's fuel/shape scaling check)*:** Huge signal-to-noise for mobile/Exact3 and agent sessions, and tiny to build (~400–600 LOC) because `collect_major()`, `visit_heap_graph`, `HandleTable`, `TurnDriver`, `fuel_spent`, and `Profiler` already exist.
5. **N5 — Schema-Driven Coverage-Guided `.ibc` Exploration *(seeded with N6's adversarial seam corpus)*:** Turns N1 + N4 + S5 from passive checks into active bug-finders with zero handwritten generators—especially powerful for AI coding agents verifying their own modules and discovering uncovered branches.

*(Strong follow-ups: **N6** standalone for Exact3 OTA/native modules and **N7** once stateful mock tools exist.)*

### Traps, Premature Ideas & Bad Fits (Do NOT Build As Pitched)
- **S4 (Executable Contracts + Pure-TS Z3 SMT) — Biggest trap.** Translating JS `f64`, UTF-16, coercion, and mutable object semantics into Z3 is a bottomless maintenance sink that will either diverge unsoundly from `ibex-vm` or restrict the language to a toy subset nobody writes. [LLP 0015](file:///Users/ccheever/projects/ibex3/llp/0015-end-to-end-formal-verification.rfc.md#L54) rightly refused to formalize JS semantics; N1 + N5 delivers ~90% of the practical bug-finding value on *full* ES2024/TS with zero Z3 dependency.
- **S3 (`.ibc` Bytecode Mutation Testing & Manual PBT) — Wrong layer + noisy.** Mutating lowered register bytecode produces floods of equivalent compiler-artifact mutants with cryptic locations and violates [RULES.md](file:///Users/ccheever/projects/ibex3/rules/RULES.md#L12)'s 60s blocking budget. If mutation testing is ever done, mutate Oxc's AST asynchronously. Manual PBT generators suffer low adoption compared to N5's schema-driven exploration.
- **S6's Interactive Time-Travel Debugger / DAP UI — Scope creep.** Mid-frame `IBS0` suspension was unanimously rejected in [LLP 0014.003](file:///Users/ccheever/projects/ibex3/llp/0014.003-checkpoints-rollback-and-deterministic-replay.rfc.md#L20), and building a debugger UI conflicts with [NOT-DOING.md](file:///Users/ccheever/projects/ibex3/rules/NOT-DOING.md#L19-L20). Keep S6's **prod-`ReplayBundle`-to-regression capture**, and get 90% of time-travel debugging cheaply via **fuel-indexed crash packs**: replay a failing bundle to `fuel_budget = F`, pause, and emit a structured JSON snapshot of frames, locals, active promises, and recent `CapInvoke`s.
- **S2's `--diff-node` for user apps:** Real Exact3/agent modules depend on `ibex-seam`, `CapTable`, and `TurnDriver`, which Node lacks. Keep Node diffing strictly as an internal VM conformance tool.
- **Fine-grained taint creep in S5:** `ibex-agent`'s `taint_mask: u64` is turn-level and zero-cost. Never push per-value taint into NaN-boxed `Value` or `dispatch.c`.
- **N2 (`--paranoid`) on `node_modules`:** Guaranteed false-positive storm unless strictly opt-in and scoped to `AppAuthored`.

### Crucial Shared Foundation (Compounding Architecture)
Do **not** build 5 fragmented tools. Unify the winners on three thin, zero-hot-path primitives:
1. **One Artifact Protocol (`ReplayBundle` v2 + `VerifyReport` JSON):** Every failure from S1 (DST), N5 (explorer), N4 (leak), N3 (complexity), or production (S6) emits a minimal `ReplayBundle` + `file:line:col` JSON witness, which feeds straight into S2 (behavioral diff) and CI regressions.
2. **One Opt-In Leaf Crate (`crates/ibex-verify`, 0 bytes in `ibex-vm`/mobile):** Wraps `RealmTemplate`, `Checkpoint::fork()`, `TurnDriver`, keyed tool stubs, `collect_major()`/`visit_heap_graph`, and `fuel_spent` so S1/S2/N5 drivers automatically run N4 (leaks), N3 (fuel/shapes), and S5 (authority/taint) as composable post-turn oracles—respecting [RULES.md](file:///Users/ccheever/projects/ibex3/rules/RULES.md#L12-L22)'s 1,500-line file cap and 5-check/60s gate (fast checks under `test`, deep DST/exploration async).
3. **One Opt-In Dev Compiler Flag (`ibex-compile --verify`):** Emits standard `.ibc` opcodes for N1 boundary guards (and optional N5 coverage counters / N2 footgun traps)—zero new VM opcodes, zero `dispatch.c` edits, zero release binary growth.
