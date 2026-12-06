# LLP 0014: Making ibex3 the Best JS/TS VM for AI Agents

**Type:** Research
**Status:** Active (Implemented and verified across `ibex-heap`, `ibex-vm`, `ibex-compile`, `ibex-cli`, `ibex-compiler-cli`, `ibex-repl`, `ibex-seam`, and `ibex-agent`; four-seat blind panel review across Neon, Fable, Astra, and Opus in `llp/reviews/0014-agent-friendly-vm.{neon,fable,astra,opus}.md` + post-implementation three-family blind code review by Neon, Astra, and Fable)
**Systems:** VM, Heap, Compiler, Seam, CLI, REPL, Inspect, Agent
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-06
**Revised:** 2026-12-06 (Incorporated blind panel brainstorm & review from Neon `gemini-4-neon-xhigh`, Fable `claude-fable xhigh`, Astra `gpt-6.2-astra max`, and Opus `claude-opus xhigh` — see `llp/reviews/0014-agent-friendly-vm.{neon,fable,astra,opus}.md`. Seat 5 Grok unavailable — not signed in, not substituted. Adopted 0-byte `CallFrame.pad -> mod_id` OOM-safe stack capture; split `Heap` `oom_latched` vs terminal `corrupt` + `Vm::from_template`; fixed `external_gc_bytes` and persistent `host_ext` template-reset hygiene bugs; kept `print()` ECMA `ToString`-like while pretty-printing `console.*`; kept `VmError::Thrown(String)` concise + added structured `ThrownReport` and `ShapeTable` type-sketch summarization; added `InterruptHandle::{Pause, Abort}` pause-and-inspect + `CompileLimits` hostile-input caps; replaced bespoke `ParamType` DSL and `tools.<name>` compiler lint with standard JSON Schema + existing `CapTable`; added deterministic virtual-time timer/turn driver, effect-class staging, turn-level taint latch, and task-level budgets outside rollback; upgraded `ReplayBundle` to an async-settlement-complete lossless event journal; enforced exclusive stdout framing & one-process-per-trust-domain security boundary on the opt-in `ibex3-agent` worker; deferred mid-frame `IBS0` suspension unanimously 4/4.)
**Related:** LLP 0000, LLP 0001, LLP 0003, LLP 0005, LLP 0006, LLP 0006.005, LLP 0007, LLP 0010, LLP 0013

## 1. Summary & Context

`ibex3` already has the hardest architectural foundations for an AI-agent JS/TS sandbox ("Code Mode"): ~1.37 MiB stripped runtime binary, ~3 MiB cold-boot RSS, ~33 µs zero-`mmap` clean-realm `RealmTemplate` resets, single-parse Oxc TypeScript/JSX compilation with exact original `file:line:col` spans, default-on native intrinsic lockdown, generational/revocable `CapTable` + `LLP 0013` grants, deterministic resumable fuel, offset32 `IBS0` snapshots, and 98.76% ES2024 upstream `tc39/test262` pass rate (422 tracked edge cases in `scripts/test262-known-issues.json`).

This research LLP and its four revised sub-RFCs (`0014.000`–`0014.003`) close the verified diagnostic, containment, CLI, and agent-orchestration gaps on `HEAD` (`d2a966f`) while honoring `rules/RULES.md` and `rules/NOT-DOING.md`:

- **Core VM & CLI fixes (`0014.000`, `0014.001`)** directly fulfill `LLP 0000` Goal #2 ("verifiable and agent-friendly: bounded failure, fuel/interruption, reproducible replay, inspectable").
- **Agent sandbox & replay crates (`0014.002`, `0014.003`)** live strictly in opt-in leaf crate `crates/ibex-agent` and opt-in `ibex-seam` `--features serde` (`0` bytes in default `ibex-vm` / mobile `ibex3` builds, zero new external crate dependencies, zero hot-path instructions in `dispatch.c`). `ibex3` remains an embeddable AOT VM (not a general-purpose Node/Bun replacement).

## 2. Verified Findings on `HEAD` (`d2a966f`)

- **F1 — Uncaught errors drop `.stack`:** `make_error_with_proto` (`crates/ibex-vm/src/stack_trace.rs:179-202`) populates `err.stack`, but `Vm::format_thrown` (`crates/ibex-vm/src/string_ops.rs:112-118`) routes through `Error.prototype.toString()` (`Name: message`), stripping the stack trace in `ibex3` CLI (`crates/ibex-cli/src/main.rs:330`).
- **F2 — Preemption & OOM lack structured call-stack & cause context:** Although `timed_out()`, `budget_exhausted()`, and `memory_exhausted()` exist (`fuel.rs:58-78`), `Vm` captures no stop-site call stack or `OomSource` — and `capture_raw_stack` (`inspect_hooks.rs:256-270`) dereferences `frame.closure` on the GC heap, which panics/UBs on a truly corrupt mid-GC OOM heap.
- **F3 — Orphaned rejected Promises vanish silently:** `promise.rs` has no unhandled-rejection tracking; `ibex3` CLI only inspects the module return value (`main.rs:322`).
- **F4 — `console.log` prints `[object Object]` & routes `warn`/`error` to `stdout`:** Both `print()` and `console.*` share `BuiltinId::Print` with `format_diagnostic_line` (`string_ops.rs:85-102,169-265`) and default `println!` (`host.rs:1049`); `console` lacks `dir`, `table`, `assert`, `time`/`timeEnd`/`timeLog`, `trace`, `count`/`countReset`.
- **F5 — Unstructured `CompileError` & unbounded compiler recursion:** `CompileError` (`ibex-compile/src/lib.rs:155-158`) flattens Oxc spans/codes into a `String`, and `ibex-compile` enforces no `max_source_bytes` / `max_ast_depth` cap against hostile deeply-nested inputs.
- **F6 — No cross-thread `InterruptHandle`:** `ibex_slow_budget` (`slow.rs:55-91`) checks fuel and deadline, not an external `Arc<AtomicBool>` pause/abort flag; Ctrl-C in `ibex3-repl` cannot stop synchronous loops.
- **F7 — Conflated OOM poisoning & template-reset hygiene bugs:** `typed_array.rs:71/84/115` and `gc.rs:404` call `heap.poison()` on a *consistent* heap merely as a sticky OOM latch (unlike `gc.rs:946` mid-GC corruption); `gc.rs:1289-1345` never resets `external_gc_bytes` across template resets (leaking GC timing across turns); `realm_template.rs:875` wipes `abort_hooks.host_ext` (detaching installed `ibex-web-core` backends); and `realm_template.rs:883` resets `rng_state` to the same seed on every turn when no `HostRng` is attached.
- **F8 — `ibex3` CLI swallows unknown flags & under-exposes VM features:** `ibex-cli/src/main.rs:185-189` silently treats unknown `--flags` as positional paths or drops them; every error exits `1`; no `--timeout-ms`, `--now-ms`, `--seed`, `--tz`, `--json`, `--describe`, `--web-core`, or stdin `-`.
- **F9 — Concurrency & interop:** `Vm` is `!Send` while `RealmTemplate` is pure owned data + `Arc` (needs compile-time `Send + Sync` assert + thread-pinned `VmPool`); `ibex-seam` has no opt-in `serde` bridge.
- **F10 — `IBS0` lacks prelude-cap parity with `RealmTemplate`:** `save_snapshot` rejects all `HostCap`s even when they are uninvoked static prelude placeholders.
- **F11 — Stale `README.md` & missing fuzz harnesses:** `README.md` still states Test262 has not been run and lists cyclic ESM, `async function*`, and `ReadableStream` as unbuilt, omitting `ibex3-repl` and Web Core Tiers 2–3; no coverage-guided fuzz harnesses exist yet.

## 3. Panel Synthesis & Decision Record (Pass 1 — 2026-12-06)

Four seats sat blind across three model families (**Neon xhigh**, **Fable xhigh**, **Astra max**, **Opus xhigh**; Seat 5 **Grok xhigh** unavailable due to `grok` CLI not signed in, not substituted):

| Fork | Settled Direction | Panel Tally & Confidence |
|---|---|---|
| 1. `print()` vs `console.*` | Keep `print()` ECMA `ToString`-like (distinct `bound_cap` tag); pretty-print `console.*` via shared cycle-safe bounded `inspect_fmt` (gated by Cargo feature `console-inspect` if stripped size delta > 16 KiB, enabled in CLI/REPL/Agent) | **4/4** (Neon 90, Fable 75, Astra 97, Opus 75) |
| 2. `VmError::Thrown` stack traces | Keep `VmError::Thrown(String)` concise; capture immutable VM throw-site frames + expose structured `Vm::inspect_thrown(exc) -> ThrownReport` separating VM frames from guest `.stack`; `ibex3` CLI prints full stack by default | **3/4** concise + report (Fable 85, Astra 98, Opus 85) · Neon 88 stack in `format_thrown` + report |
| 3. Poisoned heaps & OOM recovery | Split `Heap` into `oom_latched` (consistent heap — safe to inspect and safe for `reset_from_template`) vs terminal `corrupt` (mid-GC `gc.rs:946` only — stays strictly terminal, recover via `Vm::from_template(tmpl, cfg)` which frees OOM RSS) | Synthesis of **Neon 86 / Astra 96** (keep corrupt terminal) + **Opus 75 / Fable 65** (`oom_latched` vs `corrupt` split) |
| 4. Agent crate & worker structure | Opt-in `crates/ibex-agent` library (JSON Schema tools + existing `CapTable`, no custom `ParamType` DSL or compiler lint) + thin `ibex3-agent` NDJSON worker with exclusive stdout framing & non-blocking `HostPromise` RPC; do **not** extend `ibex3-repl` | **3/4** lib + thin worker (Fable 65, Astra 87, Opus 70) · Neon 82 lib-first |
| 5. Multi-threaded Rust concurrency | **Option A:** `RealmTemplate`-backed `VmPool` on pinned OS worker threads + compile-time `Send + Sync` assertion on `RealmTemplate` (no `unsafe impl Send for Vm`) | **4/4 unanimous** (Neon 94, Fable 90, Astra 99, Opus 85) |
| 6. Mid-turn durable `IBS0` suspension | Defer mid-frame `IBS0` suspension; ship quiescent turn-boundary `Checkpoint` + prelude-cap `IBS0` + async-event-complete `ReplayBundle` | **4/4 unanimous** (Neon 93, Fable 85, Astra 98, Opus 85) |
| 7. CLI exit codes | Always-on semantic exit codes (`0/1/2/3/4/5/6`) on `ibex3`, mirrored in `--json` | **3/4** (Neon 84, Fable 80, Opus 70) · Astra 88 (`0/1/2` + `--json`) |

### Cross-Family Brainstorm Additions Incorporated

1. **`CallFrame.pad -> mod_id: u32` (0-byte OOM-safe stack capture)** — Neon B2.
2. **Live-realm self-description (`Vm::describe_realm` / `ibex3 --describe --json`) & `ShapeTable`-driven O(1) structural type sketches** (`Array(10000) of { id: number, name: string }`) — Fable A5, Neon A1, Astra A1.
3. **Pause-and-Inspect via `InterruptHandle::request(Pause | Abort)`** returning `RunOutcome::Paused(PauseReason)` with live stack intact — Fable A1, Opus A1, Astra A2.
4. **Deterministic virtual-time timer/turn driver (`setTimeout` / `clearTimeout` / `AbortSignal.timeout`)** coupled to `HostClock` — Neon A4, Fable A3, Opus A2.
5. **Capability effect classes (`Pure | Read | Idempotent | Effect`), turn-level taint latch (`taint_mask: u64`), opaque non-serializable handles, and task-level budgets surviving rollback** — Neon A2/A3, Fable A4, Opus A4, Astra A1/A3.
6. **`CompileLimits` hostile-input caps (`max_source_bytes`, `max_ast_depth`, `max_functions`) + deterministic fuzz harness targets** — Opus A3, Fable B3, Neon A5, Astra B2.

## 4. Revised Sub-LLP RFC Program (Implementation Order)

| Priority | Sub-LLP RFC | Core Scope | Target Crates |
|---:|---|---|---|
| **P1** | **[LLP 0014.000](0014.000-agent-diagnostics-console-and-error-reporting.rfc.md)** | `CallFrame.mod_id`, `ThrownReport` + immutable VM frames, `StopContext` (`BudgetStopReason`/`OomSource`), bounded unhandled-rejection tracking, `inspect_fmt` + `ShapeTable` type sketches, separate `print` vs `console.*` + `stderr` + full `console` helpers, `Vm::describe_realm`, structured `CompileDiagnostic` + `CompileLimits`, `README.md` refresh | `ibex-vm`, `ibex-compile`, `ibex-repl`, `ibex-cli` |
| **P2** | **[LLP 0014.001](0014.001-interrupts-template-recovery-and-cli-ergonomics.rfc.md)** | `InterruptHandle::{Pause, Abort}` (zero hot-path cost), `Heap` `oom_latched` vs terminal `corrupt` split + `Vm::from_template`, `RealmTemplate` reset hygiene (`external_gc_bytes`, `host_ext` preservation, `Send + Sync` assert), fail-closed hardened `ibex3`/`ibex3c` CLIs (semantic exit codes, `--timeout-ms`, `--now-ms`, `--seed`, `--tz`, `--json`, `--describe`, `--stdin`, `--web-core`), `ibex3-repl` `.profile`/`.heap`/Ctrl-C sync interrupt | `ibex-heap`, `ibex-vm`, `ibex-cli`, `ibex-compiler-cli`, `ibex-repl` |
| **P3** | **[LLP 0014.002](0014.002-code-mode-agent-sandbox-and-worker-protocol.rfc.md)** | Opt-in `crates/ibex-agent` (`ToolRegistry` on JSON Schema + `CapTable`, `EffectClass`, turn-level `taint_mask`, task-level budgets, auto `.d.ts` from live realm + JSON Schema, deterministic virtual-time turn driver, `AgentSandbox`, `VmPool` on pinned threads, thin `ibex3-agent` NDJSON worker with exclusive stdout framing & non-blocking `HostPromise` RPC), opt-in `ibex-seam` `--features serde` (using locked `serde`) | `ibex-agent` (new), `ibex-seam` |
| **P4** | **[LLP 0014.003](0014.003-checkpoints-rollback-and-deterministic-replay.rfc.md)** | Quiescent `Checkpoint` / `rollback()` / `fork()` (honestly O(live heap), with effect-class staging/refusal + shared `Arc<[u8]>` externals), `IBS0` v10 rebindable prelude `CapSlot`s (fail-closed), async-event-complete lossless `ReplayBundle` (`CapInvoke`, `PromiseSettle`, `TimerFire`, `ClockRead`, `RngDraw`, `StopAtFuel`) | `ibex-vm`, `ibex-agent` |

All new code must respect `rules/RULES.md`'s 1,500-line file cap by placing new subsystems in dedicated modules rather than growing `promise.rs` (1,462 lines), `gc.rs` (1,462 lines), `slow.rs` (1,459 lines), or `snapshot.rs` (1,419 lines).
