# Seat 1 (Neon) — Blind Panel Review of LLP 0015 (`HEAD = 94bf5b7`)

---

## PART 1 — Honest Critique of LLP 0015 & Real Gaps Verified on `HEAD`

### 1.1 Honest Critique of G1–G7

| Gap | Verdict | Load-Bearing? | Key Hidden Trap or Simpler Design |
|---|---|---|---|
| **G1** Snippet compilation (`sandbox.rs:285-323`) | **Must-fix #1** | **Yes** | Top-level `return` trap; don't blindly port `ibex-repl/src/transform.rs` (1,329 lines, pollutes `globalThis.__ibex_repl_ret`). |
| **G2** Async `PromiseSettle` replay (`sandbox.rs:1149-1324`) | **Worse than stated** | **Yes** | `AgentSession` has no async tool wait loop at all; `TimerFire` is also ignored; multi-turn `eval_with_record` is unreplayable. |
| **G3** Web Core & preludes (`ibex-web-core`) | **High ROI, low risk** | **Yes** | Must call `lockdown_web_core()` (not `lockdown_intrinsics()`), wire `snapshot_natives()` everywhere, and keep opt-in features. |
| **G4** `ibex3-agent` parity & SDKs (`bin/ibex3-agent.rs`) | **Split in two** | **Protocol: Yes; Heavy SDKs: Trap** | `ibex3-agent.rs` is **1,359 lines** (141 under cap) and duplicates `sandbox.rs` (1,325 lines). Refactor first; keep SDKs to single-file zero-dep wrappers. |
| **G5** `--sandbox-os` (`bin/ibex3-agent.rs`) | **Good if layered carefully** | **Medium-High** | Raw seccomp allowlists break `Cage` `mmap`/`mprotect`, `HashMap` `getrandom`, and stdin thread `clone` across x86_64/aarch64/glibc. Layer `RLIMIT_NOFILE=0` + `PR_SET_NO_NEW_PRIVS` + Landlock/tested seccomp. |
| **G6** Pre-flight schema check (`ibex-compile`) | **High ROI if strict-static** | **Yes** | Must use Oxc `Semantic` scoping (avoid shadowing false positives), stay strictly on static literals, and also catch forgotten `await` on async tools. |
| **G7** Opaque host handles / artifacts (`json.rs`, `tools.rs`) | **Transformative** | **Yes** | **Half already exists in `ibex-seam/src/handle.rs`** (`OpaqueHandleBrand`, `HandleTable`, `mint_opaque_handle_js`)! Add taint-on-read for blind secret pass-through. |

#### Deep Critique & Traps per Gap

**G1 — Agent Snippet Compilation Paper Cuts (`crates/ibex-agent/src/sandbox.rs:285-323`)**
- **Why it matters:** LLMs overwhelmingly write notebook-style code (`const rows = await tools.query(); rows.filter(...)` without `return`, expecting `const`/`let`/`function` declarations to survive into Turn 2).
- **Hidden Trap #1 (Top-level `return` compatibility):** Existing tests and harnesses rely on explicit top-level `return` (`crates/ibex-agent/tests/agent_integration.rs:114, 144, 231, 285, 388, 419, 530`). Today `return ...` only parses because `sandbox.rs:321` prepends `export default (async () => {` *before* Oxc parses. If you switch to parsing raw user source as an ESM `Program` directly, `return` will fail with `Return statement is not allowed here`!
- **Hidden Trap #2 (Don't pull in `ibex-repl/src/transform.rs` wholesale):** `crates/ibex-repl/src/transform.rs` is already **1,329 lines** and emits `globalThis.__ibex_repl_ret = ...` (`transform.rs:391-396`) plus REPL module loader shims (`__ibex_repl_import`). Writing turn return values through `globalThis` breaks `sandbox.rs:282-284`'s anti-tampering invariant (`export default` module namespace). Also, persisting `const`/`let` via `globalThis` must **never** try to overwrite locked-down intrinsics (`tools`, `Math`, `URL`, `setTimeout` from `vm.rs:899-918`) and must be disabled for stateless `AgentSandbox` (with the stateful/stateless mode included in `CompileCache`'s key!).
- **Simpler, cleaner design:**
  1. Put the wrapper header on **line 0** (`export default (async () => {\n`) and add a tiny `line_offset: i32` field on `CompileOptions` / `LineIndex` (~15 lines in `ibex-compile`) so line 1 of user source has **0 column shift**, **exact `source_line` from raw user source**, **exact runtime stack frames**, and **native top-level `return` + `await` support**.
  2. Run a focused ~250-line Oxc AST rewriter on the parsed async-IIFE body: (a) convert a trailing `Statement::ExpressionStatement` (plus `{ a: 1 }` object-literal disambiguation) to `return (<expr>);`, and (b) in stateful `AgentSession` mode only, hoist top-level `const`/`let`/`var`/`function`/`class` bindings into a session scope / safe `globalThis` property sync so Turn 2 can both read AND re-declare `const res = ...` without `SyntaxError: Identifier already declared`.

**G2 — Async `PromiseSettle` Replay (`sandbox.rs:1149-1324`, `tools.rs:502-514`, `replay.rs:434-442`)**
- **This gap is deeper than LLP 0015 describes:**
  1. `AgentSession::eval_internal` (`sandbox.rs:692`) only calls `drive_timers_and_microtasks` — it has **no host-promise settlement loop at all**. Any Rust embedder returning `ToolOutcome::Async(promise)` from `AgentSession` immediately hits `"turn async promise remained pending with no active timers or tools"` (`sandbox.rs:709`)! Only `ibex3-agent.rs:614-846` actually drives pending `HostPromise`s.
  2. `ReplayEvent::TimerFire` *is* emitted (`driver.rs:321`) and **silently ignored** by `AgentSandbox::replay` (`sandbox.rs:1187: _ => {}`). `ReplayEvent::ClockRead` (`replay.rs:435`) is completely dead code.
  3. **Multi-turn replay is broken:** `AgentSession::eval_with_record` (`sandbox.rs:499`) records Turn N without its pre-turn heap state, while `AgentSandbox::replay` (`sandbox.rs:1265`) always boots a fresh empty `AgentSession::new()`. Any Turn N reading a variable from Turn 1..N-1 produces an unreplayable bundle!
  4. **Interleaving trap:** Recording `PromiseSettle` alone isn't enough when timers and async tools race (`Promise.race([tools.slow(), delay(100)])`). Replay needs an ordered boundary cursor advancing the next `PromiseSettle` / `TimerFire` on microtask quiescence in exact recorded order, settling replayed async tools via `create_host_promise` + `resolve_host_promise`/`reject_host_promise` (not synchronously in `CapCallback` — note `sandbox.rs:1209` currently hardcodes `is_async: false`).
  5. `tools.rs:502-514` pushes `ToolCallRecord { ok: true }` immediately when `ToolOutcome::Async` is returned — misreporting rejected async tools as `ok: true`!

**G3 — Web Core Globals & Pre-Warmed Preludes (`crates/ibex-web-core`)**
- **Load-bearing & clean:** `ibex-web-core` already compiles `web_core_classes.ibc` AOT in `build.rs` (zero runtime compilation), already persists `web_slots` in `RealmTemplate` (`realm_template.rs:107`) and `IBS0` v10 (`snapshot.rs:578`, `snapshot_restore.rs:290`), and `subtle_crypto` (`subtle_crypto.rs:650, 659`) already routes `crypto.getRandomValues`/`randomUUID` through `vm.host_random_bytes` (`host.rs:1028`) -> `HostRng::from_next_u64` -> `ReplayEvent::RngDraw` (so replay determinism works out of the box!).
- **Hidden traps:**
  1. Must call `ibex_web_core::lockdown_web_core(&mut vm)` (`crates/ibex-web-core/src/lib.rs:313`), NOT `vm.lockdown_intrinsics()`, so `crypto.subtle` and hidden OCap prototypes are frozen.
  2. Must include `ibex_web_core::snapshot_natives()` in **every** `VmConfig::external_natives` site (`sandbox.rs:436, 565, 854, 940` and `ibex3-agent.rs:286, 505`), or restore/rollback will fail.
  3. Keep `web-core` / `subtle-crypto` / `compression` as opt-in Cargo features on `ibex-agent` (`Cargo.lock` already has all `ibex-web-core` deps -> 0 new external crates). For preludes, accept pre-compiled `prelude_ibcs: Vec<Vec<u8>>` as the primary path (honoring `RULES.md`'s AOT rule) plus a once-at-init `prelude_sources` convenience compiled before `capture_realm_template_with_prelude_caps`.

**G4 — Polyglot Ergonomics & `ibex3-agent` Protocol Completeness (`bin/ibex3-agent.rs`)**
- **Architectural trap:** `ibex3-agent.rs` is **1,359 lines** (only 141 lines below the 1,500-line `caps.mjs` cap) and `sandbox.rs` is **1,325 lines** (175 below cap) because `WorkerState` duplicated almost all of `AgentSession`. Bolting `plan`, `eval_with_heap_rollback`, `record`/`replay`, streaming `log`, `--web-core`, and `--sandbox-os` onto `ibex3-agent.rs` will both violate `caps.mjs` and worsen code drift. **Refactor first:** extract a shared async turn-driver / session core so `ibex3-agent` is a thin (<500-line) stdio adapter over `AgentSession`.
- **Scope/Rules warning on Python & TypeScript SDKs:** Do **not** add `pyproject.toml`/`package.json`/pytest/vitest build pipelines to this repo (`RULES.md`: 5 blocking checks, 60s total; `NOT-DOING.md`: avoid accreting non-Exact3 apparatus). Ship at most ONE zero-dependency single-file Python module (`sdk/python/ibex3_agent.py`, ~250 lines, stdlib only) and ONE zero-dependency single-file TS module (`sdk/ts/ibex3_agent.ts`, ~250 lines, Node/Bun stdlib only), tested opportunistically or in async CI without adding a 6th blocking check.

**G5 — Defense-in-Depth OS Self-Sandboxing (`--sandbox-os`)**
- **Hidden traps in raw `seccomp-bpf` allowlists:**
  1. `ibex3-agent` spawns a dedicated stdin reader thread (`ibex3-agent.rs:1056`), so seccomp **must** be installed *after* thread spawn (or allow `clone`/`clone3`).
  2. `rollback()`, `reset_realm()`, and `Vm::from_template_with_caps()` call `mmap`/`mprotect`/`munmap`/`madvise` to map `Cage` + guard pages. Blocking those causes instant `SIGSYS` on rollback/OOM recovery!
  3. Rust's `HashMap`/`HashSet` (`RandomState`, used in `js_to_json` and `restore_snapshot_with_caps`) invokes `getrandom` lazily on first thread-local hash init. Blocking `getrandom` causes surprise `SIGSYS` crashes.
  4. Raw BPF syscall numbers diverge between x86_64 and aarch64 and shift across glibc versions (`rseq`, `futex_time64`, `clone3`, `statx`).
- **Simpler, safer layered design:**
  1. **Layer 1 (arch-independent, ~40 lines):** `prctl(PR_SET_NO_NEW_PRIVS, 1)` + `prctl(PR_SET_DUMPABLE, 0)` + `setrlimit(RLIMIT_NOFILE, 0)` (blocks opening *any* new file or socket fd while preserving open stdin/stdout/stderr 0/1/2!) + `setrlimit(RLIMIT_NPROC, 0)` (blocks spawning subprocesses).
  2. **Layer 2 (Linux x86_64 + aarch64 opt-in `seccomp-bpf`):** Either a narrow post-thread-spawn **denylist** (`execve`, `execveat`, `socket`, `connect`, `bind`, `listen`, `accept`, `accept4`, `sendto`, `open`, `openat`, `openat2`, `ptrace`, `bpf`, `io_uring_setup`, `clone`, `clone3`, `fork`, `vfork`) returning `EPERM` — or a strictly tested allowlist **mandatory-tested in `cargo test` on Linux across `run`, `checkpoint`, `rollback`, `OOM`, and `cancel`**.

**G6 — Compile-Time Pre-Flight Validation Against `ToolRegistry` Schemas**
- **Hidden traps:**
  1. **Shadowing false positives:** Must use Oxc's `Semantic` scoping (`semantic.scoping()`) to check only *unbound global* `tools.<name>(...)` references (not `function f(tools) { tools.x() }`).
  2. **Dynamic call false positives:** Never reject dynamic arguments (`tools.f(args)`, `tools.f({ ...base })`, `tools[k](...)`). Check strictly provable static errors: unknown `tools.<ident>` (+ Levenshtein "did you mean?"), missing `required` keys in spread-free object literals, disallowed extra keys when `additionalProperties: false`, literal primitive/enum mismatches, and arity > 1.
  3. **Don't couple `ibex-compile` to `ibex-agent::JsonValue`:** Add a small generic `ToolPreflightSchema` struct directly in `ibex-compile` running inside the **same single Oxc `Parser` + `Semantic` pass** as `AdmitPolicy` (`ibex-compile/src/lib.rs:305`) — zero double-parsing!
  4. **High-value addition (~20 lines in same pass):** Flag forgotten `await` on `is_async` tools (e.g., `tools.fetchA(...).prop` or unawaited expression statements for `Effect` async tools), which is one of the single most common LLM errors with `ibex3-agent` (where all tools are async).

**G7 — Large-Payload / Context-Window Economy & Opaque Host Handles**
- **Missed reuse on HEAD:** `crates/ibex-seam/src/handle.rs` **already implements** `OpaqueHandleBrand` (unforgeable frozen null-prototype 4-hidden-slot `ShapeId`), `OpaqueHandleId` (generational + tag + partition-epoch), `HandleTable<T>`, `mint_opaque_handle_js`, and `read_opaque_handle_js`! Don't invent a second handle primitive.
- **Hidden traps & huge security upgrade:**
  1. **Checkpoint/Replay consistency:** Store immutable artifact payloads as content-addressed `Arc<[u8]>` (bounded by `max_artifacts` & `max_artifact_bytes`), preserve `OpaqueHandleBrand.shape_id` on `Checkpoint`, and deduplicate artifact payloads by SHA-256 in `ReplayBundle`.
  2. **Taint-on-read (blind secret pass-through):** Today taint latches monotonically session-wide on tool return (`tools.rs:468`), which over-taints when JS merely forwards an opaque secret/PII handle from Tool A to approved sink Tool B without reading it. Attaching `taint_mask` + `guest_readable: bool` per `ArtifactRef` lets JS pass handles blindly without tainting the session, latching `ref.taint_mask` only when guest JS calls `artifacts.slice()` / `artifacts.grep()`.
  3. **NDJSON side-channel:** Add `artifact_put` / `artifact_meta` framing so a 20 MB file never traverses `tool_result` JSON in `ibex3-agent`.

---

### 1.2 Real Honest Gaps on `HEAD` (`94bf5b7`) That LLP 0015 Missed

1. **M1 — `Checkpoint` / `rollback` / `fork` / `plan` / `eval_with_heap_rollback` / `reset` do slow full `IBS0` serialize + fresh `mmap`, and `fork()` boots TWO `Vm`s!**
2. **M2 — `ibex3-agent` Silently Drops Structured Diagnostics, `CompileCache`, `TaskBudget` Fuel Reservation, and `abort_hooks` Quiescence — Plus a Stack-Spoofing Bug in `diagnostics.rs`!**
3. **M3 — `VmPool` Is Broken for Any `AgentSandbox` Template With Tools (`pool.rs:72, 98` vs `sandbox.rs:887`)**
4. **M4 — Cache Key Bug, Unvalidated `output_schema`, and False Async `ToolCallRecord.ok`**
5. **M5 — `rules/RULES.md` Structural Budget Pressure**

---

## PART 2 — Five High-Leverage NEW Ideas for Agents (Outside G1–G7)

1. **In-Memory Virtual Module Workspace (`AgentWorkspace` over `ibex-compile::ModuleResolver`)**
2. **Opt-In Turn Execution Trace, Session State Diff & OOM Retainer Attribution (`TurnTrace` + `StateDiff`)**
3. **Live Human-in-the-Loop Approval Gates & Interactive `InterruptHandle::Pause` Yield Protocol**
4. **Zero-Copy `TypedSlab` & Binary Tool Bridge (Leveraging `ibex-seam` Inside `ibex-agent`)**
5. **Tool-Enabled `AgentPool` for Parallel Best-of-N / Speculative Tree Search & Eval Grading**

---

## PART 3 — Recommended Sub-RFC Breakdown (`0015.000`–`0015.006`)

1. `0015.000` — Agent Core Unification, Fast `RealmTemplate` Checkpoints & Oxc Snippet Compiler
2. `0015.001` — Web Core Globals, Pre-Warmed Preludes & In-Memory Virtual Module Workspace
3. `0015.002` — Complete Async Event-Journal Replay, `ibex3-agent` Protocol Parity & `TurnTrace` Diagnostics
4. `0015.003` — Single-Parse Oxc Pre-Flight Tool Schema & Async-Misuse Validation
5. `0015.004` — Opaque Host Artifacts (`ArtifactRef`), Taint-on-Read & Zero-Copy `TypedSlab` Tool Bridge
6. `0015.005` — Tool-Enabled `AgentPool` (Parallel Speculative Batch/Fork) & Interactive Approval / Pause-Resume Protocol
7. `0015.006` — Layered Linux OS Self-Sandboxing (`--sandbox-os`) & Zero-Dependency Python/TS Client Wrappers
