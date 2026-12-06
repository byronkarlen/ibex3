# LLP 0017: Honest Remaining Caveats — Cross-Platform Confinement, Durable Workers, Static Precision & Self-Describing Preludes

**Type:** Research
**Status:** Active (All sub-RFCs `0017.000`–`0017.003` implemented, blind-reviewed across Neon/Fable/Astra, and verified)
**Systems:** Agent, Compiler, CLI, Seam
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-06
**Related:** LLP 0000, LLP 0001, LLP 0010, LLP 0013, LLP 0014, LLP 0016, LLP 0016.000, LLP 0016.001, LLP 0016.002, LLP 0016.003, LLP 0016.004, LLP 0016.005, LLP 0017.000, LLP 0017.001, LLP 0017.002, LLP 0017.003

## 1. Context, Scope Fence & Baseline (`HEAD` = `67a7e5d`)

LLP 0016 (`0016.000`–`0016.005`) landed on `main` (`67a7e5d`) with zero edits to `crates/ibex-vm/src/dispatch.c`, zero new external crates in `Cargo.lock`, and full verification across Rust tests, `IBEX_GC_STRESS=1`, Linux `x86_64` seccomp `--selftest`, conformance (`62/62`), test262-core (`107/107`), real-libs (`5/5`), and Python/Node SDK end-to-end tests.

This research document captures the honest remaining caveats on `67a7e5d`, incorporates the full five-seat blind Pass A panel audit and brainstorm, corrects baseline discrepancies surfaced by the panel, and scopes four tight sub-RFCs (`0017.000`–`0017.003`).

### Binding Constraints (`rules/RULES.md` & `rules/NOT-DOING.md`)
- **0 instructions added to `crates/ibex-vm/src/dispatch.c`**.
- **0 new external crates in `Cargo.lock`**.
- **5 blocking checks only** (`build`, `test`, `lint`, `caps`, `ref-check`); every source file `≤ 1,500` lines; `llp/current/ ≤ 15`.
- **Working-set trade:** Completed `0016` and `0016.000`–`0016.005` symlinks are archived from `llp/current/` so `0017` + `0017.000`–`0017.003` hold `10 / 15` slots.
- **Reaffirmed non-goals:** No Node/Bun replacement, no `npm` resolution, no `tsc` type-checker, no bundled helper stdlib/prelude kit, no JIT, no mid-frame `CallFrame` suspension.

---

## 2. Pass A Five-Seat Blind Panel Audit & Convergence

All five seats across four model families reviewed the initial draft blind:
- **Pass A reviews:** [neon](./reviews/0017-agent-vm-caveats-and-ergonomics.neon.md) · [fable](./reviews/0017-agent-vm-caveats-and-ergonomics.fable.md) · [astra](./reviews/0017-agent-vm-caveats-and-ergonomics.astra.md) · [opus](./reviews/0017-agent-vm-caveats-and-ergonomics.opus.md) · [grok](./reviews/0017-agent-vm-caveats-and-ergonomics.grok.md)

### Live Bugs & Baseline Corrections Caught by Pass A
1. **P0 Security Bug — `ArtifactRef` aliasing on `IBS0` restore (`Fable`, `Neon`, `Opus`, `Astra`, `Grok`):** `Checkpoint::from_ibs0_bytes()` (`session/checkpoint.rs:303`) initializes `ArtifactStore::default()` (`HandleTable::new(1)`), whose first insert reuses `(id=0, gen=1, epoch=1)` — silently **aliasing** persisted JS `ArtifactRef` handles to the next uploaded artifact instead of failing closed! Already live today via multi-turn `eval_with_record`.
2. **P0 Correctness Bug — Idempotency key collisions across stateful turns (`Opus`):** `begin_turn()` resets `next_seq = 1` every turn while `turn_epoch` stays `1` across normal turns (`tools/mod.rs:507`, `session/exec.rs:126-133`), and `Checkpoint` does not persist `turn_epoch` (`checkpoint.rs:9-25`). Consecutive stateful turns calling the same tool produce identical `idempotencyKey`s.
3. **P0 Security Boundary — Taint laundering across worker checkpoint export/import (`Opus`, `Neon`, `Astra`):** Exporting `IBS0` from a sandboxed worker makes the envelope untrusted worker output. `from_ibs0_bytes()` trusts `taintMaskHex`, allowing a compromised worker to clear taint across restarts unless the host enforces its own taint high-water mark and turn ordinal on import.
4. **Live macOS Bug (`Neon`):** `session/mod.rs:1130-1137` (`fill_os_random_bytes`) opens `/dev/urandom` on non-Linux Unix while `os_sandbox.rs:167-174` sets `RLIMIT_NOFILE=0`, breaking `--web-core=crypto` under `--sandbox-os` on macOS despite `ibex-vm/src/host.rs:234-249` already using FD-free `arc4random_buf`.
5. **Live Worker Hang Bug (`Neon`, `Fable`, `Opus`):** `BoundedStdinReader` (`worker/io.rs:64-75`) queues `Eof` on parent death without calling `interrupt.request_abort()`, letting compute-bound turns run until fuel/timeout. Meanwhile, unconditional `PR_SET_PDEATHSIG(SIGKILL)` fires on *spawning-thread* exit (a multi-threaded host footgun).
6. **Stale Draft Claims Corrected (`Neon`, `Fable`, `Opus`, `Grok`):** `describe` ALREADY returns `environmentCard`, `dts`, and `workspaceModules` (`worker/mod.rs:473-489`), `initToolsResult` returns `dts`, and `runResult` returns `preflightDiagnostics`. `worker/mod.rs` is at `1,375 / 1,500` lines and contains dead `impl PauseHandler for NdjsonTurnBridge` (`worker/mod.rs:369-416`).

### Explicit Cuts Adopted from Panel Consensus
- **CUT:** Worker-emitted `effectIntent` / `effectOutcome` NDJSON frames (5/5 agreed: `toolCall`/`toolResult` already ARE host-authoritative intent/outcome).
- **CUT:** TypeScript type-annotation checking (`const x: T`, `interface`) in `preflight.rs` (4/5 agreed; violates `NOT-DOING.md` and invites `tsc` complexity).
- **CUT:** Built-in helper prelude library (CSV/diff/templates/stats) (5/5 agreed; violates `NOT-DOING.md`).
- **CUT:** Unconditional `PR_SET_PDEATHSIG(SIGKILL)`, `RLIMIT_FSIZE=0` (breaks redirected stdout files), `RLIMIT_MEMLOCK=0`, and `PT_DENY_ATTACH`.
- **CUT:** In-process deprecated macOS `sandbox_init(3)` and duplicated SDK `sandbox-exec` wrappers (Neon, Astra, Grok agreed; macOS stays honestly reported as `posix-basic` under `auto` and fails closed under `strict` until an independently tested native macOS backend exists).
- **CUT:** Guest `progress()` / `emit()` API and redundant workspace batch commands (`putModules`/`listModules`/`getModule`).

### Pass B Five-Seat Blind Panel Audit Trail & Final Revisions
All five seats reviewed `0017.000`–`0017.003` blind:
- **Pass B reviews:** [neon](./reviews/0017-sub-rfcs.neon.md) · [fable](./reviews/0017-sub-rfcs.fable.md) · [astra](./reviews/0017-sub-rfcs.astra.md) · [opus](./reviews/0017-sub-rfcs.opus.md) · [grok](./reviews/0017-sub-rfcs.grok.md)
- **Key Pass B revisions applied before coding:**
  1. `0017.001` passed 5/5 with zero fundamental issues.
  2. `0017.000`: replaced JSON-wrapped `ibs0B64` with binary `IBXC` v2 framing (fixing the 4 MiB `JsonValue::parse` ceiling & 1.78× double-base64 overhead); added `JsonValue::parse_with_max_bytes` for `BoundedStdinReader`; added host-dominant `ImportBlobAuthority` & removed ambient `sha256` rehydration; preserved vacant-slot generations in `HandleTable::snapshot()`; fixed cross-session `CapSlot` binding & atomic swap on `rollback()`; kept `turn_epoch` and wire `artifactId` strictly monotonic (never rewound on rollback/resume); retained replayed receipts in `st.ledger_entries` across multi-attempt repair; bound `run.resume` to `fromCheckpoint`; simplified `commitPlan` to a live-read effect-guarded run (fixing stale-read and placeholder-divergence flaws).
  3. `0017.002`: walked `globalThis` + prototype chain (`Object.prototype`) for `E_UNBOUND_IDENT` and filtered strictly to value references (`flags.is_value() && !flags.is_value_as_type()`); switched `resultShape` to purely structural TS type sketches gated on `taint == 0` (zero raw secret samples); validated `resultSchema` against unredacted values with `redact_values` and restricted `rollbackOnInvalidResult` to 0-effect turns only.
  4. `0017.003`: emitted valid `declare namespace prelude { namespace <name> { ... } }`; made `ibex3c --emit-dts` imply `--return-exports`; included transitively referenced module-private `type`/`interface` declarations in `extract_module_dts`; derived Tier 1 prelude exports inertly from live `globalThis.prelude` on `new`/`from_checkpoint`/`rollback`.
  5. Added upfront file splits (`worker/{mod,bridge,dispatch}.rs`, `session/{inspect,plan}.rs`, `preflight/{mod,checks}.rs`, `tools/resume.rs`, `artifact_json.rs`) to stay far under the 1,500-line cap.

---

## 3. Selected Sub-RFC Program (`0017.000`–`0017.003`)

Four focused sub-RFCs synthesize the verified fixes and highest-leverage panel wild cards:

1. **[LLP 0017.000](./0017.000-durable-worker-artifacts-and-resume.rfc.md) — Correctness Fixes, Durable Worker Protocol, Artifact Continuity & Repair-and-Resume:**
   - Monotonic persisted `turn_epoch` in idempotency keys; exact-topology `HandleTable` snapshot/restore in `ibex-seam`; `IBS0` external artifact manifest + host blob rehydration + host-authoritative taint/epoch enforcement on import; split `worker/mod.rs` and delete dead `PauseHandler`; chunked idle + mid-turn `artifactGet` with wire `artifactId` on `toolCall.artifacts`; chunked `exportCheckpoint`/`importCheckpoint`; host-authoritative `resume` on `run` + `effectLedger` in failed `runResult` (**repair-and-resume**); zero-TOCTOU `plan()` -> `commitPlan()`; SDK helpers + Python `_recv` timeout.
2. **[LLP 0017.001](./0017.001-cross-platform-os-sandbox-and-bpf-verifier.rfc.md) — Cross-Platform OS Confinement, Label-Resolved BPF & Offline Evaluator:**
   - Symbolic label-resolved cBPF builder parameterized by explicit per-arch syscall tables (`x86_64` + `aarch64`, with compile-time `libc::SYS_*` assertions on native targets); pure-Rust cBPF evaluator unit test exercising both arch filters in `cargo test`; FD-free `arc4random_buf` macOS fix in `session/mod.rs`; cross-platform `--abort-on-stdin-eof` + broken-pipe abort in `worker/io.rs`; honest platform reporting.
3. **[LLP 0017.002](./0017.002-preflight-precision-and-shape-ground-truth.rfc.md) — Zero-False-Positive Pre-Flight, Shape Ground Truth & Result Schema Gate:**
   - Live-realm-anchored `E_UNBOUND_IDENT` (zero drift); sound non-escaping 1-hop `const` literal/object propagation into `tools.*`; `outputSchema` member-access check; narrow local/workspace `async` missing-`await` + floating bare `tools.*(...)` statement warning + `prelude.<name>.<member>` check; stateless `check` command + `prepareResult` diagnostics/bindings; inert hidden-class `.d.ts` for persisted bindings (`describe`/`bindings`) + observed untainted `resultShape` on `toolCalls[]` & `TypeError` hints; optional `resultSchema` + `rollbackOnInvalidResult` (~33 µs rollback); zero-diagnostic oracle test across conformance + test262-core + real-libs.
4. **[LLP 0017.003](./0017.003-self-describing-preludes-and-artifact-json-query.rfc.md) — Self-Describing AOT Preludes & Bounded Structural JSON Artifact Queries:**
   - Shared zero-crate Oxc span-slicing export-signature summarizer for both `AgentWorkspace` modules and `ibex3c --emit-dts` (with `.ibc` SHA-256 header binding); two-tier `PreludeModule` introspection (always-on live export floor + verified optional `.d.ts` sidecar, zero built-in helper kit); bounded host-side `artifacts.jsonOutline` & `artifacts.jsonSelect` (RFC 6901 pointer + pagination/projection directly over host bytes for multi-MiB minified JSON artifacts).
