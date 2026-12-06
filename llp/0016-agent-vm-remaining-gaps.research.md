# LLP 0016: Honest Remaining Gaps & Next-Frontier Agent Capabilities for ibex3

**Type:** Research
**Status:** Active (Implemented and verified across `0016.000`–`0016.005`; Pass A/B four-seat blind panel reviews and three-family blind code review complete)
**Systems:** Compiler, VM, WebCore, Seam, Agent, CLI
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-06
**Related:** LLP 0000, LLP 0001, LLP 0006, LLP 0007, LLP 0010, LLP 0013, LLP 0014, LLP 0014.000, LLP 0014.001, LLP 0014.002, LLP 0014.003, LLP 0016.000, LLP 0016.001, LLP 0016.002, LLP 0016.003, LLP 0016.004, LLP 0016.005

## 1. Context, Scope Fence & Baseline (`HEAD` = `94bf5b7`)

LLP 0014 (`0014.000`–`0014.003`) landed on `main` (`94bf5b7`) with zero hot-path instructions added to `dispatch.c` and zero new external crates in `Cargo.lock`. This program closes the verified remaining gaps on `HEAD` and adds high-leverage agent capabilities reviewed across two blind four-seat panels.

### Honest Shared-Crate Scope Fence (`rules/RULES.md` & `rules/NOT-DOING.md`)
All agent-specific machinery lives strictly in the opt-in leaf crate `crates/ibex-agent` (never linked into Exact3 mobile/Hermes-bar `-p` builds). The **complete** list of shared-crate changes is strictly limited to six universal correctness/safety fixes with zero VM dispatch hot-path cost:
1. **`crates/ibex-vm/src/diagnostics.rs`:** Fix guest-stack spoofing in `ThrownReport::format_with_stack()` (always prefer immutable `vm_frames`; clearly label untrusted `guest_stack` fallback when `vm_frames` is empty). Agent repair hints stay inside `crates/ibex-agent`.
2. **`crates/ibex-vm/src/typed_array.rs` & `crates/ibex-vm/src/host.rs`:** Memory-safety fix on the product path — reject `ArrayBuffer.prototype.transfer()` / `transferToFixedLength()` / `resize()` / `detach_array_buffer()` on any `FLAG_HOST_ARENA` buffer instead of ignoring detach errors.
3. **`crates/ibex-vm/src/host.rs` / `vm.rs`:** Expose cold `Vm::clear_pending_microtasks()` (if not already public) so abnormal stops (`Abort`/`OutOfFuel`/`Oom`) purge orphaned Promise reactions without running guest code.
4. **`crates/ibex-compile/src/{lib.rs,debug_info.rs,limits.rs,resolver.rs}`:** Add `CompileOptions::line_offset: i32` applied **strictly to the entry module only** (never imported workspace modules), raw-source line extraction for `CompileDiagnostic::source_line`, and structured `CompileDiagnostic` (`code: "E_RESOLVE"`) on `ResolveError`.
5. **`crates/ibex-web-core/src/{subtle_crypto.rs,compression.rs}`:** Calibrated chunked PBKDF2 fuel + deadline/interrupt polling (bounded by `iterations * ceil(dkLen / hLen)`), host entropy error propagation on `getRandomValues`/`randomUUID`, and incremental `BoundedWriter` memory + fuel caps in `StreamCodec` preventing zip-bomb Rust-heap OOM.
6. **`crates/ibex-seam/src/handle.rs`:** `#[derive(Clone)]` on `SlotEntry<T>` & `HandleTable<T>` and `OpaqueHandleBrand::recover_from_sentinel(vm, sentinel_val)` (verifying `CellKind::Object`, `FLAG_FROZEN`, `FLAG_IMMUTABLE_PROTO`, null prototype, 4 reserved slots, and 0 JS properties — never exposing an unsafe raw `from_shape_id(u32)`).

Hard invariants verified before merge:
- **0 instructions** added to `crates/ibex-vm/src/dispatch.c` (`git diff 94bf5b7 -- crates/ibex-vm/src/dispatch.c` empty).
- **0 new external crates** in `Cargo.lock` (`oxc_*`, `ibex-web-core`, `ibex-seam`, `sha2`, and Unix `libc = "0.2"` are already in workspace `Cargo.lock`).
- **5 blocking checks only** (`build`, `test`, `lint`, `caps`, `ref-check`), staying within the 60s local bar.
- **Every source file ≤ 1,500 lines** (split `sandbox.rs` 1,325 lines & `ibex3-agent.rs` 1,359 lines first; keep `typed_array.rs` 1,466 lines & `snapshot.rs` 1,480 lines under cap).
- **Explicit non-goals reaffirmed:** no JIT, no guest VFS, no bare-specifier npm resolution, no per-value hot-path taint, no runtime compilation of deploy-time preludes (AOT `.ibc` primary), no mid-frame `CallFrame` suspension, and no heavyweight packaged SDK build/test toolchains (contract is verified by golden NDJSON transcripts in `cargo test`, plus thin single-file zero-dependency reference clients in `sdk/`).
- **Scope trade:** `llp/current/` archived implemented LLP 0006/0013.000/0014* symlinks so `0016` + `0016.000`–`0016.005` hold `11 / 15` working-set slots.

## 2. Two-Pass Four-Seat Blind Panel Audit Trail

Both Pass A (gap audit + brainstorm) and Pass B (full 6-RFC review) ran blind across four seats spanning three distinct model families (Seat 5 Grok CLI remained unauthenticated in this environment and was not substituted):
- **Pass A reviews:** [neon](./reviews/0016-agent-vm-remaining-gaps.neon.md) · [fable](./reviews/0016-agent-vm-remaining-gaps.fable.md) · [astra](./reviews/0016-agent-vm-remaining-gaps.astra.md) · [opus](./reviews/0016-agent-vm-remaining-gaps.opus.md)
- **Pass B reviews:** [neon](./reviews/0016-sub-rfcs.neon.md) · [fable](./reviews/0016-sub-rfcs.fable.md) · [astra](./reviews/0016-sub-rfcs.astra.md) · [opus](./reviews/0016-sub-rfcs.opus.md)

### Key Pass B Corrections Incorporated Before Implementation
1. **Live write-through null-prototype session scope (`0016.000`):** Replaced broken copy-in/copy-out + `try/finally` with direct write-through cells `{ v, c }` rooted in `vm.web_slot(3)` (GC-traced, `RealmTemplate`-relocated, `IBS0`-persisted), hygienic outer wrapper `(__ibex$scope, __ibex$in) => { const input = __ibex$in; ... }`, complete cache/prepared-turn keys (including persisted binding names, registry digest, import closure), and monotonic lineage `taint_mask`/`epoch`/`TaskBudget` across rollback + distinct `session_id`/seed on `fork()`.
2. **Resource-safe Web Core & workspace (`0016.001`):** Chunked PBKDF2 polling (`iterations * ceil(dkLen/hLen)`), `BoundedWriter` incremental zip-bomb guard, OS crypto entropy by default (opt-in deterministic crypto RNG for replay/tests), `lockdown_web_core_with_options(vm, config.freeze_global_this)`, transitive null-prototype deep-freeze for preludes (never `Object.freeze(moduleNamespace)`), `compile_with_resolver` + top-level `await` module-promise driving + structured `E_RESOLVE` diagnostics.
3. **Unambiguous async driver, causal replay & crash-safe `EffectLedger` (`0016.002`):** Aligned `EffectClass::{Pure, Read, Idempotent, Effect}` and `AgentTurnReport`; driver owns `HostPromise` creation so `max_in_flight` (count + byte bounded), `ApprovalGate`, and `EffectLedger` work cleanly; resolved virtual-timer vs in-flight-tool race via wall-bounded `recv_next` woken by `Condvar` + journaled `TimerFire`/`ClockAdvance`; purged microtasks on abnormal stop; added write-ahead `EffectSink`, fail-closed `OrphanedCommittedEffects`, and fresh `turn_epoch` after divergence.
4. **Hardened manifests, pre-flight & traces (`0016.003`):** Enforced `TurnGrantPolicy::{All, Only, Manifest}` via `ToolRuntimeState` returning genuine `FLAG_CAP_DENIED` (never revoking prelude `CapSlot`s!); walked both `tools` and `globalThis` across the transitive workspace closure; guarded optional/branching calls as advisory unless `strict_preflight`; rejected reserved/thenable tool segments (`then`, `toJSON`, `__proto__`, `constructor`, etc.) on null-prototype namespaces; guarded OOM census on `!vm.heap.is_corrupt()`.
5. **Unforgeable artifacts & taint hygiene (`0016.004`):** Recovered `OpaqueHandleBrand` from a frozen sentinel in `vm.web_slot(3)` (no `from_shape_id(u32)`); extracted artifact refs out-of-band before `js_to_json` (unforgeable); withheld `sha256` from guest `artifacts.meta()` on tainted/sealed refs (no digest oracle); propagated input-artifact taint onto sink outputs unless `allows_declassify`; enforced immediate per-frame redaction on streaming logs, intrinsic error names, dynamic `vm_frames`, and `TurnTrace`; bound `ToolOutcome::Slab { slab, schema }` with realm-local `RegisteredSlabShape` cache.
6. **Safe `AgentPool`, stepped `Pause`, protocol v1 & allowlist `--sandbox-os` (`0016.005`):** Defaulted `fork_batch` to `EffectMode::StageDryRun` (no N× duplicate writes); used `run_module_stepped`/`call_value_stepped`/`drain_microtasks_stepped_with_fuel` for `InterruptHandle::Pause`; required `is_async` for parked approvals with suspended deadline and separate `requested_args_sha256`/`effective_args_sha256`; split worker into `src/worker/{mod,protocol,io}.rs` with bounded stdin reader and dedicated stdout writer thread; moved FD closing + env scrubbing BEFORE `thread::spawn` (zero Rust 2024 UB!) and upgraded Linux `x86_64` `--sandbox-os` to a `TSYNC` (`ret == 0`) **seccomp-bpf allowlist** blocking x32, `personality`, `pkey_mprotect`, `memfd_create`, `shmat`, `io_uring`, `execve`, `socket`, and `openat`, tested strictly in a child subprocess.

## 3. Six-RFC Implementation Plan (`0016.000`–`0016.005`)

1. **[LLP 0016.000](./0016.000-snippet-core-fast-checkpoints.rfc.md)** — Agent Core Unification, Source-Faithful Oxc Snippet Compiler, Live Session Scope, Fast Checkpoints & `PreparedTurn`
2. **[LLP 0016.001](./0016.001-web-core-preludes-workspace.rfc.md)** — Opt-In Fuel-Bounded Web Core Globals, AOT Pre-Warmed Preludes & In-Memory Virtual Module Workspace
3. **[LLP 0016.002](./0016.002-causal-async-replay-durable-turns.rfc.md)** — Unified Async Driver, Causal Event-Journal Replay, Crash-Safe `EffectLedger`, Cancellation & Concurrency Caps
4. **[LLP 0016.003](./0016.003-capability-manifest-preflight-trace.rfc.md)** — Static Capability Manifests, Pre-Flight Diagnostics, Tool-Surface Scaling, Repair Hints & `TurnTrace` Receipts
5. **[LLP 0016.004](./0016.004-opaque-artifacts-taint-typed-bridge.rfc.md)** — Opaque Host Artifacts (`ArtifactRef`), Taint-on-Read, Explicit-Flow Output Redaction & Zero-Copy Seam Tool Bridge
6. **[LLP 0016.005](./0016.005-agent-pool-approvals-worker-sandbox.rfc.md)** — Tool-Enabled `AgentPool`, Live Approval Gates & Stepped `Pause`/`Resume`, Worker Protocol v1, Allowlist `--sandbox-os` & Zero-Dep Reference Clients

## 4. Measurable Verification Criteria

All checks stay deterministic and within the 5 blocking gates (`build`, `test`, `lint`, `caps`, `ref-check`):
- **Snippet & scope corpus:** multi-line trailing expressions, string-literal directive `"done"`, trailing `// comment`, `{ a, b }` object literal, explicit top-level `return`, `await`, `import`, UTF-16 line-1 syntax errors with exact `(line, col)` and raw `source_line`, balanced & unbalanced wrapper-escape rejection, live write-through closure sync (`let n=0; const bump=()=>++n;` across turns), `const` reassignment `TypeError` vs `const` redeclaration, partial progress across throws and `OutOfFuel`, and rollback + durable `IBS0` restore of closures.
- **Determinism & durability:** live vs replay byte-identical results/events across raced async tools + virtual timers + `AbortSignal.timeout` + seeded RNG; write-ahead `EffectSink` + fail-closed `OrphanedCommittedEffects` + fresh post-divergence `turn_epoch` preventing key collisions.
- **Security & isolation:** guest-forged `Error.stack` cannot spoof `ThrownReport::format_with_stack()`; `FLAG_HOST_ARENA` `transfer()`/`resize()`/`detach` rejected; `TurnGrantPolicy::Manifest` blocks ungranted calls with `FLAG_CAP_DENIED`; unforgeable out-of-band `ArtifactRef` blocks JSON sentinel spoofing; `artifacts.meta()` withholds `sha256` on tainted/sealed entries; sink outputs inherit input-artifact taint; immediate redaction blocks canary leakage in streaming logs/errors/results/traces; Linux `x86_64` `--sandbox-os` allowlist passes full subprocess `run`/`checkpoint`/`rollback`/`OOM`/`cancel` + syscall denial verification.
- **Cross-RFC end-to-end test:** restricted `PreparedTurn` imports a workspace module with top-level `await`, receives a sealed `ArtifactRef`, passes through an amended `ApprovalGate`, commits once via `EffectSink`, and cleanly handles cancellation/replay.
