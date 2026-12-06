# Blind Panel Review — LLP 0017 (Pass A)

## Part 1 — Directional Critique

### 1. Worker-emitted `effectIntent` / `effectOutcome` over NDJSON inverts host authority and is actively unsound under worker crash (Caveat 2.4)
- **The issue:** Caveat 2.4 proposes exposing Rust's `EffectSink` over NDJSON by having `ibex3-agent` emit write-ahead `effectIntent` and `effectOutcome` frames to the host.
- **Why it is fundamental:** In `ibex3-agent`, every tool registered via `initTools` is `ToolDispatchKind::AsyncHost` (`crates/ibex-agent/src/worker/protocol.rs:484`). The sandboxed worker never executes side effects itself — it emits `toolCall` (`protocol.rs:113-153`, already carrying `callId`, `callSeq`, `runGeneration`, `idempotencyKey`, `tool`, `effectClass`, `args`), the **host** executes `spec.handler`, and the host replies with `toolResult`.
  1. `effectIntent` is redundant with `toolCall`: `session/exec.rs:990-1001` calls `sink.record_intent` immediately before `host.submit` on the same FIFO `BoundedStdoutWriter` pipe. The host already receives `toolCall` before any side effect can fire.
  2. `effectOutcome` is **actively unsound**: if the host executes a side-effecting tool, sends `toolResult`, and the worker dies (OOM, seccomp kill, SIGKILL) before processing `toolResult` and emitting `effectOutcome`, a host relying on `effectOutcome` would mark a **known-committed** side effect as `Indeterminate` — even though the host itself ran the tool and holds the authoritative result.
  3. It violates the crate's own core security invariant (`worker/mod.rs:4`, `os_sandbox.rs:14`): the host process is authoritative, not the killable/untrusted worker.
- **What to do instead:** Keep write-ahead durability strictly **host-authoritative**. Add `requestedArgsSha256`, `effectiveArgsSha256`, and `turnEpoch` fields to the existing `toolCall` frame (and `baseStateDigest` / `turnEpoch` to `describe` / `checkpoint` / `runResult`). The host SDK writes `Pending` to its durable store upon receiving `toolCall` (before invoking `spec.handler`) and writes `Committed` / `Failed` immediately when `spec.handler` returns (before sending `toolResult`). Expose only **`resumeRun`** over NDJSON so a freshly restarted worker can replay the host's authoritative receipts via `AgentSession::eval_resuming` without duplicating committed effects.

### 2. `ArtifactRef` over NDJSON is broken mid-turn (`toolCall`), and `IBS0` cannot naively inline or reconstruct `ArtifactStore` (Caveat 2.1 & 2.3)
- **The issue:** Caveat 2 diagnoses artifact persistence and readback as two isolated missing pieces: serializing `artifact_store` in `Checkpoint::to_ibs0_bytes()` and adding an `artifactGet` command for `runResult.resultArtifactId`. That misses deeper structural mismatches across the seam and wire protocol.
- **Why it is fundamental:**
  1. **Mid-turn `toolCall` artifact readback is completely blocked:** When guest JS creates an artifact (`artifacts.fromText` / `artifacts.fromBytes`) and passes it into a host tool (`await tools.upload({ file: art })`), `make_tool_call_frame` (`worker/protocol.rs:133-151`) emits only `{ path, sha256, byteLength, mediaType, taintMaskHex }` — no `artifactId` and no bytes. Meanwhile, `NdjsonTurnBridge::recv_next` (`worker/mod.rs:248-255`) rejects every inbound command except `toolResult`/`cancel`/`abort`/`pause` with `worker_busy`. Even with a top-level `artifactGet`, a host tool handler cannot read bytes of a guest-created artifact during an active turn.
  2. **Handle identity breaks on naive `IBS0` restore:** `ibex-seam/src/handle.rs:17-22, 64-69, 308-341` embeds `(id, generation, tag, account_partition_epoch)` directly inside frozen JS heap slots. `HandleTable` currently has no topology-preserving snapshot/restore API; calling `put()` sequentially on reload invalidates live JS `ArtifactRef`s whenever any slot was closed or `partition_epoch > 1` (e.g. after `reset()`). Separately, `worker/mod.rs:442, 1184-1206` tracks `artifact_handles: HashMap<u64, OpaqueHandleId>` outside `Checkpoint` and never syncs it on `rollback` (or future `importCheckpoint`).
  3. **Size and confidentiality cliff:** `DEFAULT_MAX_TOTAL_ARTIFACT_BYTES` is 64 MiB (`artifacts.rs:38`), while `DEFAULT_MAX_FRAME_BYTES` is 8 MiB (`worker/io.rs:19`). Naively base64-inlining all artifact bytes into `IBS0` blows NDJSON frame limits and exports sealed (`guest_readable: false`) / tainted secret bytes into checkpoint blobs by default.
- **What to do instead:**
  1. Add exact-topology snapshot/restore (`entries` slot index, `generation`, `tag`, `partition_epoch`, `free_list`) to `HandleTable` in `ibex-seam/src/handle.rs`.
  2. In `IBS0` checkpoint envelopes, **separate handle-table topology + metadata manifest from raw blob bytes**: always persist `(slot_id, generation, partition_epoch, sha256, media_type, label, taint_mask, guest_readable, byte_len)`; keep raw blobs external by default (rehydrated from a host `sha256 -> bytes` map on `from_ibs0_bytes` / `importCheckpoint`), with optional bounded inline embedding strictly gated on policy (`include_sealed: false`, respecting `RedactionPolicy` and size cap).
  3. Support read-only `artifactGet` / `artifactReadChunk` **both idle and mid-turn** (inside `NdjsonTurnBridge::recv_next` and `request_approval`), attach the handle's wire ID to `toolCall.artifacts`, and eliminate the drift-prone parallel `artifact_handles` map (address artifacts directly via `ArtifactStore` handle coordinates or rebuild the map atomically on `rollback`/`importCheckpoint`). Note: external blob rehydration also solves `materialize_replay_payload` (`tools/dispatch.rs:1253-1297`) during `resumeRun` when a crashed turn produced artifacts absent from the pre-turn checkpoint.

### 3. TypeScript type-annotation checking in `preflight.rs` breaks `NOT-DOING.md`, and unbound-global checking risks false positives unless anchored to the live `Vm` (Caveat 3.2 & 3.3)
- **The issue:** Caveat 3.2 proposes checking explicit TS annotations (`const count: number = "abc"`, `function f(x: string): number`, `interface Req { path: string }`), while Caveat 3.3 assumes a hardcoded closed set of globals (`ES2024` + `WebCoreProfile` + ...).
- **Why it is fundamental:**
  1. Checking `interface` object literals and function parameter/return annotations immediately drags `ibex-agent` down the `tsc` slope (type aliases, unions, optional fields, `extends`, `as` casts, narrowing, workspace-imported types) — directly undermining the non-goal in §1 and `rules/NOT-DOING.md`. Worse, it solves the wrong problem: LLMs rarely write `const count: number = "abc"`; they write `const req = { path: 123 }; await tools.fs.read(req)` (which JSON Schema validation already catches once 1-hop `const` propagation is added) or typo identifiers / forget `await`.
  2. Hand-maintaining a static ES2024 + WebCore global allowlist in `preflight.rs` will drift from `ibex-vm` / `ibex-web-core` and trigger false-positive compile rejections on legitimate globals. Moreover, when `freeze_global_this == false` (`--no-freeze-global`, `bin/ibex3-agent.rs:37`), `globalThis` is **not** closed because prior turns or modules can install globals dynamically.
- **What to do instead:** Cut TS type-annotation checking completely (if a host wants full TS checking, it can run `tsc --noEmit` / `tsgo` externally against `emit_dts()`). For unbound-identifier detection, snapshot the **actual locked-down `Vm`'s `globalThis` own keys once at realm boot** (zero drift by construction), downgrade or disable `E_UNBOUND_IDENT` when `freeze_global_this == false`, skip `typeof x` and guarded branches (`try`/`if`/`&&`/`?.`), and pair diagnostics with Levenshtein did-you-mean against in-scope locals, imports, and persisted bindings.

### 4. Unconditional `PR_SET_PDEATHSIG(SIGKILL)` is a multi-threaded host footgun, and macOS already has a live `--sandbox-os` + Web Crypto bug missed by the audit (Caveat 1)
- **The issue:** Caveat 1 proposes adding `PR_SET_PDEATHSIG(SIGKILL)` on Linux so workers die promptly if a Python/Node parent receives `SIGKILL`, while framing macOS purely as a weak-confinement limitation.
- **Why it is fundamental:**
  1. On Linux, `prctl(PR_SET_PDEATHSIG, SIGKILL)` fires when the **spawning thread** exits — not the parent process. In multi-threaded Python (`ThreadPoolExecutor`), Rust (`tokio`), or Go hosts where a worker may be spawned from a pooled/request thread that later retires, unconditional `PR_SET_PDEATHSIG(SIGKILL)` will spuriously kill healthy live `ibex3-agent` workers. Meanwhile, `BoundedStdinReader` (`worker/io.rs:50-76`) already runs a dedicated reader thread holding `InterruptHandle`, which wakes immediately when parent death closes stdin — it simply fails to call `interrupt.request_abort()` on EOF (`io.rs:66, 73`).
  2. There is an active macOS bug on `HEAD`: `session/mod.rs:1130-1137` (`fill_os_random_bytes`) opens `/dev/urandom` on non-Linux Unix, while `os_sandbox.rs:167-174` sets `RLIMIT_NOFILE = 0` under `--sandbox-os=auto`. On macOS, combining `--sandbox-os` with `--web-core=crypto` breaks `crypto.getRandomValues` / `crypto.randomUUID` with `EMFILE` — even though `crates/ibex-vm/src/host.rs:234-249` already implements FD-free `arc4random_buf` for Apple/BSD.
- **What to do instead:**
  1. Do **not** install `PR_SET_PDEATHSIG(SIGKILL)` unconditionally. Add `--abort-on-stdin-eof` (passed automatically by the interactive Python/TS SDKs, left off for `echo ... | ibex3-agent` batch piping) so `BoundedStdinReader` calls `interrupt.request_abort()` on stdin EOF (and `BoundedStdoutWriter` aborts on broken pipe) — giving instant, cross-platform (Linux + macOS) parent-death preemption with zero thread-exit footguns.
  2. Fix `session/mod.rs:1130-1137` to use `arc4random_buf` on Apple/BSD (reusing `ibex-vm`'s pattern) and verify it in `--selftest`.

### 5. Structural-budget collisions and factual baseline drift require pruning and splitting before authoring sub-RFCs (`rules/RULES.md`, Caveat 2.5, Caveat 4)
- **The issue:** LLP 0017 plans a 4-track sub-RFC program (`0017.000`–`0017.00x`) on top of stale baseline claims and exhausted repo budgets.
- **Why it is fundamental:**
  1. **Stale audit claim:** Caveat 2.5 asserts the worker exposes *none* of `emit_dts()`, `emit_dts_filtered()`, `environment_card()`, and `bindings()`. On `HEAD`, `worker/mod.rs:473-489` (`describe`) **already returns** `environmentCard`, `dts`, `workspaceModules`, and `webCore` (`protocol.rs:490-548`), and `initTools` (`worker/mod.rs:558`) also returns `dts`. Only `bindings`, filtered `.d.ts`, and `getModule` are missing.
  2. **Hard `caps.mjs` cliffs (`rules/RULES.md`):** `llp/current/` is already at **13 / 15** documents (adding 3+ sub-RFCs fails CI unless completed `0016*` docs are archived first). `worker/mod.rs` is at **1,375 / 1,500 lines** and `snippet.rs` is at **1,385 / 1,500 lines** — adding new commands or AST analyses without splitting breaks the 1,500-line cap immediately.
  3. **Zero-new-crates constraint on `ibex3c --emit-dts`:** `Cargo.lock` contains `oxc_parser`/`oxc_ast`/`oxc_semantic`, **not** `oxc_isolated_declarations` or `oxc_codegen`. Treating `ibex3c` as a general `.d.ts` generator or shipping built-in helper preludes risks growing a second compiler + stdlib against `rules/NOT-DOING.md`.
- **What to do instead:** Archive landed `0016*` documents out of `llp/current/`, split `worker/mod.rs` (command dispatch vs turn bridge) up front, and consolidate LLP 0017 into **3 focused sub-RFCs** rather than 4–5 sprawling ones.

---

## Part 2 — Directional Decisions & Brainstorm

### Q1. Prioritization & Scope Cut
Archive `0016` / `0016.000`–`0016.005` from `llp/current/` first, then execute **3 tight sub-RFCs**:

1. **`0017.000` — Durable Worker Protocol, Artifact Continuity & Host-Authoritative Resume (Highest impact):**
   - Fix `HandleTable` topology snapshot/restore + `IBS0` artifact manifest (with external blob rehydration & sealed-artifact redaction).
   - Split `worker/mod.rs`; add `exportCheckpoint`/`importCheckpoint`, mid-turn + idle `artifactGet` (chunked), `resumeRun` (with `requestedArgsSha256`/`effectiveArgsSha256`/`turnEpoch` on `toolCall`), `bindings`, `check` (dry pre-flight), `getModule`/`putModules`, and `heartbeatMs`.
   - Wire Python & TS SDK helpers (including host-side WAL/ledger example + `--abort-on-stdin-eof`).
2. **`0017.001` — Cross-Platform OS Confinement & Offline BPF Verification (High impact for production Linux ARM & macOS dev loops):**
   - Arch-parameterized Linux seccomp-bpf builder (`x86_64` + `aarch64`) with jump-patching + pure-Rust cBPF verifier unit test running both tables in `cargo test`.
   - `RLIMIT_FSIZE=0`, `RLIMIT_MEMLOCK=0`, `--abort-on-stdin-eof` (replacing `PR_SET_PDEATHSIG`).
   - Fix macOS `/dev/urandom` vs `RLIMIT_NOFILE=0` bug (`arc4random_buf`) + honest macOS hardening (`PT_DENY_ATTACH`, `RLIMIT_NPROC=0` if selftest-clean, optional SDK `sandbox-exec` launcher).
3. **`0017.002` — High-Precision Zero-False-Positive Pre-Flight & Self-Describing Preludes (High agent ergonomics ROI, small code footprint):**
   - Combine Caveats 3 & 4 into one focused RFC: 1-hop `const` propagation into `tools.*`, live-realm-anchored unbound-identifier typo diagnostics, local/workspace `async` missing-`await` warnings, workspace import export-name validation, `PreludeModule` optional `.d.ts` + automatic runtime export introspection on `globalThis.prelude` + minimal annotated-export `ibex3c --emit-dts`.

**Explicitly cut / defer:**
- **CUT:** TypeScript type-annotation checking (`interface`, function param/return checks) in `preflight.rs`.
- **CUT:** Worker-emitted `effectIntent` / `effectOutcome` NDJSON frames.
- **CUT:** Bundled built-in helper preludes (CSV, diff, templates, stats) inside `ibex3`.
- **CUT:** Unconditional `PR_SET_PDEATHSIG(SIGKILL)` and `sandbox_init(3)` as a `--sandbox-os=strict` claim on macOS.
- **DEFER:** Guest-callable `globalThis.progress(...)` / `emit(...)` ambient API.

### Q2. Cross-Platform OS Sandboxing (Caveat 1)
- **Linux (`x86_64` + `aarch64`):**
  - **Yes** to `AUDIT_ARCH_AARCH64` (`0xc000_00b7`) + asm-generic syscall table (handling `aarch64` differences: no `x32` check, no legacy `poll`/`epoll_wait` — use `ppoll`/`epoll_pwait`, etc.).
  - **Yes** to an arch-parameterized `SyscallTable` + structured jump-patching helper (eliminating hand-counted `jf = 7`) + a ~80-line pure-Rust cBPF interpreter/verifier test that executes **both** `x86_64` and `aarch64` programs on every `cargo test` run (cross-checking constants with `const _: () = assert!(...)` against `libc::SYS_*` on native targets).
  - **Yes** to `RLIMIT_FSIZE=0` and `RLIMIT_MEMLOCK=0`.
  - **No** to unconditional `PR_SET_PDEATHSIG(SIGKILL)` (multi-threaded parent-thread-exit trap). Use `--abort-on-stdin-eof` -> `interrupt.request_abort()` in `BoundedStdinReader` + broken-pipe abort in `BoundedStdoutWriter`.
- **macOS (`aarch64` / `x86_64`):**
  - First fix `session/mod.rs:1133` (`fill_os_random_bytes`) to use `arc4random_buf` on Apple/BSD so `RLIMIT_NOFILE=0` doesn't break `--web-core=crypto`.
  - Inside `ibex3-agent`, apply `RLIMIT_CORE=0`, `RLIMIT_FSIZE=0`, `RLIMIT_NOFILE=0`, `ptrace(PT_DENY_ATTACH, 0, 0, 0)` (when `--sandbox-os` is active), and verify `RLIMIT_NPROC=0` in `--selftest` (blocks `fork`/`posix_spawn` for the worker without affecting sibling host processes).
  - **Do not** build `--sandbox-os=strict` around deprecated private `sandbox_init(3)`. Keep `--sandbox-os=strict` failing closed on macOS unless an external OS boundary is present, and report `"posix-basic"` (or `"macos-basic"`) honestly in `sandboxOsLevel`.
  - If stronger local macOS confinement is wanted for developer loops, offer an **opt-in host-side `sandbox-exec` wrapper** in the Python/TS SDKs (`sandbox_os="macos-seatbelt"` launching `/usr/bin/sandbox-exec -p <strict-deny-default-sbpl> ibex3-agent ...`), keeping the deprecated Apple surface completely outside the Rust binary and easy to delete if Apple ever removes `sandbox-exec`.

### Q3. Durable Worker Lifecycle, `IBS0` ArtifactStore, `artifactGet`, Resume & Progress (Caveat 2)
- **`ArtifactStore` in `Checkpoint::to_ibs0_bytes()`:**
  - Persist exact `HandleTable` topology + per-handle metadata (`slot_id`, `generation`, `tag`, `partition_epoch`, `sha256`, `media_type`, `label`, `taint_mask`, `guest_readable`, `byte_length`) inside the `IBS0` envelope — **not** raw 64 MiB base64 blobs by default.
  - Default mode: **external content-addressed blob manifest + host rehydration** (`from_ibs0_bytes_with_blobs(bytes, &blob_resolver, ...)`). Provide an explicit opt-in `InlineArtifacts { max_total_bytes, include_tainted, include_sealed }` policy where `include_sealed: false` and `include_tainted: false` are the defaults so exporting a checkpoint never silently exfiltrates sealed or tainted secrets. If a missing blob is dereferenced after restore without rehydration, fail deterministically with a clear host error rather than dangling/corrupted slot resolution.
- **`artifactGet` & mid-turn readback:**
  - Add `artifactGet` (with optional `offset`/`maxBytes` chunked readback, capped below `maxFrameBytes`) and allow it **both idle and during an active turn** inside `NdjsonTurnBridge::recv_next` and `request_approval`.
  - Include the wire `artifactId` in `toolCall.artifacts` so host tool handlers can immediately pull bytes for guest-created `ArtifactRef`s without waiting for turn completion.
- **Minimal crash-safe NDJSON resume wire surface:**
  - **No** `effectIntent` / `effectOutcome` frames.
  - Add `requestedArgsSha256`, `effectiveArgsSha256`, and `turnEpoch` to `toolCall` (and `baseStateDigest`, `turnEpoch` to `describe` / `checkpointResult` / `exportCheckpointResult` / `runResult`).
  - Add **`exportCheckpoint` / `importCheckpoint`** (chunked or base64 envelope + optional external blob rehydration via `artifactPut` prior to import, or `blobs` map).
  - Add **`resumeRun`**: `{ type: "resumeRun", id, code, filename, ledger: { sessionId, turnEpoch, baseStateDigest, entries: [...] }, replayReads?, divergencePolicy?, ...runOptions }`, mapping directly onto `AgentSession::eval_resuming`.
- **Mid-turn progress / keepalive:**
  - **Do not** add a new `globalThis.progress(...)` guest hook.
  - Add opt-in worker-originated **`heartbeat`** frames (`heartbeatMs` on `run`, e.g. emitted every N ms during stepped execution and host waits with `{ type: "heartbeat", runId, fuelSpent, elapsedMs, inFlightCalls, waitingOnHost }`) to keep orchestrator watchdogs alive automatically without guest cooperation or taint risk.
  - Leave UI status updates to existing `streamLogs` (already redaction-safe and backpressure-bounded) or a host-registered `Pure` tool.

### Q4. Exact Sweet Spot for Static Pre-Flight Precision (Caveat 3)
Keep pre-flight strictly **sound, fast (single Oxc parse), and zero-false-positive**:
- **Build:**
  1. **1-hop intra-procedural `const` propagation** (immutable `const` primitives, arrays, and object literals with no mutation/alias escape) feeding existing `validate_json_schema_tri` on `tools.*(...)` calls. (Reject mutating `req.path = ...` conservatively -> downgrade that field to `Unknown`.)
  2. **Live-realm-anchored unbound identifier diagnostics:** capture `globalThis` own keys once at locked-down realm boot (`freeze_global_this == true`), plus lexical/import/persisted bindings via `oxc_semantic` and `arguments` inside non-arrow functions. Emit `E_UNBOUND_IDENT` (downgraded to warning when guarded or `freeze_global_this == false`, skipped under `typeof`) with Levenshtein did-you-mean against visible locals, persisted bindings, and globals.
  3. **Local & workspace `async function` `W_MISSING_AWAIT` (advisory warning only):** check calls to local `async function` / `const f = async (...) =>` and exported `async function`s in resolved workspace modules when the result is immediately property-accessed (other than `.then`/`.catch`/`.finally`) or used in arithmetic/template interpolation.
  4. **Workspace import export-name check & `prelude.<name>.<export>` check:** flag `import { nonExistent } from "./util.ts"` and unknown `prelude.<name>` / `prelude.<name>.<member>` at 0 fuel using already-parsed exports / live prelude metadata.
  5. **Stateless `check` method & NDJSON command** (and include `preflightDiagnostics` + `declaredBindings` on `prepareResult`).
- **Explicitly skip:** All TypeScript type-annotation checking (`const x: T`, `interface`, function param/return annotations), control-flow narrowing, and inter-procedural dataflow.

### Q5. Self-Describing AOT Preludes & Built-In Helpers (Caveat 4)
- **Self-describing preludes (two-tier, zero-drift):**
  1. **Always-on runtime baseline (zero toolchain coupling):** `install_aot_preludes` (`web_core.rs:247-263`) already inspects every own enumerable export on the module namespace. Record `(export_name, kind: fn(arity) | value)` during boot so `emit_dts()`, `environment_card()`, and `preflight.rs` **always** see `globalThis.prelude.<name>.*` even for bare `.ibc` files with no companion `.d.ts`.
  2. **Optional companion `.d.ts`:** Add `pub dts: Option<String>` to `PreludeModule` and `--prelude-dts <name>=<path.d.ts>` (plus auto-detecting `<path>.d.ts` sibling of `--prelude-ibc` if present, before Stage 1 FD close). When present, `emit_dts()` wraps/emits the rich typed declarations under `declare const prelude: { readonly <name>: { ... }; };` and falls back to the runtime export list when absent.
  3. **`ibex3c --emit-dts <out.d.ts>`:** Keep it deliberately **tiny and honest** (no new crates in `Cargo.lock`). Use the already-parsed Oxc AST + source-span slicing to emit top-level `export function` / `export const` / `export interface` / `export type` / `export class` signatures when explicitly annotated, falling back to `unknown` (with a compiler warning) on unannotated exports rather than attempting type inference. Do **not** couple `ibex3c` to `ibex-agent` or `globalThis.prelude` naming — `ibex3c` emits standard module `.d.ts`, and `ibex-agent` wraps it into `declare const prelude`.
- **Built-in helper preludes:** Ship **zero** built-in helper preludes in `ibex3` / `ibex3-agent`. Shipping CSV/diff/template/stats bundles crosses `rules/NOT-DOING.md` into maintaining a standard library forever. At most keep 1–2 tiny fixture `.ts` files under tests/examples to prove the `ibex3c --emit-dts` -> `ibex3-agent --prelude-ibc` pipeline end-to-end.

### Q6. Wild-Card Brainstorm (0 `dispatch.c` edits, 0 new crates, strict `NOT-DOING.md`)

1. **Bounded Structural JSON Inspection on `ArtifactRef` (`artifacts.jsonOutline` & `artifacts.jsonSelect`)**
   - **Problem:** Real MCP/REST tools frequently return multi-megabyte **minified single-line JSON** as an `ArtifactRef`. Today `artifacts.lines()` and `artifacts.grep()` (`artifacts.rs:399-408`) are strictly line-oriented and break completely on minified JSON, while `artifacts.text()` caps at 256 KiB (`DEFAULT_MAX_ARTIFACT_READ_BYTES`), causing `JSON.parse()` to fail — leaving agents stuck on the single most common large tool output format.
   - **Design:** Reuse the existing zero-dependency JSON parser in `crates/ibex-agent/src/json.rs` (streaming/bounded traversal directly over `ArtifactHandleRecord.bytes`) to expose two fuel-charged, taint-on-read, `guest_readable`-enforced methods:
     - `artifacts.jsonOutline(ref, { maxDepth?, maxKeys? })`: returns a compact structural skeleton (field names, value types, array lengths, sample scalar previews) in <2 KiB without allocating the JSON into the JS heap.
     - `artifacts.jsonSelect(ref, pointer, { offset?, limit?, fields? })`: resolves an RFC 6901 JSON Pointer (e.g. `"/items"`) and paginates array slices / projects fields directly from host bytes under `max_read_bytes`.
   - **Leverage:** Lets an LLM query a 50 MiB JSON API dump cleanly inside a 16 MiB JS heap in 2 turns with zero OOMs.

2. **Zero-TOCTOU `plan()` → `commitPlan()` Promotion**
   - **Problem:** Today `AgentSession::plan()` (`session/mod.rs:730`) runs `Read` tools live, stages `Effect` tools, and rolls back the heap. When a human or policy approves the staged plan and the host runs the turn for real, every `Read` tool executes a **second time** — wasting latency/quota and creating a TOCTOU window where changed read results cause different effects than those approved.
   - **Design:** Reuse `Checkpoint` + `EffectLedger` + `ResumeState(replay_reads = true)` already in `ibex-agent`. `plan()` returns a `PlanHandle` holding `(pre_plan_checkpoint, read_receipts, staged_effect_digests)`. `commitPlan(plan_id)` restores the ~33 µs pre-plan checkpoint, replays recorded `Read` receipts deterministically without re-calling read tools, asserts every live `Effect` matches the approved `staged_effect_digests` (failing closed with `plan_diverged` otherwise), and executes only the approved effects.
   - **Leverage:** Turns `ibex3`'s fast checkpoints + effect ledger into cryptographically bound preview-and-commit transactions for high-stakes agents (~150 lines of leaf Rust).

3. **Inert Hidden-Class `.d.ts` for Persisted Session Bindings + Optional `resultSchema` Gate with ~33 µs Rollback**
   - **Problem:** In multi-turn stateful sessions, `emit_dts()` omits persisted `__ibex$scope` variables, so LLMs forget exact property shapes from Turn 1 and waste Turn 2 on `TypeError` / `undefined` lookups. Separately, hosts using Code Mode for structured extraction have no built-in return-shape gate.
   - **Design:**
     - Using `ibex-vm`'s existing inert shape inspection (`shapes.own_keys_in_order`, `read_own_slot`), synthesize compact ambient declarations for persisted session bindings (sampling `arr[0]`'s hidden-class `ShapeId` in O(1), redacting values when tainted, e.g. `declare const rows: Array<{ id: number; status: string }>; // len=412`) and expose via `bindings` / `describe`.
     - Add optional `resultSchema` (JSON Schema) + `rollbackOnInvalidResult: bool` on `TurnOptions` / `run`, reusing `validate_json_schema` + ~33 µs `Checkpoint` rollback so schema-invalid turn results return an actionable schema error with zero session-state corruption.
