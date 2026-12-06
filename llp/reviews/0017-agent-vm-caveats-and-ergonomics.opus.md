# Blind panel review: LLP 0017 (agent VM caveats and ergonomics)

I only read files; nothing was edited. Line references are to `HEAD` (`67a7e5d`).

## Part 1 — Directional critique

### 1. Idempotency keys don't identify one logical effect, so the durable-worker design has nothing safe to build on

- **The issue:** The key is `sha256(session_id|branch_id|turn_epoch|call_seq|tool|args_sha)` (`crates/ibex-agent/src/tools/dispatch.rs:373-381`).
  - `begin_turn` resets `next_seq = 1` on every turn (`tools/mod.rs:507`).
  - Each turn bumps only `run_generation` (`session/exec.rs:126-133`). `turn_epoch` starts at 1 (`tools/mod.rs:473`). It only moves on resume-divergence, rollback, reset or pool rebind (`dispatch.rs:262/299/304`, `checkpoint.rs`).
  - So in a stateful session, turn 1 and turn 2 that both start with `tools.counter.increment({})` get **the same key**.
  - `Checkpoint` and its IBS0 envelope don't carry `turn_epoch` at all (`checkpoint.rs:9-25`, `43-151`). An exported and re-imported session restarts at epoch 1, so its keys collide with every key from before the crash.
- **Why it's fundamental:** Every Caveat 2 recovery idea assumes one key means one logical effect: host dedupe, `resumeRun`, and downstream Stripe-style idempotency. With that assumption broken, a resume can silently swallow a legitimate new effect. That's worse than duplicating one.
- **What I'd do instead:** Make this the first sub-RFC.
  - Add a per-committed-turn ordinal to the key and persist it in the envelope.
  - Retries of the same turn from the same checkpoint reuse that ordinal. Every new turn gets a fresh one.
  - That rule is what makes both dedupe and resume correct.

### 2. `effectIntent` / `effectOutcome` frames duplicate what the host already has

- **The issue:** The host runs every tool. Each `toolCall` frame already carries `idempotencyKey`, `callSeq`, `tool` and `args` before dispatch (`worker/protocol.rs:113-153`). `toolResult` is the outcome. The SDK sits exactly where a write-ahead log belongs: just before `spec.handler(...)` (`sdk/python/ibex3_agent.py:437-438`). The worker's own doc comment says the host is authoritative across respawns (`worker/mod.rs:4-5`).
- **Why it's fundamental:** New worker→host frames add protocol surface for information the host already holds. They also put the ledger on the side that crashes.
- **What I'd do instead:**
  - No new outbound frames.
  - Fix issue 1.
  - Add one input field, `run.resumeLedger`, that routes into the existing `eval_resuming`, which already has the fail-closed divergence logic.
  - Give each SDK a small pluggable ledger store keyed by `idempotencyKey`.
  - Also question the goal itself. Turns are capped at 300 s, and the next turn is written by a model. For LLM agents, "roll back to the pre-turn checkpoint and tell the model what committed" is often a better default than transparently re-running the turn. Keep the resume path for infrastructure failures (see the wild card in Q6).

### 3. Exporting IBS0 checkpoints over NDJSON crosses a trust boundary that LLP 0016.000 explicitly fenced off

- **The issue:** LLP 0016.000 (around line 78) says the envelope is "documented strictly as trusted host storage (never accepted blindly from untrusted peers)". The worker is sandboxed precisely because it may be compromised, so its exported bytes are untrusted-peer output.
  - The envelope carries `taintMaskHex`, and `from_ibs0_bytes` trusts it (`checkpoint.rs:78-81`, `255-260`). A compromised worker can zero its taint, and the next worker inherits clean state. That is taint laundering.
  - The proposed "inline artifact store" makes this worse: every checkpoint becomes a blob that carries secrets.
- **Why it's fundamental:** This changes the trust class of a binding, implemented spec without saying so. It also decides the answer to the `ArtifactStore` question.
- **What I'd do instead:**
  - Amend LLP 0016.000 explicitly.
  - Run import inside the worker, after Stage 3.
  - Make host-held taint high-water mark, budget and turn ordinal authoritative on import (OR them with, or override, the envelope values).
  - Never put artifact bytes in the envelope; store a manifest keyed by sha256 and have the host rehydrate (details in Q3).
  - Interim fix for the real Rust bug: `to_ibs0_bytes()` should **return an error** when the artifact store is non-empty. Failing loudly beats leaving dangling handles.
  - Alternative to consider: event-sourced durability using the existing `ReplayBundle` chain. It never deserializes worker heap bytes and makes the artifact question disappear.

### 4. Part of the "verified" audit is wrong, and it misses the cap that bites first

- **Already exists today:**
  - `describe` returns `environmentCard`, `dts` and `workspaceModules` (`worker/mod.rs:473-489`, `protocol.rs:490-548`).
  - `initToolsResult` returns `dts` (`mod.rs:553-560`).
  - `runResult` returns `preflightDiagnostics` and `manifest` (`protocol.rs:298-312`).
  - So Caveat 2.5's "the worker exposes none of them over NDJSON" is false.
- **What the audit misses:** `worker/mod.rs` is **1,375 / 1,500 lines**. The proposed commands won't fit.
  - Also, `impl PauseHandler for NdjsonTurnBridge` (`mod.rs:369-416`) appears to be dead. The run path passes the near-duplicate `NdjsonPause` (`mod.rs:973-1050`).
- **Why it's fundamental:** The sub-RFC list is generated from this inventory.
- **What I'd do instead:**
  - The first commit of any worker work splits the command dispatcher out of `mod.rs` and deletes the dead impl.
  - Caveat 2.5 shrinks to: options on `describe` (a grant filter that calls `emit_dts_filtered`, plus `bindings()`); `preflightDiagnostics` and `declaredBindings` on `prepareResult`; and `prepare {retain:false}` in place of a new `check` command.

### 5. The proposed lifecycle hardening uses the wrong tools, and the real bug is one line

- **The real bug:** When the stdin reader hits EOF, it queues `Eof` but never calls `interrupt.request_abort()` (`worker/io.rs:64-75`). A compute-bound turn therefore runs until fuel or timeout runs out, up to 500M fuel or 300 s.
- **Why the proposed tools are wrong:**
  - `PR_SET_PDEATHSIG` is Linux-only and racy.
  - It fires when the *thread* that spawned the worker exits. A Python `ThreadPoolExecutor` or a Node worker thread that spawns the worker would cause spurious SIGKILLs.
  - `RLIMIT_FSIZE=0` would SIGXFSZ-kill a worker whose stdout is redirected to a regular file, e.g. `ibex3-agent > out.ndjson`.
  - `RLIMIT_MEMLOCK=0` adds nothing; `mlock` is already outside the allowlist.
  - `PT_DENY_ATTACH` blocks debuggers; it doesn't confine the worker.
- **What I'd do instead:**
  - On EOF, call abort. Optionally also treat a hang-up on fd 1 as parent death.
  - This works on Linux and macOS and has no thread-lifetime footgun.
  - The cost: one-shot batch piping like `cat cmds | ibex3-agent` will abort runs in progress. That's acceptable before 1.0, or it can sit behind a flag.

## Part 2 — Directional decisions and brainstorm

### Q1. Build, cut, defer

**Build, in this order:**

| Sub-RFC | Contents |
|---|---|
| 0017.000 Correctness | Per-turn ordinal in the idempotency key, persisted in the checkpoint; `to_ibs0_bytes` fails when artifacts are present; EOF triggers abort. Small changes that fix real bugs. |
| 0017.001 Worker durability | Split the dispatcher; `artifactGet`; `exportCheckpoint` / `importCheckpoint` with host-authoritative scalars and an artifact manifest; `run.resumeLedger`; SDK ledger store. |
| 0017.002 Pre-flight | Unbound identifiers; non-escaping const-literal propagation; floating and missing `await`. Details in Q4. |
| 0017.003 Signatures | One export-signature summarizer shared by workspace modules and preludes. |
| 0017.004 Linux sandbox | Label-based BPF builder, interpreter test, aarch64 table. |
| 0017.005 macOS Seatbelt | Separate RFC; its self-test can only run asynchronously on a macOS runner. |

**Cut:**
- `effectIntent` / `effectOutcome` frames
- Guest `progress()` and keepalive
- `putModules`, `getModule` and `listModules`. NDJSON already pipelines, the host already holds the sources, and the module list is in `describe`.
- Checking TS annotations
- `RLIMIT_FSIZE` / `RLIMIT_MEMLOCK`
- `PT_DENY_ATTACH`
- A host-side `sandbox-exec` launcher
- Curated helper preludes

**Defer:** `PDEATHSIG`, as opt-in only and only if EOF/hang-up detection proves insufficient in the field.

### Q2. Cross-platform OS sandboxing

**Linux:** Yes to aarch64 and to a verifier, but change how the filter is built.

- **Builder:** Build the filter with symbolic labels that resolve jump offsets, so hand-counted `jf = 7` disappears as a bug class.
- **Syscall tables:** Keep per-arch syscall-number tables as the project's own constants, not `libc::SYS_*`.
  - `libc`'s constants are compiled per target, so the aarch64 table can't even build on an x86_64 host.
  - That undercuts the LLP's "verify offline with `cargo test`" claim.
- **Interpreter:** About 50 lines of classic BPF (`LD|W|ABS`, `JEQ`/`JGE`/`JSET` with immediate operands, `RET`), plus a test matrix:
  - every allowlisted syscall → ALLOW; every kill-listed one → KILL;
  - `PROT_EXEC` or a non-zero high word on `mmap`/`mprotect` → EPERM;
  - `tgkill` on another process → EPERM;
  - wrong architecture → KILL; the x32 bit → KILL (x86_64 only);
  - every path ends in `RET`, and jumps only go forward.
- **aarch64 specifics:** Use `AUDIT_ARCH_AARCH64`. There is no x32 check. AArch32 is rejected by the architecture check. Use `ppoll`/`epoll_pwait`; there is no `poll`, `epoll_wait` or `open`.

**macOS:**
- Call `sandbox_init` in-process. Declare it with an `extern "C"` from libSystem, so no new crate is needed.
- Use a static deny-by-default SBPL profile compiled into the binary, applied at Stage 3. Seatbelt is process-wide, so it covers the I/O threads that already exist.
- Allow only what the self-test proves is necessary.
- Report the level as `macos-seatbelt`. `strict` on macOS means the profile was applied **and** the self-test probes (socket, file open, fork/exec) fail. If Apple ever removes the API, `auto` degrades honestly and `strict` fails loudly — the right failure mode.

**Rejected options:**
- An SDK `sandbox-exec` launcher: deprecated CLI, the policy is duplicated across two SDKs, spawning the binary directly bypasses it, and the worker can't report its level honestly.
- `PT_DENY_ATTACH`: blocks debuggers, doesn't confine the process.

### Q3. Durable workers, `ArtifactStore`, `artifactGet`, resume, progress

**ArtifactStore in IBS0:**
- The envelope stores a manifest, never bytes: `{handleId, sha256, byteLength, mediaType, label, taintMaskHex, guestReadable, origin}`.
- On import, the host supplies blobs by sha256, either through the existing `artifactPut` or a mapping passed to import.
- **Sealed artifacts:** the host put them in, so it already has the bytes.
- **Tainted guest-created artifacts:** the SDK's `export_checkpoint()` fetches them with `artifactGet` and stores them in the host's blob store.
- Taint in the manifest is only a hint; the host's high-water mark wins. Size caps belong to the host's blob store, not the envelope.

**`artifactGet`:**
- Shape: `{artifactId, offset?, length?}` returning `bytesBase64`, `sha256`, `taintMaskHex`, `guestReadable`.
- Chunked with a bounded length per frame.
- Not gated on `guestReadable`; that flag protects against the guest, and the host is trusted.

**Crash-safe resume:**
- `toolCall` is the intent and `toolResult` is the outcome; the SDK persists each one around the handler call.
- The only wire addition is `run.resumeLedger`, which goes to `eval_resuming`.
- Prerequisite: Part 1, issue 1.

**Progress and keepalive:** Cut.
- The worker already enforces `timeoutMs ≤ 300 s` and the host knows that deadline.
- Slow host tools run in the host, so the host already knows when they're slow.
- A heartbeat thread would keep beating while the interpreter is stuck, so it proves nothing. The existing `pause` command returns a `paused` frame with `frames` and `fuelSpent`, which is a real liveness probe with a stack.
- Guest progress already has a channel: `console.info` with `streamLogs`. A new global costs prompt tokens, and models won't call it reliably.

### Q4. Pre-flight sweet spot

**Principle:** Flag only what is provably wrong under JS semantics, against a closed environment *derived from the live VM*. Never infer types.

**Build:**
- **Unbound identifiers (`E_UNBOUND_IDENTIFIER`):**
  - Covers unresolved `oxc_semantic` references, excluding `typeof` operands.
  - The allowed set is the live realm's own global keys, enumerated per turn (not a hand-written list, which would drift and produce false positives — this matters under `--no-freeze-global`), plus persisted bindings.
  - Today only `absent_global_hint` matches fire (`preflight.rs:319-337`), so typos like `resutls` slip through.
  - Make it an Error when unguarded, reusing `is_guarded_or_optional`, with a did-you-mean suggestion.
- **Const-literal propagation:** Only for a `const` initialized by an object or array literal, where every other reference is a read that doesn't escape (no writes, not passed elsewhere, not spread).
- **Missing `await` on local/imported async functions:**
  - Flag only where the current check already looks (`preflight.rs:656-681`), plus one hop: `const x = asyncFn(); x.map(...)`.
  - **Never** flag `const data = fetchHelper()` on its own. The LLP's own example is the standard concurrency idiom: `const a = f(), b = g(); await Promise.all([a, b])`.
- **Floating tool call:** Add a warning for `tools.x(...)` used as a bare statement. Dangling calls are cancelled at turn end (`cancelledDanglingCalls`), so the effect silently never happens. This is high-value and has essentially no false positives.

**Cut:** Checking TS annotations. Anything beyond literal-to-primitive mismatches needs interfaces, aliases, generics and the ambient `.d.ts` resolved — that's `tsc`. The literal subset is rare in real model output.

**Gate:** Zero new Errors on a corpus of turns that currently pass. That's a test, not a sixth check.

### Q5. Self-describing preludes, and kit or no kit

**Signatures: yes, but as one summarizer for workspace modules and preludes.**
- Workspace modules currently emit export *names* only (`workspace.rs:247-266`). The model's own helpers are the bigger win.
- Neither `oxc_codegen` nor `oxc_isolated_declarations` is in `Cargo.lock`. So slice source spans of exported declarations instead:
  - function headers up to the body;
  - annotated `const`/`let`;
  - `type` and `interface` declarations verbatim.
- `ibex3c` rejects unannotated exported consts (isolated-declarations discipline).
- Build the signatures at `ibex3c` time, as the "nothing generated at runtime" rule requires. Embed them in the prelude artifact and cover them with `digest()`; don't ship a sidecar `.d.ts` that could be paired with the wrong `.ibc`.
- Feed the signatures into `emit_dts` and into the unbound-member check.

**Kit: zero built-in helper preludes.** Keep one test-fixture prelude that exercises the format. Every prelude:
- grows the `RealmTemplate` heap, which every checkpoint, rollback and fork pays for;
- adds prompt tokens on every turn;
- fails the NOT-DOING bar.

Models already write helpers into workspace modules, and with signatures those become self-describing for free.

### Q6. Wild cards

1. **Repair and continue (the best use of `resumeLedger`).** When a turn fails at line N because of a model bug, the fixed code reruns with `resumeLedger` plus `replay_reads`.
   - Committed effects and cached reads are replayed up to the divergence point; then execution goes live.
   - The existing fail-closed rules for orphaned committed effects already make this safe.
   - Model bugs are far more common than worker crashes, so the same wire surface gets used every day instead of once a quarter.
2. **Check member access against `outputSchema`.** For `const r = await tools.x(...); r.itmes`, flag (with did-you-mean) when `itmes` isn't in `outputSchema.properties` and `additionalProperties` is false.
   - The main type error models make is a wrong belief about the shape of a tool's result.
   - This catches it with zero fuel and no `tsc`, using schemas the tools already declare (`tools/mod.rs:91`).

Neither touches `dispatch.c`, adds a crate, or moves anything off NOT-DOING.
