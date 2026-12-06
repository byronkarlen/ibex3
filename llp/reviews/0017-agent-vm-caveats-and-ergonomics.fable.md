**Verdict:** Caveat 2 is the only one that needs an RFC, and its durability design is anchored on the wrong thing. Caveats 1 and 3 are mostly small patches plus one cut each; Caveat 4 is a sidecar file, not a format change. Everything below comes from reading `67a7e5d`; I ran nothing and did not open the existing file under `llp/reviews/`.

## Part 1 — Directional critique

**1. Durable recovery is built on heap images and new frames, and neither holds up.**
- **Deploys:** `from_ibs0_bytes` rejects any envelope whose `abiTag` or envelope version differs (`session/checkpoint.rs:169-180`), and NOT-DOING promises formats break freely before 1.0. An exported checkpoint cannot survive the "host deploy" case the LLP cites.
- **Cost:** `to_ibs0_bytes` boots a VM from the template, snapshots it, and base64s it into one JSON string. Inbound frames are capped at 8 MiB (`worker/io.rs:19`), so importing a heap beyond roughly 6 MiB needs chunking the LLP doesn't list.
- **Redundant frames:** `parse_init_tools` registers every worker tool as async (`worker/protocol.rs:484`), so the host executes every effect. It already receives `toolCall` with `callSeq`, `idempotencyKey` and `effectClass` before dispatch (`protocol.rs:113-153`).
- **Instead:** the host journals the frames it already sees and sends, and `run` gains one optional `resume` field. Recover a session by replaying its turns against recorded tool results (the `eval_resuming` machinery), which survives ABI changes. Keep IBS0 export as a same-build accelerator.

**2. The dropped `artifact_store` fails open, and the path is live today.**
- **Mechanism:** import restores `ArtifactStore::default()`, i.e. `HandleTable::new(1)`, whose first insert is `(id 0, generation 1, epoch 1)` (`ibex-seam/src/handle.rs:114-127`). A persisted `ArtifactRef` from the exporting session carries the same identity.
- **Consequence:** the stale ref resolves to whatever artifact is put next, so the guest forwards the wrong bytes to a tool. That is aliasing, not the clean "dangling" error the LLP describes.
- **Already reachable:** `record: true` on a stateful session exports an envelope every turn after the first (`session/mod.rs:781-782`), and offline replay imports it (`replay_exec.rs:437-438`).
- **Instead:** patch now, outside any RFC. Store the partition epoch in the envelope and restore at epoch + 1 so old refs are fenced. Design rehydration separately (Q3).

**3. Pre-flight's "closed set of globals" does not exist, and static precision cannot reach the dominant failure.**
- **No such set:** I found no enumerator of realm globals anywhere in `crates/`. The only lists are five names at `snippet.rs:909` and the hand-written `absent_global_hint` (`hints.rs:89-147`).
- **Why it matters:** an unbound-identifier error driven by a hand-maintained list will block valid code at 0 fuel, and a model cannot fix code that is already correct.
- **Wrong target:** the usual LLM failure is a wrong guess about a tool result's shape, which const propagation never sees.
- **Instead:** derive the name set from the booted realm at template capture, flag only what is guaranteed to throw, and cut TS-annotation checking. Handle partial side effects with resume (Q6), not more analysis.

**4. The sandbox plan verifies the least likely failure and adds a footgun.**
- **BPF interpreter:** it tests program logic. The likely aarch64 failure is an allowlist that doesn't match what libc and Rust std actually call there, which only running the worker on aarch64 shows. CI has `ubuntu-latest` and `macos-latest` only.
- **`PR_SET_PDEATHSIG`:** it fires when the parent thread exits, not the parent process, and Python hosts can spawn from pool threads.
- **The real gap is smaller:** the stdin thread sees EOF immediately but never raises the interrupt (`worker/io.rs:64-67` against `:121-126`).
- **Instead:** on EOF call `request_abort()`, then exit after a short grace. Compute jump offsets from block length rather than counting them. Report seccomp on aarch64 only once an aarch64 lane runs the SDK tests under it.

**5. The plan doesn't fit the budgets it cites, and part of the inventory is stale.**
- **Working set:** `llp/current` holds 13 of 15, so only two sub-RFCs fit unless 0016.* is archived in the same change.
- **File cap:** `worker/mod.rs` is 1,375 of 1,500 lines with one roughly 830-line `run_worker`, and Caveat 2 adds about ten commands.
- **Stale claims:**
  - `describe` already returns `environmentCard` and `dts` (`worker/mod.rs:473-488`).
  - `runResult` already carries `preflightDiagnostics`.
  - The degraded sandbox level is reported in `describe`, not silent.
- **Scope:** NOT-DOING says ibex3 is "not a general-purpose server runtime". Pod-migration durability and Graviton sandboxing sit close to that line, and the LLP names no trade.
- **Instead:** two RFCs (host durability protocol; pre-flight plus preludes), sandbox work as patches, and split the worker's command dispatch first.

## Part 2 — Directional decisions

**Q1. Build, cut, defer**

| Item | Call |
|---|---|
| Artifact epoch fence on import; EOF → abort; computed BPF jumps | Patch now |
| `artifactGet`, `resume` on `run`, ledger in failed `runResult`, chunked export/import | RFC A |
| Realm-derived unbound-identifier check, const propagation into `tools.*`, await warning on async callees, diagnostics in `prepareResult` | RFC B |
| Prelude `.d.ts` sidecar plus live-export floor | RFC B |
| Linux aarch64 allowlist | Build, gated on an aarch64 lane |
| macOS Seatbelt level | Build small, under its own level name |
| `effectIntent`/`effectOutcome` frames, guest `progress()`, TS-annotation checks, `PT_DENY_ATTACH`, `RLIMIT_FSIZE`/`MEMLOCK`, `listModules`/`getModule`/`putModules`, a separate `check` command, a built-in helper kit | Cut |

**Q2. Sandboxing**
- **Linux:** yes to the aarch64 allowlist. Make the filter builder a pure function over a per-arch table so an x86_64 `cargo test` can evaluate the aarch64 program. Assert the hand-typed aarch64 numbers against `libc::SYS_*` under `cfg(target_arch)` and check with `cargo check --target aarch64-unknown-linux-gnu`. The interpreter is fine as a roughly 60-line logic test; it is not aarch64 verification.
- **macOS:** call `sandbox_init(kSBXProfilePureComputation, SANDBOX_NAMED, …)` in-process at Stage 3 through `extern "C"` (no crate). Then run the same behavioural probe as the Linux self-test: socket, open and spawn must fail.
- **Reporting:** name the level `macos-seatbelt` and keep `strict` meaning the Linux allowlist. The reported level should be whatever the probe demonstrated at startup.
- **Not these:** SBPL strings, a `sandbox-exec` launcher in the SDKs, or `PT_DENY_ATTACH`. W^X cannot be claimed on macOS.
- **Unverified:** I have not confirmed that inherited pipes and anonymous `mmap` keep working under that profile; the `macos-latest` lane can settle it.

**Q3. Durable worker and artifacts**
- **Artifacts in checkpoints:** external manifest plus host rehydration.
  - The envelope carries per-handle `{id, generation, sha256, byteLength, mediaType, taintMaskHex, guestReadable}` and no bytes.
  - The host already holds everything it put. It fetches guest-created artifacts with `artifactGet` and re-supplies them by digest on import.
  - The worker verifies sha256 and fails closed on a missing one.
  - This keeps at-rest policy for sealed and tainted bytes out of ibex3 and stops envelopes growing by up to 64 MiB.
  - It needs a restore-at-slot constructor on `HandleTable`, the one non-leaf touch.
- **`artifactGet`:** host-facing and chunked. The host is trusted, so there is no taint gate, but return `taintMaskHex` and `guestReadable` with the bytes.
- **Resume wire:** `run { …, resume: { calls: [{toolCall, toolResult}, …] } }`, where entries are the literal frames. The worker recomputes digests, so the SDKs do no hashing and there are no new frame types. A `toolCall` without a `toolResult` is indeterminate, which `eval_resuming` already refuses.
- **Progress:** neither option.
  - A turn is either parked on the host or computing under a `timeoutMs` the host set.
  - The Python SDK's `_recv` is a blocking `readline()` with no deadline (`ibex3_agent.py:175-183`), so nothing would consume a keepalive. Add the deadline there.
  - A guest `progress()` is another guest-to-host channel that would have to pass through `RedactionPolicy`.
  - If a probe is ever needed, `pause` → `paused{fuelSpent}` → `resume` already exists.

**Q4. Pre-flight sweet spot**
The rule: report only what is guaranteed to throw if the flagged node runs, using syntax, scope resolution, tool schemas and the realm's name set.
- **In:**
  - Unbound identifiers.
  - `const` literals flowing into `tools.*` when the symbol's only other references are static member reads.
  - Missing `await` on a callee that resolves to an `async` declaration, under the same narrow parent rule as tools.
  - `prelude.<name>.<member>` existence, which is decidable because preludes are frozen null-prototype objects.
- **Out:** anything needing a type for an expression.
- **Severity:** ship new checks as warnings first. Promote to error only where the guarantee is syntactic and the path unguarded.

**Q5. Preludes**
- **Sidecar, not a format change:** `ibex3c --emit-dts` writes a `.d.ts` by slicing exported signature spans from the AST and fails on unannotated exports. `Cargo.lock` has no `oxc_isolated_declarations` or `oxc_codegen`, so span slicing is the only zero-crate route.
- **Binding:** put the `.ibc` sha256 in the sidecar header. At boot, check declared names against the live frozen exports and fail on drift.
- **Floor:** with no sidecar, list live export names, kinds and arities in `emit_dts`. That is never wrong and needs no toolchain.
- **Helpers:** ship zero. Keep one prelude as a test fixture that exercises the pipeline.

**Q6. Wild cards**
1. **Repair-and-resume.** When a turn throws after k committed effects, return the ledger in `runResult`. The model's corrected code then runs with `resume`, replaying those k calls instead of re-sending them. As far as I read, the ledger carries no source digest (`replay_ledger.rs:42-48`) and matching is by call prefix (`tools/dispatch.rs:207-303`), so edited source is admissible. This uses the same wire field as crash recovery and applies every few turns, not once a month.
2. **Observed result shapes.** Record a `summarize_value_shape` of each tool result and surface it in `runResult.toolCalls[]`, in `tools.$describe`, and in the hint when a `TypeError` follows. Most MCP tools have no `outputSchema`, so this gives the model ground truth where it currently guesses. Omit it for tainted results.
3. **Zero-diagnostic oracle.** Run the 62 conformance, 107 test262-core and 5 real-libs programs through pre-flight and require no `E_*` diagnostics. That makes false positives a test failure, which is what lets a warning be promoted to an error.
