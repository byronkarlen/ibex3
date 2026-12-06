Reviewed from the documents as pasted; I did not open the code. Claims about `HEAD` are taken as stated, and items marked *verify* are open questions, not confirmed defects.

## Verdicts

| RFC | Verdict | Deciding reason |
|---|---|---|
| 0015.000 | APPROVE WITH REVISIONS | Split, fast checkpoints and stack-spoof fix are right; the binding-persistence transform (§2.3.3) is unsound. |
| 0015.001 | APPROVE WITH REVISIONS | Fuel fixes are right in intent but wrong in formula; workspace lacks module-identity and cache semantics. |
| 0015.002 | APPROVE WITH REVISIONS (§2.1–2.3), REWORK §2.4 | Driver and journal are the right core; `EffectLedger` resume fails open and is not crash-durable. |
| 0015.003 | REWORK/CUT | Five features in one; the "zero-FP" and manifest claims don't hold as written; half is speculative. |
| 0015.004 | REWORK | Taint-on-read launders through tool returns, `meta` is a digest oracle, and the redaction guarantee is unattainable. |
| 0015.005 | REWORK/CUT | Keep the pool fix and a trimmed protocol; cut approvals, pause and SDKs; the seccomp denylist is bypassable. |

## Cross-RFC blockers (X1–X8, referenced below)

**X1. The session-scope transform is copy-in/copy-out, which breaks closures (000 §2.3.3; hits 002, 003).**
- **Split-brain state:** Turn 1 `let total = 0; const add = n => { total += n }`, Turn 2 `add(5); total` returns `0`. `add` mutates Turn 1's dead local and Turn 2 reads a copy. Acceptance test 4 (`inc(5) === 15`) enshrines this.
- **Forward references:** a Turn 1 function that references `helper`, defined in Turn 2, never resolves.
- **`finally` on fuel stop is contradictory:** either stops are uncatchable and the write-back never runs, or guest `finally` blocks run after fuel exhaustion, which is a budget bypass. A throw before a `const` initializer also makes the write-back hit TDZ and mask the real error.
- **Stale cache:** transform output depends on the current binding-name set, which is not in the `CompileCache` key or checked by `PreparedTurn`. With the shared pool cache this goes cross-session.
- **003's OOM-retainer test cannot pass:** `rows` is a frame local until the `finally`.
- **Fix:** write-through.
  - `globalThis` is frozen, so the global name set is closed. Compile every free identifier outside it to a checked load/store on the scope object (ReferenceError plus hint if absent), and top-level declarations to scope stores.
  - This removes the prologue and the `finally`, gives live bindings, and makes the transform a pure function of (source, global-set fingerprint).
  - Make the scope object null-prototype; today `const __proto__ = …` sets its prototype.
  - Decide deliberately whether earlier closures see a redeclared `const` (write-through gives 25, matching Node, DevTools and notebooks).

**X2. State that lives outside the heap image (000 × 001 × 004).**
- **Code ownership:** persisted closures make turn bytecode outlive its turn for the first time. It must live in the template/IBS0 or a session code table captured by `Checkpoint`, and cache eviction must not free it. Add a test: define `f`, `to_ibs0_bytes`, restore in a fresh process, call `f`; repeat with a suspended generator.
- **In-place reset (*verify*):** any inline cache, ShapeId, atom id or proto-validity cell held by still-loaded code now points into a rolled-back table. A reused ShapeId is type confusion. Prove these are flushed or part of the image.
- **Native indices:** templates index into `external_natives`. The shared helper fixes one build; durable IBS0 needs a natives-table and engine fingerprint checked at restore.
- **Brand:** do not export `OpaqueHandleBrand::from_shape_id(u32)`; it lets any caller brand an ordinary guest-creatable shape. Keep the brand in a realm slot inside the image (like `web_slots`), pinned against shape GC, and recover it through a constructor that verifies the opaque flag.

**X3. Turn end and abnormal stop are unspecified (000 × 001 × 002).**
- **Dangling work breaks quiescence:** a stored `const p = tools.slow()`, the idiomatic `AbortSignal.timeout(5000)` after its fetch returned, or a `setInterval` all leave the session non-quiescent. Every later `checkpoint()` fails, and next turn `await p` hangs because the generation fence dropped the reply.
- **Zombie reactions:** after Abort/fuel/OOM, "reject pending HostPromises" queues guest reactions. They either run post-stop, or run at the start of the next turn inside its journal and grant mask.
- **Fix:** turn end cancels in-flight calls, rejects their promises and clears (or checkpoints) timers, as a journaled event. Abnormal stop discards the job queue and rolls back to the pre-turn checkpoint, or poisons the session until rollback. A thrown JS error keeps state; a stop does not.

**X4. Rollback restores state that must be monotonic (000 × 002 × 003 × 005).**
- **Idempotency keys:** `epoch` is in checkpoint metadata, so `{session}:{epoch}:{seq}` is reused for a different call after rollback. It is also identical across all `fork_batch` branches and across two restores of one IBS0. An external deduper then returns `sendEmail`'s receipt for `chargeCard`. Use `H(lineage, branch, epoch, seq, tool, args_digest)`.
- **Taint:** lowering the mask is unsound once the host has shown tainted output to the model. Default to `max(current, checkpoint)` with an explicit opt-out.
- **Grants:** rebinding caps from the snapshot re-grants a tool revoked since. Grants must come from current host policy, never from the template or IBS0.
- **RNG:** restored `rng_state` makes forks and retries emit identical `randomUUID()` values and AES-GCM IVs (nonce reuse). Derive a per-branch seed.

**X5. One journal, not three records (002 × 004 × 005).**
- **Ledger:** `EffectLedger` is a projection of the causal journal. Resume should be journal replay with an explicit go-live policy.
- **Approval overrides:** "updates the args digest to the approved args" makes every replay fail `ToolCallMismatch`, because the guest still passes the originals. Record the guest args digest (the divergence key), the effective args, and the decision (including Deny) as its own ticked event.
- **Typed values:** journal `value` is JSON. Artifact, Bytes and Slab returns need typed encodings, and replay must use the same materialization path or "byte-identical heap stats" fails.
- **Digests:** `args_sha256` needs a specified canonicalization, with artifact refs digested by a stable id.

**X6. The manifest sees one file (003 × 000 × 001).**
- **Invisible tool use:** `import { q } from "./queries.ts"`, `prelude.db.findUser()`, a persisted `getUser` from Turn 1, and a timer callback from an earlier turn all call tools the snippet never names. The result is a false denial, or `open: true` on nearly every stateful turn.
- **Fix:** union over the import closure, ship precomputed manifests with prelude `.ibc`, and keep per-binding manifests unioned on every turn that references the binding. Any free `globalThis` reference sets `open`.
- **Primitive:** make it `TurnGrantPolicy::Only(set)` supplied by the host, with `Manifest` as sugar. A manifest is self-declared; it stops data-driven selection (`tools[row.action]`), not a hostile snippet. State that threat model.

**X7. Host memory and CPU outside the meter (000 × 001 × 003 × 004 × 005).**
- **`ToolOutcome::Bytes` (*verify*):** adopting a `Box` as backing store puts it outside the cage and the heap cap. If template capture keeps the raw pointer, rollback after GC is a use-after-free, two forks are a double free, and IBS0 serializes a pointer. Copy into a cage-owned buffer instead; the win is skipping JSON, not one memcpy.
- **Artifact scans:** `artifacts.grep/lines/text` do O(artifact) host work per call at zero fuel, the same hole 001 fixes for PBKDF2. Charge per byte scanned, poll interrupts, index lines once, and release the store mutex during scans.
- **Compression state:** stream windows live in the Rust heap, unbounded in count and not captured by templates. Budget them and define checkpoint behaviour with an open stream.
- **Checkpoint cost:** a checkpoint is an O(live heap) copy; the µs figures are for boot-sized heaps. Per-turn `eval_with_heap_rollback` and 16-way forks multiply heap bytes outside any cap. Budget retained checkpoint bytes.
- **Smaller pins:** `$1..$8` holds eight oversized values (use one slot, byte-capped), and the `max_in_flight` queue is unbounded.

**X8. Timer versus in-flight tool policy is ambiguous, and both readings are wrong (002 §2.1 × 001).**
- **Reading A (jump virtual time when no reply is ready):** every `Promise.race([tools.slow(), timeout(30_000)])` times out instantly, and a `sleep(100)` poll loop burns fuel at infinite virtual speed.
- **Reading B (block for replies):** timeouts never fire while a call is in flight, and acceptance test 1's ordering is unreachable.
- **Fix:** while calls are in flight, fire a timer when wall time passes its due time and record it as `TimerFire`. Replay never reads the wall clock.

## 0015.000

1. **Balanced wrapper escape parses cleanly.** A body of `})(); evil(); (async () => {` yields a valid module; the acceptance test covers only the unbalanced form. There is no privilege gain, but the code bypasses the scope transform, write-back and turn promise. At minimum, assert post-parse that the arrow body span equals the user span.
2. **Simpler alternative: no textual wrapper.**
   - Parse the user source as a module with Oxc's `allow_return_outside_function` (check the pinned version) and add one compile option for snippet completion.
   - This deletes `line_offset`, `raw_source_for_diagnostics`, import hoisting, byte splicing and the escape class.
   - The splice already breaks "zero column shift": `return (` moves columns on the final line, which is the line most likely to throw.
3. **Trailing-expression holes.**
   - A snippet that is only `"done"` is a directive in Oxc, not a statement, and returns `undefined`.
   - `a + b // sum` becomes `return (a + b // sum);` unless you splice at the expression span rather than the statement end.
4. **Guest code must not run outside a turn.**
   - `format_inspect`, `js_to_json`, `bindings()`, `StateDiff` and the OOM census must read own data slots only.
   - Otherwise getters, Proxy traps and `toJSON` execute unmetered, after stop, and outside the journal.
5. **Cache key gaps.**
   - Tool-registry digest: preflight and manifest are cached with the `.ibc`.
   - Engine build id.
   - Per-entry import-closure digest instead of the whole-workspace Merkle. This must include negative dependencies: adding `./foo.ts` changes what `./foo` resolved to.
6. **`PreparedTurn`.**
   - The manifest and binding set go stale between prepare and run; recheck digests at run.
   - Precompiled `.ibc` needs a build-fingerprint check.
7. **`format_with_stack` fallback still prints guest text.** Label it as guest-controlled. `hint` can live on `AgentTurnResult` with no shared-crate change.
8. **Sequencing.** The bin cannot become a thin adapter over `AgentSession` before the async driver exists. Move 002 §2.1 to step zero with the file split.
9. **Two REPL transforms.** `ibex-repl/src/transform.rs` (1,329 lines) solves the same problem. Share a core or state why not.

## 0015.001

1. **PBKDF2 charge is wrong twice.**
   - Cost is `iterations × ceil(dkLen/hLen)`, so `iterations: 1` with a huge `length` is unbounded CPU for one fuel.
   - A single upfront charge never polls `Abort` or the deadline. Chunk the loop and charge and poll per chunk.
   - Calibrate: one iteration is two-plus compressions, not one bytecode.
2. **Compression must be incremental.** `out_len` is only known afterwards, so emit bounded chunks and charge per chunk.
3. **RNG.**
   - `Math.random` and `crypto` must not share a recoverable generator.
   - The default seed must come from OS entropy.
   - `RngDraw.bits` puts key material in every bundle; record seed and draw counts instead, and mark bundles secret-bearing.
4. **Two lockdown entry points is a footgun.** Use one `boot_realm(profile)` that owns natives, install, preludes, lockdown and capture. Test that everything reachable from `globalThis` is frozen, not spot checks.
5. **Prelude freeze is shallow.** Function own-properties, exported class prototypes and Maps stay mutable, so "cannot poison" is false. Reuse the lockdown deep-freeze walker and reject stateful exports.
6. **Workspace.**
   - Define module instance identity across turns. Today a persisted `u` fails `u instanceof User` after re-import, and module singletons reset.
   - Decide whether heap rollback should also roll back host-written modules.
   - Require explicit extensions to delete the probing and the negative-dependency bug.
   - `declare module "./x.ts"` is invalid TS (TS2436); emit export-signature slices instead.
   - Imports do not persist across turns; say so or hint.
7. **Feature unification (*verify*).** `ibex-agent` features forwarding to `ibex-web-core/*` leak into Exact3 under `--workspace` builds. Verify the Hermes-bar artifact is built `-p`.

## 0015.002

1. **§2.4 fails open.**
   - With `replay_reads: false`, a live read returns `balance=0` instead of `100`. The next write's args then differ, the turn goes live, and the write fires again.
   - The remaining committed entries are silently dropped. Default to `Fail` on divergence with unconsumed writes.
2. **Not crash-durable.** The ledger arrives on `AgentTurnResult`; a crashed turn has none. It needs a write-ahead sink: intent before dispatch, receipt after.
3. **Status gaps.**
   - Add `NotDispatched` for queued-then-cancelled calls, or resume refuses writes that were never sent.
   - Specify `Failed`: a timeout is `Indeterminate`, and replaying a recorded transient 503 forever is wrong.
4. **Simpler:** ship content-bound keys, streaming receipts and a ~100-line memoizing `AsyncToolHost` wrapper. Over NDJSON the host already sees every call and can dedupe itself. Cut `eval_resuming`.
5. **Base state.**
   - Embedding `base_checkpoint_ibs0` per recorded turn costs heap-size per turn and dies on every IBS0 bump.
   - A SHA-256 over heap bytes is O(heap) and layout-dependent.
   - Use a hash chain over (previous digest, source, journal) and replay turns 1..N.
6. **Nondeterminism inventory gaps.**
   - `WeakRef`/`FinalizationRegistry`.
   - libm transcendentals across targets.
   - Stack-overflow depth, which differs between the main thread and pool threads.
   - `Intl`/`localeCompare`.
   - Scope the guarantee to same build, target and config, and put that in the bundle header.
7. **`recv_next`** needs a real wake path from `InterruptHandle`, or a stated poll interval.
8. **`at_tick`** is derivable from `seq` order; keep it as an assertion only.

## 0015.003

1. **"Zero-FP" is false for unknown tools and arity.**
   - `if (tools.maybe) …`, `tools.x?.()`, `try { await tools.newApi() } catch {}` and never-called helpers are all valid.
   - Block only must-execute calls (straight-line top level, not under `?.`, `&&` or `?:`); warn otherwise.
   - If preflight rejects arity > 1, the runtime must too.
2. **Hole-sentinel validation needs three-valued logic.**
   - Differential-fuzz it in the async lane: an `Invalid` verdict must hold for every filling.
   - Map literals exactly as `js_to_json` does: `undefined` values drop, `-1` is a unary expression, `{"__proto__": …}` is not an own property, `NaN` becomes null.
3. **Namespaces.**
   - A tool segment named `then` makes `tools.ns` a thenable.
   - Reject `then`, `__proto__` and `constructor`, and use null-prototype namespace objects.
4. **MCP import.**
   - Descriptions are attacker text: `*/` breaks out of the emitted JSDoc and into the environment card.
   - Schemas can recurse or carry ReDoS patterns.
   - The MCP client lives in the host, so convert there and cut this from the crate.
5. **`tools.$describe`.** The model needs signatures, not the JS, so it costs a turn anyway. Keep the host-side `emit_dts_filtered` and cut the guest API.
6. **Absent-global hints belong at compile time.** The closed global set makes `fetch`/`require`/`process` statically detectable, with no message matching.
7. **Trace.**
   - Fixed-quantum sampling aliases with loop period; call it "hot loop", not a profile.
   - Trace on or off must not change fuel counts.
8. **Scope.** Cut the extensible hint table, OOM retainers and the 8-slot register until a consumer exists.

## 0015.004

1. **Blind forwarding launders.**
   - Tool B receives the secret bytes and returns `{url, md5}`, an echo, or an error quoting the token, all untainted.
   - Acceptance test 2 asserts the hole.
   - Default to result taint ⊇ argument-artifact taint unless `ToolMeta` declares an endorsed sink.
2. **`meta` is an oracle.**
   - `sha256` and `byteLength` of a sealed or tainted artifact, with no latch, allow in-sandbox dictionary attacks on low-entropy secrets.
   - The public `{"$artifact": sha256}` gives the same oracle to the model.
   - Use opaque ids and withhold the digest for tainted entries.
3. **In-band encoding is forgeable both ways.**
   - A guest plain object `{"$artifact": id}` in args names an artifact it never held.
   - Attacker JSON inside a tool result could mint handles.
   - Carry refs in a side table built only from brand-verified handles and typed outcomes, and support nested refs.
4. **The redaction claim is unattainable.**
   - The model writes the code, so implicit channels are trivial: log count, `fuel_spent`, throw line, `byteLength` of a tainted output artifact, dynamic keys in `value_shape`, a guest-set `e.name`.
   - Reframe as explicit-flow hygiene and enumerate the residual channels.
   - Add a strict mode that returns a constant result for tainted turns.
   - Take `name` from a builtin allowlist, and frame names from static debug info.
5. **Per-handle policy.** Taint and `guest_readable` belong to the handle, not a content-addressed entry, or identical bytes merge policies.
6. **Replay.** Journal artifact read results as ordinary cap returns (they are bounded) and delete `ArtifactRead`, `ArtifactProvider` and `MissingArtifact`.
7. **`artifact_put`.** A 20 MB base64 payload exceeds the 8 MiB frame, and fd passing is impossible under `--sandbox-os`. Specify chunked put.
8. **Slab and the pre-shaped JSON path.** Neither helps over NDJSON and neither has a measurement. Defer Slab and cut the fast path; if Slab stays, require GC-stress and partial-OOM tests.
9. **§2.4.** If `transfer()` can detach host-arena memory on `HEAD`, that is an Exact3 memory-safety bug. Fix it now in its own commit.

## 0015.005

1. **`fork_batch`.**
   - Speculation with real writes sends 16 emails. Default branches to `ReadOnly`.
   - Shared artifact and budget pools make which branch dies scheduling-dependent; use per-branch quotas or journal the stop.
   - `Arc<ToolRegistry>` forces `Send + Sync` tool closures.
   - Pin one stack size on all VM threads.
   - Return a way to adopt the winner, for example by replaying its journal on the main session.
2. **Cut the approval machinery.**
   - The host already receives every `tool_call` and executes it, so approval is the host delaying, denying or editing.
   - Add `denied: true` (maps to `CAP_DENIED`) and `effectiveArgs` to `tool_result`.
   - Sync tools cannot park on a `HostPromise` without mid-frame suspension, and human latency burns the deadline; neither is addressed.
3. **Cut Pause/Resume.** If needed, offer a one-shot `stack_sample` with no parked state. Each parked state multiplies transcript interleavings.
4. **Protocol.**
   - The 8 MiB cap needs a bounded reader; `read_line` buffers first.
   - An oversized inbound frame during a run must be fatal, since correlation is lost.
   - "Non-blocking flush" needs a pre-spawned writer thread that drops only log frames.
   - `droppedLogs` is nondeterministic and must sit outside replay equality.
   - The stated size (<500 in 0015, <650 here) is not credible for 25+ commands; split modules up front.
5. **Seccomp denylist is bypassable.**
   - x32 syscalls carry `AUDIT_ARCH_X86_64` with bit 30 set, so the arch check does not kill them and every rule is skipped.
   - `pkey_mprotect`, `personality(READ_IMPLIES_EXEC)` and `shmat(SHM_EXEC)` defeat the `PROT_EXEC` ban.
   - Missing: `kill`/`tgkill`, `unshare`/`setns`, `ioctl` (TIOCSTI), `prlimit64`/`setrlimit`, the new mount API, `symlinkat`/`linkat`.
   - Use an allowlist of about 30 syscalls with default `ENOSYS`. `EPERM` on `clone3` breaks glibc's fallback.
   - Or ship Layer 1 and document an external wrapper (bwrap or systemd), which is zero code.
6. **Layer 1.**
   - Scrubbing env after spawning a thread is a data race; scrub first.
   - `remove_var` does not wipe the strings, and `vars_os()` copies them into the heap. The real fix is the parent spawning with a cleared env.
   - Set the hard `RLIMIT_NOFILE` and deny re-raising it; root can otherwise undo it.
   - Use `close_range`.
   - Enumerate every later thread spawn (deadline watchdog, writer, pool) (*verify*).
7. **aarch64.** It has no `open`/`fork`/`unlink`/`mkdir`, so it needs its own table. Without an aarch64 runner it is untested security code; ship x86_64 only and fail loudly elsewhere.
8. **SDKs.** They are a third and fourth hand-kept copy of the schema with no check, which is the drift this LLP opens with. Cut them, or keep one for a named consumer and drive it from the golden transcripts in the async lane.

## Rules

- **NOT-DOING trade is missing.** Nothing here is derivable from the Exact3 bar, and web-core, workspace, MCP and SDKs lean toward the "general-purpose runtime" line. "Opt-in leaf crate" is not the required one-line trade.
- **Working-set priority.** The working tree shows LLP 0006 (Exact3 integration) leaving `llp/current/` while seven agent docs enter; confirm that is the intended trade.
- **"Agents add none."** `sdk/`, smoke scripts, golden fixtures and the four review docs need explicit human approval if Antigravity lands them.
- **Implementer and date.** One implementer and one date for about 45 features, and the date is the authoring date.
- **60s `test` budget.** No budget is stated for the added process-spawning, seccomp, pool and 10 MB tests. The SDK smoke tests are either unrun or a sixth check.
- **Scope fence undercounts.** It lists four shared-crate edits; I count more: `typed_array.rs`, `raw_source_for_diagnostics`, pool `from_template_with_caps`, pause capture and the pre-shaped path.
- **Wrong hot-path criterion.** "dispatch.c diff empty" misses `slow.rs`, `fuel.rs` and the web-core natives. Gate on the Exact3 artifact size and the Hermes benchmark.
- **Zero-crates rule.** It pushes hand-declared `extern "C"` and hand-numbered syscall tables. If `libc` is already in `Cargo.lock`, use it.
- **Delete, don't deprecate.** "100% backward-compatibly" flat names and dual-shape `init_tools` are compat language.
- **Sparse prose.** Strip vote tallies and reviewer attribution from the LLPs.

## Suggested re-cut

1. **Land now, as issues with no RFC:** stack spoof, cache key, PBKDF2 and compression fuel, `VmPool` caps, the `transfer()` audit, the async `ok: true` record, dead `ReplayEvent`s.
2. **Core:** file split plus async driver, then snippets on write-through scope (X1), then fast checkpoints with X2–X4 settled.
3. **Journal replay** (002 §2.1–2.3, with X3, X5, X8).
4. **Everything else** waits for a named consumer and a measurement: artifact core (after 004 items 1–4), explicit grant sets, trimmed protocol.
