# Pass B blind panel review: LLP 0015 and sub-RFCs 0015.000–0015.005

I had no file or shell access in this session, so I reviewed the documents as given and could not check them against `HEAD`. Where a finding depends on a fact about the code, it is marked **verify**.

Severity: **[B]** fix before implementing · **[H]** fix before merging · **[M]** should fix. Finding IDs (B3, D12, …) are for cross-referencing.

## Verdicts

| Doc | Verdict | Core reason |
|---|---|---|
| 0015 (research) | APPROVE WITH REVISIONS | The gap analysis is solid. The scope fence undercounts the changes to shared crates, and no NOT-DOING offset is named. |
| **0015.000** | **APPROVE WITH REVISIONS (rework §2.3)** | The file split, worker unification, stack-spoof fix, cache-key fix and fast checkpoints are right. The design for keeping bindings across turns is semantically broken. |
| **0015.001** | **APPROVE WITH REVISIONS** | The fuel fix doesn't poll for interrupts and isn't calibrated. Freezing a module namespace throws. Workspace module lifetime is undefined. |
| **0015.002** | **APPROVE §2.1–2.3 WITH REVISIONS; REWORK §2.4** | The driver, generation fence and replay are must-fix. The scheduling rule contradicts its own test. EffectLedger is not durable and its keys can collide. |
| **0015.003** | **APPROVE WITH REVISIONS, descope ~40%** | Manifests and pre-flight are good. "Zero false positives" is not true. Tool names like `then`/`toJSON` are a hazard. MCP import, `$1` and OOM retainers should wait. |
| **0015.004** | **APPROVE WITH REVISIONS** | Right primitive, but: `meta.sha256` leaks secrets, allowed sinks launder taint, `from_shape_id` weakens ibex-seam, and the `$artifact` sentinel can be forged. |
| **0015.005** | **REWORK/CUT: split into 3** | Five unrelated features in one RFC. `fork_batch` repeats writes. The seccomp denylist can be bypassed and fights glibc's thread creation. |

---

## A. Governance and rules

- **A1 [B]** The RULES "Agents" clause applies. The implementer is an agent (Antigravity). Seven LLPs, the `sdk/` clients and the smoke scripts all count as added apparatus or design docs. The PR needs explicit human approval that says so.
- **A2 [B]** NOT-DOING offset is missing. Nothing in 0015 is required by the Hermes bar. LLP 0014 established the crate. 0015 adds about 25 capabilities (pool, approvals, MCP, SDKs, seccomp, redaction, workspace, trace) and takes nothing off the doing-list. Each RFC needs its one-line offset, or the scope has to shrink.
- **A3 [H]** The "four minimal shared-crate changes" list is wrong. The actual list:
  - `diagnostics.rs`: the spoof fix plus `hint`.
  - `ibex-compile`: `line_offset`, `raw_source_for_diagnostics`, and `CompileDiagnostic.hint`.
  - Fuel charging in web-core natives.
  - `OpaqueHandleBrand::from_shape_id` in ibex-seam.
  - The `transfer()` audit in `ibex-vm/src/typed_array.rs`.
  - Probably also VM support for purging microtasks on abort (D2) and for pausing without unwinding (**verify**).
  
  State the real list.
- **A4 [H]** AOT rule `[check]`: the web-core `.d.ts` is "generated dynamically from `WebCoreProfile`", but it is static per feature. Use hand-written fragments and concatenate them. The `tools`, `artifacts` and `$describe` namespaces must be natives or `.ibc` compiled in `build.rs`, never JS source compiled at boot.
- **A5 [H]** M2, M4, PBKDF2 fuel, `transfer()` and VmPool are bugs on `HEAD`. File them as issues and land them now as standalone fixes; specifying them in an RFC is just transcription.
  - The urgent one: if a `FLAG_HOST_ARENA` buffer can be detached by `transfer()`, that is a memory-safety bug on the Exact3 product path. It should not wait for 0015.004.
- **A6 [M]** 0015.000 test 6 mentions an admit policy that disallows `eval`. If guest `eval`/`Function` exist, that contradicts NOT-DOING. If they don't, remove the example. Either way, the scope transform would be invisible to eval'd code.
- **A7 [M]** The 60 s blocking budget: seccomp lifecycle tests, 16-branch pool tests and golden transcripts all land in `test`. Measure them, and move slow ones to the async lane.
- **A8 [M]** The target size for `ibex3-agent.rs` is "<500" lines in 0015 and "<650" in 0015.005, for about 25 commands plus approvals, pause and streaming. Plan a `protocol/` module split now.

---

## B. 0015.000: APPROVE WITH REVISIONS (rework §2.3)

- **B1 [B]** Copying bindings in at turn start and out at turn end splits state.
  - Example: Turn 1 is `let n=0; function bump(){n++}`. Turn 2 is `bump(); bump(); n`. Turn 2 returns `0` from its local copy while the closure's `n` is `2`, and the scope copy stays `0` forever.
  - `const` is also lost: Turn 1's `const x` is copied into Turn 2 as a `let`, so `x = 5` succeeds and is written back.
- **B2 [B]** Writing bindings back in a `finally` block can't work as written:
  - `const`/`let` declared inside `try {}` are block-scoped, so the `finally` can't see them. Hoisting the declarations out means rewriting them: columns shift and `const` is lost.
  - If the turn throws before `const partial` is initialised, `scope.partial = partial` throws a ReferenceError (temporal dead zone) and replaces the user's real error.
  - The claim that a fuel-stopped turn keeps its bindings via `finally` is wrong either way. If the VM runs guest `finally` on OutOfFuel/Abort/OOM, that is a fuel and abort bypass (`try{for(;;);}finally{for(;;);}`). If it doesn't (it shouldn't), the claim is false. **verify**
  - **Fix:** rewrite to a live scope object at the AST level.
    - Top-level declarations become `defineProperty` on the scope object (`writable:false` for `const`).
    - References to persisted or newly declared names become `scope.x`.
    - Function declarations are hoisted.
    - Throws and stops then keep partial state naturally, with no `finally` needed.
    - Test 4 becomes `inc(5) === 25`. Alternatively, choose snapshot semantics deliberately and refuse to persist `let`.
- **B3 [B]** The compiled output depends on session state, but the cache key doesn't include it. Which names get copied in depends on which names were persisted when the turn was compiled.
  - Example: `x + 1` compiled while `x` is unbound caches a global lookup. After `x` is persisted, the same source still hits the cached ReferenceError. `PreparedTurn`'s "0 extra compiles" breaks the same way.
  - Add these to the key and to PreparedTurn validity: a digest of the persisted names, a digest of the tool registry (pre-flight results depend on it), and a digest of the transitive workspace imports.
- **B4 [H]** Splicing text can't deliver "zero column shift". Inserting `return (` shifts the trailing-expression line by 8 columns; test it with a single-line `undefinedFn()`. It also has to stay on the same line to avoid ASI (`return\n(` returns `undefined`). Moving imports shifts positions too.
  - **Simpler:** let `ibex-compile` accept an Oxc `Program` that keeps the original spans, and do the transforms on AST nodes.
  - That removes the header line, `line_offset`, `raw_source_for_diagnostics`, the re-parse, and the wrapper text entirely. It is one fewer change to a shared crate.
- **B5 [H]** Wrapper parameters collide with user names. `async (input) => { const input = … }` is a SyntaxError, because a lexical declaration can't reuse a parameter name, and LLMs name things `input` all the time.
  - Use hygienic parameter names (`__ibex$in`) and bind `input` in an outer scope that the body can shadow.
  - Pass `__ibex_scope` in as a parameter rather than leaving it a free identifier the guest could reference or overwrite.
  - Reject user identifiers that use the reserved prefix.
- **B6 [H]** Rollback must not restore state that has to stay monotonic. The checkpoint metadata includes `taint_mask` and `epoch`.
  - Restoring taint turns `rollback`/`plan`/`eval_with_heap_rollback` into a taint-laundering tool. Side channels have already left the sandbox before the rollback: ok/err, `fuel_spent`, `value_shape`, log counts, StateDiff, hotspots.
  - Restoring `epoch`/`call_seq` reuses idempotency keys for different calls.
  - `TaskBudget` and tool-call counters must not be refunded either.
  - Taint, epoch and budget should be high-water marks per lineage, kept outside the checkpoint.
- **B7 [H]** `fork()` (and `fork_batch` and AgentPool) must derive a new `session_id` and RNG seed (`H(parent, fork_idx)`). Otherwise branches share idempotency keys and produce identical `randomUUID()` values.
- **B8 [H]** Unfinished async work at turn end can make the session impossible to checkpoint.
  - Causes: an unawaited `setTimeout`, an `AbortSignal.timeout(60_000)`, or a fire-and-forget tool call. Any of these makes the quiescence check fail forever.
  - Promises saved in the session scope hang in later turns, because the generation fence drops their replies.
  - **Fix:** at turn end, cancel leftover timers and abort hooks, reject outstanding HostPromises with `TurnEnded` without running guest reactions (see D2), and report the count.
- **B9 [M]** The `Arc<RealmTemplate>` timings (~100 µs capture, ~33 µs reset) are boot-heap numbers. Capturing mid-session is O(heap size), and each checkpoint pins a full copy of the heap.
  - Benchmark at 16 and 64 MiB.
  - Account for `max_checkpoints`/`max_checkpoint_bytes`; otherwise NDJSON `checkpoint` spam is a memory DoS.
  - **Verify** that capture handles host-arena/external buffers, seam handles, and WeakRef/FinalizationRegistry.
- **B10 [M]** `to_ibs0_bytes` is not an agent checkpoint. IBS0 doesn't carry taint, workspace, the artifact table, RNG state, the virtual clock or the epoch, so define a versioned agent envelope.
  - Treat IBS0 bytes as trusted input only; the deserializer is very likely not hardened against crafted snapshots (**verify**).
  - Never accept them from the NDJSON host (for example, `base_checkpoint_ibs0` inside a `replay` bundle) unless they carry a MAC from a key the worker holds.
- **B11 [M]** The `format_inspect`/`js_to_json` fallback runs guest getters, `toJSON` and Proxy traps after the turn, outside fuel accounting, so the host can hang. It must not call traps (render a Proxy as `[Proxy]`, don't invoke accessors), or it must be fuel-bounded.
- **B12 [M]** Keep `hint` out of the `ibex-vm`/`ibex-compile` structs and wrap it in ibex-agent instead (`AgentDiagnostic { inner, hint }`). `bindings()` "retained size" needs dominator analysis; use shallow size.

## C. 0015.001: APPROVE WITH REVISIONS

- **C1 [H]** Charging PBKDF2 fuel once up front doesn't poll for interrupts or the deadline while the loop runs. With `fuel_budget: None`, 50M iterations block Abort for seconds.
  - Run it in chunks of about 16k iterations, polling for interrupts and the deadline between chunks, and set an absolute iteration cap.
  - Calibrate the charges. One fuel per iteration, `len/64` for digests, and the base cost of sign/verify/keygen are probably 100–1000× too low compared with one bytecode op. Derive the numbers from a benchmark.
- **C2 [H]** The decompression cap has to be enforced incrementally while inflating into the host `Vec`. Otherwise the Rust-side buffer takes down the process before the VM ever sees it. Adopted buffers must count toward `max_heap_bytes`.
- **C3 [H]** Generalise the fix: one `charge_native_work(bytes)` helper, used by every O(n) native: `atob`/`btoa`, `TextEncoder`, URL parsing, and `artifacts.grep`/`lines` (F9). Patching only PBKDF2 and compression is whack-a-mole.
- **C4 [H]** Prelude freezing:
  - `Object.freeze(moduleNamespace)` throws a TypeError whenever the namespace has exports, because the namespace object refuses `writable:false`.
  - A shallow freeze also leaves functions, `.prototype` and nested objects mutable.
  - Copy the exports into a null-prototype object and harden it transitively, using the same routine as lockdown.
  - Validate prelude names (`__proto__`, collisions with `tools`/`artifacts`).
  - Run prelude evaluation under a boot fuel budget, and check the `.ibc` version.
- **C5 [H]** Workspace module lifetime is undefined.
  - If modules are evaluated per turn, top-level side effects, including tool calls, rerun on every import.
  - If they are evaluated once per session, persisted closures point at stale instances after `put_module`.
  - Choose one instance per session keyed by module digest; a new digest gets a new instance on the next import. Document the staleness.
- **C6 [H]** Workspace modules that use top-level await or call tools at load time make module evaluation async before the snippet's IIFE runs. The 0015.002 driver has to drive the module-evaluation promise as well.
  - The manifest and pre-flight must cover the transitive import graph. Otherwise `import "./evil.ts"` yields a manifest of `{tools:[], open:false}`, and an attenuated turn fails inside helper code with a confusing error.
- **C7 [M]** Reject dynamic `import()`; it is runtime compile-and-resolve, which is runtime eval by another route. Make the resolver deterministic:
  - Normalise paths to NFC.
  - Map `.js` imports to `.ts` files.
  - If `x.ts`, `x.js` and `x/index.ts` are all candidates, report an error rather than taking BTreeMap order.
  - Elide type-only re-exports.
- **C8 [M]** ReplayBundle must store the contents of transitively imported modules, because a digest alone can't be replayed. Key CompileCache on the digest of the transitive import closure, not on the whole-workspace Merkle digest.

## D. 0015.002: APPROVE §2.1–2.3 WITH REVISIONS; REWORK §2.4

- **D1 [B]** The macrotask rule is ambiguous, and the acceptance test depends on which reading is meant. When nothing is ready, the RFC says both "block for next reply" and "advance to the next timer". Neither reading works:
  - If it blocks, `Promise.race([tools.slow(), sleep(50)])` and `AbortSignal.timeout` never fire while a tool is in flight.
  - If it advances, timeouts always win instantly.
  - Test 1 only passes under "advance". LLM-written code uses race-with-timeout constantly.
  - **Fix:** while waiting, map elapsed wall-clock time into virtual time, journal it as `ClockAdvance{at_tick, now_ms}`, and have replay consume it. The wall-clock deadline remains the hard bound.
- **D2 [B]** Abort must not run guest code. "Reject/abandon pending HostPromises" queues reaction jobs. If they are drained, guest code runs after the abort. If they are left queued, they run at the start of turn N+1, which leaks across turns and breaks replay. Abandon the promises without enqueueing reactions, or purge the microtask queue (VM support, **verify**).
- **D3 [H]** Approval decisions are never journaled. 0015.005 rewrites the recorded args digest to the approved args, so on replay the guest's original args are compared against the approved digest and fail with `ToolCallMismatch` on every override.
  - Record `requested_args_sha256` and an `ApprovalDecision{call_seq, decision, effective_args_sha256}` event, and match on the requested digest.
- **D4 [H]** `PromiseSettle`, `SyncCapReturn` and `Committed` carry JSON values. The Bytes, Slab and Artifact outcomes from 0015.004 can't be journaled that way; add a content-addressed side table for payloads.
- **D5 [H]** Don't journal sources that are already deterministic. One `RngDraw{bits}` per draw means a `Math.random()` loop produces millions of events.
  - The seed and the virtual clock are already part of the base state.
  - Journal only real external inputs (tool results, approvals, clock advances, interrupt stop points) and boundary choices.
  - `TimerFire`/`RngDraw` can become verification counters.
- **D6 [H]** GC timing is observable. WeakRef and FinalizationRegistry depend on when GC runs, which depends on allocation counters. Those differ between a live run (warm session) and a replay (fresh from a checkpoint), and depend on whether `checkpoint()` ran a GC.
  - Either disable WeakRef/FinalizationRegistry in agent realms or persist the GC trigger state.
  - Assert live == replay, not replay == replay. Drop "byte-identical heap stats".
- **D7 [H]** Compiler determinism is an input to replay. Pin the `.ibc` digest in the bundle. Any HashMap-ordered emission in the compiler changes instruction counts and makes `StopAtFuel` diverge (**verify**).
- **D8 [M]** Specify how args are canonicalised before hashing: key order, `-0`, number formatting, and artifact refs mapped to an internal digest.
- **D9 [M]** Make `call_id` unique and monotonic for the whole process, so the host's `tool_result` doesn't need to echo the generation.
- **D10 [M]** `max_in_flight` queue:
  - Snapshot the args to JSON and assign `call_seq` and the key when the tool is invoked, not when it is dispatched; the guest can mutate the args object while the call is queued.
  - Define whether approval fires at invoke time or dispatch time.
  - Cancelling a queued call rejects it without dispatching.
- **D11 [M]** `recv_next` needs a single wait primitive that both replies and `InterruptHandle` can wake (a futex/Condvar). An eventfd or pipe won't work, because `RLIMIT_NOFILE=0` forbids new fds under `--sandbox-os`.

**§2.4 EffectLedger: REWORK**

- **D12 [B]** The ledger isn't durable. It only exists on `AgentTurnResult`, and a crashed worker never returns one.
  - Durability needs a write-ahead log: emit `Pending{key, tool, args_digest}` to a sink before dispatch, and `Committed`/`Failed` after.
  - In `ibex3-agent` the host already runs the tool and sees the key, so make the host own the ledger.
  - Recovering from a crash also needs a durably persisted pre-turn checkpoint. Test 5 only covers rollback inside one process.
- **D13 [B]** Keys collide after divergence.
  - Example: original seq 3 is `charge({amt:100})` and ends `Indeterminate`. On resume, seq 3 is `charge({amt:50})`. It diverges and runs live with the same `session:epoch:3` key, so the payment API returns the $100 receipt.
  - Calls after the divergence point need a fresh epoch.
  - Refuse to resume while any `Indeterminate` entry is unresolved, whether or not it matched.
- **D14 [H]** `session_id` must be supplied by the host and globally unique, not derived from the seed or randomly generated per process. Otherwise keys collide across tenants or branches, and external APIs deduplicate away real writes.
- **D15 [H]** Matching only on the prefix refires committed writes after the divergence point. Example: the original run committed A and B; the resumed run does A, B', B, so B fires twice. Return `orphaned_committed` so the host can decide.
- **D16 [M]** Replayed receipts must re-latch taint, and must resolve ArtifactIds that belonged to a process that has since died.

## E. 0015.003: APPROVE WITH REVISIONS (descope)

- **E1 [H]** "Zero false positives" isn't true. Rejecting the whole turn for an unknown tool also fires on guarded or dead code:
  - `typeof tools.readFil === "function" && tools.readFil()`
  - `tools.readFil?.()`
  - `if (false) …`
  
  Make pre-flight findings warnings by default and errors only under `strict_preflight`, and skip optional-call sites and guarded sites.
- **E2 [H]** Pre-flight and the manifest must know about persisted names. If Turn 1 persisted `tools` (or `const t = tools`), analysing the raw AST for "unbound `tools`" is wrong in both directions.
  - Feed the persisted names into Semantic and into the cache key (B3).
  - Treat any reference to a persisted callable as `open`. Say plainly that most turns in a stateful session will be open; runtime CapSec attenuation is the actual guarantee.
- **E3 [H]** Reserve tool-name segments: `then`, `toJSON`, `constructor`, `__proto__`, `prototype`, `valueOf`, `toString`.
  - A tool named `then` makes `tools.db` a thenable. `return tools.db` or `await ns` then calls the tool from promise resolution, with arguments the guest didn't choose.
  - `toJSON` is called during serialization.
  - MCP import puts these names in an attacker's hands. Build namespace objects with a null prototype and reject these names.
- **E4 [H]** MCP import trust:
  - Names containing `-` or `/` aren't identifiers. They force computed access (making the manifest open) and need a deterministic mapping with a collision check.
  - `$ref`, `$defs` and 2020-12 keywords must validate as Unknown; otherwise they produce false positives.
  - Descriptions are untrusted text headed for `.d.ts` and the prompt. Escape `*/` and cap their length.
  - Never derive the EffectClass from `readOnlyHint`.
  - **Recommend deferring MCP import**, since no consumer is named.
- **E5 [M]** The async-misuse check is only provable if an `is_async` tool always returns a Promise. Make the bridge wrap sync outcomes of `is_async` tools.
- **E6 [M]** Manifest edge cases:
  - `tools["db"]["query"]` with string-literal keys is static.
  - `const db = tools.db` should become a `db.*` prefix or set `open`.
  - `$describe` is always granted.
  - Prelude helpers that call tools should set `open`.
- **E7 [M]** Hints keyed on error-message text are brittle; use a structured VM error kind.
- **E8 [M]** Descope OOM retainer attribution (reverse reachability over a full heap after OOM), the `$_`/`$1` ring (pins large values in every checkpoint), and MCP import. Keep manifests, pre-flight, dotted namespaces, budgeted `.d.ts`, `$describe`, fuel hotspots and `render`.
- **E9 [M]** Trace output is a side channel. Shape key names carry secrets (`obj[secret]=1`), and so can StateDiff, `value_shape` and hotspots. Apply redaction to them. Errors from `output_schema` validation must not echo the value.

## F. 0015.004: APPROVE WITH REVISIONS

- **F1 [B]** `artifacts.meta()` leaks without latching taint. The `sha256` of a low-entropy secret (a PIN, a short token) can be brute-forced offline, and `byteLength` leaks too.
  - Leave sha256 out of guest-visible meta, or HMAC it with a per-session key. Replay can use an internal digest the guest never sees.
  - The same applies to `{ "$artifact": sha256 }` in `value_json`.
- **F2 [B]** Allowed sinks launder taint. `tools.summarize({doc: secretRef})` returns derived plaintext with no taint. A tool's result must inherit the taint of its tainted or artifact inputs, unless the tool is explicitly declared a declassifier.
- **F3 [B]** The sentinel can be forged. If artifact refs reach the NDJSON host as `{"$artifact": id}`, a guest can write that literal into args and reference any artifact, sealed ones included, with no brand check. Reject guest objects that contain the reserved key, or carry refs out-of-band (`artifacts:[{path,id}]` in the `tool_call` frame).
- **F4 [H]** `OpaqueHandleBrand::from_shape_id(u32)` weakens an unforgeability primitive on the product path.
  - Any caller can brand an arbitrary shape.
  - If IBS0 restore renumbers shapes, a persisted u32 can alias a shape the guest can construct.
  - Recover the brand from a hidden template root slot instead (object identity survives a snapshot), and keep the constructor crate-private.
  - Test `structuredClone(ref)`, `Object.create(ref)` and `Reflect.ownKeys(ref)`.
- **F5 [H]** Gaps in redaction:
  - The guest controls `error.name` (`e.name = secret`, or a `get name()` accessor), so take the "structural name" from the identity of the intrinsic constructor, not from the property.
  - Function names in `vm_frames` can be set at runtime (`({[secret]: function(){throw 1}})[secret]`). Redact frame names once the session is tainted.
  - Streaming `log` frames from 0015.005 go out mid-turn, so check taint when each frame is emitted, not "at turn boundaries".
  - Ledger args in `render()` need redacting too.
- **F6 [H]** State the taint model plainly:
  - Taint is a monotonic high-water mark per heap lineage, and redaction is best-effort against low-bandwidth channels. `blocked_taint_mask` on sinks is the hard boundary.
  - Once a secret is read, the session stays redacted for good.
  - The documented pattern should be: read secrets in a disposable `fork()`, forward them by sealed ref, then drop the fork.
- **F7 [H]** Artifact lifetime: refs that are rolled back or garbage-collected never free their store entries, so `max_total_artifact_bytes` runs out after enough plan/rollback cycles. Refcount entries from live handle tables (session plus checkpoints) and sweep the tables on GC.
- **F8 [M]**
  - Bytes adopted from `ToolOutcome::Bytes` count toward the heap limit.
  - Async replies need Artifact, Bytes and Slab variants.
  - Writes from `fromBytes` in one fork are invisible to its siblings.
  - The artifact budget is per lineage.
- **F9 [M]**
  - `grep`/`lines` over 10 MB: charge fuel per byte scanned (C3) and cache a line index per entry.
  - Define how byte-offset `text()` handles a split UTF-8 character.
  - Make case-insensitive `grep` ASCII-only.
- **F10 [M]**
  - Cut the pre-shaped JSON fast path driven by `output_schema` until a benchmark shows it's needed.
  - Move the `transfer()` audit out to an immediate VM fix (A5), and add `resize()` and `structuredClone` transfer lists on host-arena buffers to it.

## G. 0015.005: REWORK/CUT

Split it into three RFCs:
- **(i)** Protocol v1 hardening: approve with revisions.
- **(ii)** Pool, approvals and pause: rework.
- **(iii)** seccomp and the SDKs: rework or cut.

**Pool**
- **G1 [B]** `fork_batch` runs N branches with live write tools, so each write happens N times. Because branches share `session_id`, they also share idempotency keys; the external API deduplicates, and branches "succeed" with another branch's receipt.
  - Default every speculative path (`fork_batch`, `eval_batch`, `plan`, `eval_with_heap_rollback`) to read-only attenuation.
  - Writes need an explicit opt-in and a separate session id per branch.
- **G2 [H]** Sharing `Arc<ToolRegistry>` across threads silently requires every tool handler to be `Send + Sync` and safe to call concurrently. That is an API break. `RealmTemplate` must be `Sync`; **verify** that no `unsafe impl` was added.
- **G3 [H]** With a shared aggregate `TaskBudget`, which branch hits the cap depends on scheduling, so results are nondeterministic and can't be replayed. Partition it deterministically (budget/N) by default.
- **G4 [M]** Define `adopt(branch)`; without it, `fork_batch` can't continue a tree search. Delete VmPool rather than keeping it beside AgentPool.

**Approvals and pause**
- **G5 [H]** A sync tool can't "park on a HostPromise".
  - Option 1: require approval-gated tools to be `is_async` at registration.
  - Option 2: block inside the native with an interruptible wait.
  - Silently switching a sync call to a Promise changes what the guest sees.
- **G6 [H]** While waiting for approval, suspend the turn's wall-clock deadline (with a separate approval timeout) and free the `max_in_flight` slot. Otherwise every human approval kills the turn.
- **G7 [M]** Simpler alternative for most harnesses: approve the static manifest (`max_effect` and the set of write tools) before the turn runs. Nothing parks, the sync problem disappears, and there's nothing to journal. Keep mid-turn approval only for policies that depend on args.
- **G8 [M]** Pause needs a few rules, or it should be deferred until someone needs it:
  - While paused, reject other commands with `busy`.
  - Suspend deadlines.
  - Pause only at safe points, never inside a native that holds the ArtifactStore lock.
  - Redact the frames sent in `paused`.

**Protocol**
- **G9 [H]**
  - `read_line` allocates without bound before the length check. Read into a fixed buffer and discard up to the next newline.
  - `artifact_put` via "length-prefixed / fd" breaks NDJSON framing. Passing fds needs SCM_RIGHTS over a Unix socket (stdin is a pipe), and `--sandbox-os` denies `recvmsg` and sets `RLIMIT_NOFILE=0`. Use base64 only.
- **G10 [H]** Non-blocking stdout is a trap:
  - `O_NONBLOCK` applies to the shared open file description.
  - Partial writes of frames larger than `PIPE_BUF` corrupt NDJSON.
  - Use a writer thread with a bounded queue. It may drop log frames (and count them) but never protocol frames, and it must be spawned before seccomp.

**seccomp**
- **G11 [B]** The arch check doesn't stop x32. x32 syscalls arrive with `AUDIT_ARCH_X86_64` and `nr | 0x40000000`, so also kill on `nr >= 0x40000000`.
- **G12 [B]** The W^X filter can be bypassed:
  - `personality(READ_IMPLIES_EXEC)`: the kernel adds `PROT_EXEC` to later `mmap`/`mprotect(PROT_READ)` calls after seccomp has already checked them.
  - `pkey_mprotect` takes a `prot` argument.
  - `shmat(…, SHM_EXEC)`.
  
  Deny `personality` except the query form, filter `pkey_mprotect` on its args, and deny SysV shm.
- **G13 [B]** Use an allowlist, not a denylist. The denylist misses at least:
  - `kill(-1, SIGKILL)`, `tgkill` and `pidfd_send_signal` aimed at other processes owned by the same user.
  - `prlimit64` on other pids.
  - `ioctl(TIOCSTI)`.
  - `memfd_create`.
  - `link`/`symlink`/`mknod`, `fchmodat2` (added in 6.6), `uselib`.
  - The new mount API (`fsopen`, `open_tree`).
  - `setns`/`unshare`, `process_madvise`.
  - Whatever the next kernel adds.
  
  The worker's legitimate set is small:
  - read/write on fds 0–2
  - `mmap`/`mprotect` without EXEC, `munmap`, `madvise`, `mremap`, `brk`
  - `futex`, `getrandom`, `clock_*`, `nanosleep`, `sched_yield`
  - `rt_sig*`, `sigaltstack`, `exit`, `close`, `rseq`, `set_robust_list`
  - `tgkill` on itself
  - `clone` with thread flags
  
  Use `RET_KILL_PROCESS` for exec- and ptrace-class calls so an exploitation attempt is loud.
- **G14 [H]** Denying `clone`/`clone3` outright forbids any thread created later (G10's writer thread, an in-worker pool). If threads are allowed: glibc ≥ 2.34 tries `clone3` first and falls back to `clone` only on `ENOSYS`, and `clone3`'s flags live in memory where they can't be filtered. So return `ENOSYS` for `clone3` and filter `clone` on its arguments.
- **G15 [H]** Scrubbing the environment:
  - `remove_var` after the reader thread exists races glibc's `getenv` (and is `unsafe` in Rust 2024). Do it before spawning any thread.
  - `unsetenv` leaves the original envp strings in memory and in `/proc/self/environ`. Zero them.
  - The real fix: the reference clients spawn the worker with `env_clear()`.
- **G16 [M]**
  - Close inherited fds with `close_range(3, ~0U, 0)`; looping to 1024 misses higher fds.
  - Preload anything that's loaded lazily, such as `libgcc_s` for unwinding, before installing the filter.
  - Use the `libc` crate (likely already in `Cargo.lock` transitively, **verify**) instead of hand-coding syscall numbers per arch.
  - aarch64 has no legacy `open`, `fork`, etc., and qemu-user can't run seccomp, so it will be untested. Ship x86_64 only, or test aarch64 on real hardware in the async lane.
- **G17 [M]** Never install seccomp inside the `cargo test` process (TSYNC would apply it to every harness thread), and never `fork()` from it. Run `ibex3-agent --sandbox-os --selftest` as a subprocess. Where the CI sandbox forbids `seccomp()` (for example gVisor), skip with a loud message.

**SDKs**
- **G18 [H]** Cut the SDKs from this LLP, or get explicit human approval (A1).
  - About 250 lines can't cover ~20 commands plus approvals and pause.
  - Smoke tests that run in neither the blocking set nor the async lane will break unnoticed on the first protocol change.
  - The golden NDJSON transcripts are the contract.

---

## H. Cross-RFC interaction index

| Interaction | Trap | Ref |
|---|---|---|
| Scope transform × closures/`const` | Split-brain `let`, `const` lost, TDZ and block scope in `finally`, fuel-stop `finally` | B1, B2 |
| Scope transform × CompileCache/PreparedTurn/pre-flight | Output depends on persisted names and the registry, but neither is in the key | B3, E2 |
| Wrapper × user code | `const input` SyntaxError; `__ibex_scope` is a free identifier | B5 |
| Workspace × async IIFE/driver/manifest | Module evaluation that awaits or calls tools isn't driven; imported tool use is invisible to the manifest | C5, C6 |
| Rollback/plan × taint/epoch/budget | Taint laundering, key reuse, budget refund | B6 |
| Fork/pool × idempotency/RNG | Identical keys and UUIDs across branches; writes repeated N times | B7, G1 |
| Approval override × replay/ledger | Rewritten digest causes replay mismatch and makes resume refire writes | D3 |
| Resume × divergence | Same key reused with different args; committed writes orphaned | D13, D15 |
| Artifacts × replay/ledger | Bytes/Slab/Artifact can't be journaled; receipts reference ArtifactIds from dead processes | D4, D16 |
| Brand × RealmTemplate/IBS0 | A raw u32 shape id can alias another shape | F4 |
| Redaction × streaming logs/frames/trace/meta | Emitted mid-turn; guest-controlled names; shape keys; sha256 | F1, F5, E9 |
| Abort × microtasks | Guest reactions run after the abort, or in the next turn | D2 |
| Checkpoint GC × WeakRef × replay | GC timing is observable and differs between live and replay | D6 |
| seccomp × threads × glibc × NOFILE | `clone3` EPERM, threads spawned late, env race, wakeups needing fds | D11, G14, G15 |
| Fuel × natives | Uncalibrated charges; no interrupt polling | C1–C3, F9 |

## I. Recommended landing order

1. **Standalone fixes now (issues, no RFC):** the spoof fix, the CompileCache key, PBKDF2 and compression fuel in chunks with interrupt polling, `transfer()`/`resize()` on host-arena buffers, and VmPool rebinding caps.
2. **0015.000 minus §2.3:** the file split, worker unification, checkpoints with taint/epoch/budget kept monotonic per lineage, single-`Vm` fork that reseeds, and the turn-end policy for leftover async work.
3. **0015.002 §2.1–2.3:** the driver, wall-clock-to-virtual-time advances, the generation fence, the microtask purge on abort, and a journal of external inputs only.
4. **The AST-level snippet compiler** with the live-scope persistence from the revised §2.3, plus the core of 0015.003 (manifest, pre-flight, namespaces).
5. **0015.004 with F1–F7 fixed, and 0015.001.**
6. **Only with a named consumer and a NOT-DOING offset:**
   - EffectLedger as a write-ahead log owned by the host
   - Approvals limited to async tools, or approval of the manifest before the turn
   - The pool, with writes off by default
   - seccomp (allowlist, x86_64 only)
   - The SDKs
