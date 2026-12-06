# Panel seat review: LLP 0015

**Caveat:** I was told to use no tools, so nothing here is checked against `94bf5b7`. I take the document's file and line claims as given, and my "missed gaps" are candidates, each with the check that would confirm it.

**Verdict:** G1, G2 and G7 are load-bearing. G5 is worth doing but draws the boundary in the wrong place. G3 and most of G4 are issues, not RFCs. G6 is worth more reframed as a capability manifest. In-repo SDKs and `prelude_sources` conflict with the rules.

## Part 1: Critique

### Foundational flags

- **The bar does not cover this work.** `NOT-DOING.md` says everything not required by the Exact3/Hermes bar "does not exist", and the agent runtime is not derivable from it. Before 0015 adds more, either trade a line in or state that agent work lives only in leaf crates and never spends core budgets.
- **Seven sub-RFCs up front is the speculative-spec pattern.** Each needs an implementer and a date, and agent-authored design docs need explicit human approval. Write the three or four that need real design and file the rest as issues. Also check `llp/current/` headroom against the cap of 15.
- **`prelude_sources` (G3) breaks a [check] rule.** A prelude can be built ahead of time, so the API should take `ibex3c` bytecode or a prebuilt template image, never source strings.
- **In-repo Python/TS SDKs (G4)** add two toolchains that the five 60-second checks cannot cover. With no backward compatibility before 1.0, they would break on every protocol change.
- **`sandbox.rs` is at least 1,280 lines** by the document's own citations. G1, G2 and G3 all land there, so split it first.
- **"8.8 to 10/10" is unmeasured.** Replace it with three async-tracked numbers: snippet compile-plus-run latency (p50/p99), first-try success on a pinned corpus of recorded LLM snippets, and bytes returned per turn.

### G1: snippet compilation (load-bearing, highest frequency)

- **Simpler design:** stop wrapping text. Add a compile-unit kind that treats the parsed program as an async function body (Oxc can allow top-level `return`). The trailing `ExpressionStatement` becomes the return value and spans stay original, so G1.1 and G1.2 disappear together.
- **Wrapper escape:** with text concatenation, a snippet containing `})();` reaches module top level. That grants no authority, but it corrupts diagnostics and the default-export contract.
- **Completion values:** do not implement full `eval` semantics. Return only the top-level last expression, and emit a hint for a trailing `{a, b}` block.
- **Bindings (G1.3):**
  - **Redeclaration:** LLMs redeclare `const` constantly, so persisted bindings should be redeclarable across turns.
  - **Checkpoints:** bindings must live in heap state so `rollback` and `fork` restore them.
  - **Retention:** persisted bindings hold memory, so list them with sizes.
  - **Code sharing:** share the transform with `ibex-repl` rather than copying it.

### G2: async replay (more load-bearing than presented)

- **G8 depends on it.** G8 defers mid-frame suspension because "async `ReplayBundle`" covers pause and resume, and G2 says that is unwired.
- **Act now:** a defined, serialized, never-emitted `PromiseSettle` is the worst state. Until it is wired, the recorder should refuse async sessions or mark the bundle non-replayable; otherwise delete the variant.
- **Order is not enough.** What matters is where each settlement interleaves with timers and microtasks. Record one totally ordered input journal at the `TurnDriver` choke point.
- **Replay as a registry.** Implement replay as a stub `ToolRegistry` plus a journal-fed driver, not a mode inside `sandbox.rs`.
- **Verify divergence detection.** Replay should compare tool name and argument hash per sequence number and fail with "diverged at seq N".
- **Audit other inputs:**
  - `Date` and the host timezone
  - `Math.random`
  - `WeakRef`/`FinalizationRegistry` timing after a restore
  - interrupt arrival points
  - web-core randomness, if G3 lands

### G3: web-core and prelude (worth doing, not an RFC)

- **The `--web-core` flag is plumbing.** File it as an issue.
- **Keep the `.d.ts` small.** LLMs already know `URL`, so spend tokens declaring what is absent (`fetch`, `fs`, `process`, `require`).
- **Check native cost.** Compression and PBKDF2 are long-running natives, which matters for the fuel question under missed gaps.
- **Harden the prelude.** Freeze it so one turn cannot poison helpers for later turns.

### G4: protocol and SDKs (split it)

- **Parity is mechanical.** `plan` and the budget flags are issues.
- **Defer streaming logs.** Most turns take milliseconds, and streaming brings backpressure problems: a guest spamming `console.log` can block the worker on a full pipe.
- **Replace SDKs with a contract.** Use a versioned protocol, a golden-transcript test inside the existing `test` check, and at most one thin reference client out of repo.
- **Verify protocol hardening:**
  - maximum stdin frame length
  - version handshake
  - exit on stdin EOF
  - console buffer cap
  - a cancel frame for in-flight host tools

### G5: OS sandbox (valuable, wrong boundary)

The recent GC-rooting fixes show a VM escape is not hypothetical, so defense in depth is justified.

- **Policy lives inside the cage.** `ToolRegistry` grants, `TaskBudget` and `taint_mask` sit in the same address space as the VM. After an escape, the worker can still emit any `tool_call` frame, and seccomp does not stop that. The host must re-check grants and budgets, which is roughly 30 lines of client logic.
- **Cheap hardening first** (file as issues):
  - close inherited file descriptors above 2
  - scrub the environment, since the harness's API keys are in worker memory
  - `PR_SET_NO_NEW_PRIVS`
  - `PR_SET_DUMPABLE=0`
  - `RLIMIT_CORE=0`
- **Hand-rolled seccomp traps:**
  - the architecture and x32 check
  - `TSYNC` across `VmPool` threads
  - lazy `getrandom` from `HashMap` seeding
  - `clone3`, whose arguments BPF cannot filter
  - panic paths that open files
  - syscall drift across libc versions
- **Recommendation:** support `--sandbox-os` only on a static-musl build, and deny `PROT_EXEC` outright. A no-JIT VM can do that; most runtimes cannot.

### G6: static pre-flight (lower value as specified)

- **Little is checkable.** Most arguments are variables, so only tool names and object-literal keys can be checked.
- **False positives cost a turn.** Shadowed `tools`, aliasing and `anyOf` schemas all risk rejecting valid code.
- **A second validator will drift.** Run the existing runtime validator over a value with `Unknown` holes instead.
- **`plan` already covers the taken path.**
- **Do the cheap part now:** add did-you-mean on the cold runtime error path.
- **Keep it out of `ibex-compile`.** The pass belongs in `ibex-agent`.
- **Better payoff:** the same AST pass is worth more as a capability manifest (idea 1).

### G7: large payloads (load-bearing, and currently ironic)

The VM exists to share data with Rust without JSON, yet the agent bridge is JSON with a 4 MiB cap.

- **Use the seam.** In-process, a tool returns bytes or records and the guest gets a read-only `ArrayBuffer` or pre-shaped rows through the existing zero-copy path.
- **The worker needs a binary side channel.** Length-prefixed frames would do; base64 in NDJSON would not.
- **Two primitives are conflated.** Readable large blobs and sealed references (pass to a tool, cannot read) are different things. Sealed references give per-value secrecy without hot-path taint.
- **Lifetime is the trap.** Checkpoints and replay bundles must reference artifacts by content hash, and `drop_checkpoint` must release them.
- **External bytes need their own budget.**
- **Do not call it `vfs`.** That invites Node `fs` creep.

### Missed gaps to verify

1. **Native fuel and interrupt coverage.** Check whether long natives burn fuel and poll `InterruptHandle`: regex backtracking, `sort`, `repeat`, `JSON.parse`, PBKDF2, decompression. If not, `Abort` cannot stop `/(a+)+$/`, and that is a P0.
2. **Late settlements after rollback or cancel.** An async result from a rolled-back timeline must be dropped by an epoch check.
3. **Host-authoritative policy**, as described under G5.

## Part 2: New ideas

### 1. Static capability manifest with per-turn attenuation

- **(a) Pain:** a harness must approve or run a snippet without knowing which tools it can reach, and injected data can steer a turn toward tools nobody intended.
- **(b) Design:**
  - At compile time, collect the static `tools.x.y` paths.
  - Mark the manifest `open` if `tools` escapes through aliasing or computed access.
  - Return `{tools, max_effect, open}` from the compile.
  - `run` with `grant: "manifest"` attenuates the turn to exactly that set through the existing CapSec grants.
  - Enforcement is at runtime, so the analysis need not be sound.
  - Trap: functions persisted from earlier turns must carry their own manifests.
- **(c) Why in the VM:** only the compiler has resolved scopes for free, and only the VM can enforce the result unforgeably.

### 2. Durable turns: replay-to-live with idempotency keys

- **(a) Pain:** a tool that takes hours (such as human approval) pins a worker, a crash loses the turn, and retries re-fire side effects.
- **(b) Design:**
  - Build on the G2 journal: restore the checkpoint, replay the journal prefix against stubs, then switch to the live registry at the first unjournaled call.
  - Give each call a deterministic `call_id` of (session, epoch, seq) and hand it to the host as an idempotency key.
  - Let `EffectClass` decide whether an unacknowledged call is retried or surfaced.
- **(c) Why in the VM:** bit-exact resume needs deterministic fuel and virtual time. It also gives what mid-frame suspension would have, without serializing a `CallFrame`.

### 3. Turn receipts, result registers and partial progress

- **(a) Pain:** agents spend tokens printing state, lose everything on a fuel stop, and get oversized results truncated blindly.
- **(b) Design:**
  - `run_result` carries a receipt: tool calls, fuel and heap delta, and bindings changed with `ShapeTable` summaries.
  - An over-budget result returns a summary and stays in the session as `$1`.
  - On a stop, bindings assigned so far persist and the receipt names the stop line.
  - It is assembled after the turn, so it is all cold path.
- **(c) Why in the VM:** heap shapes and bindings are invisible to a harness without spending model tokens.

### 4. Tool-surface scaling

- **(a) Pain:** with 200 or more tools, the full `.d.ts` costs tens of thousands of tokens per session.
- **(b) Design:**
  - Use dotted namespaces in the registry.
  - `emit_dts` takes a prefix, a byte budget and a detail level.
  - `describe` takes a `query`.
  - An in-guest `tools.$describe(prefix)` returns signatures without a host round trip.
  - `init_tools` accepts the MCP `tools/list` shape directly.
  - Measure that template reset stays near 33 µs at 2,000 tools.
- **(c) Why in the VM:** the registry is the single source for runtime objects, validation and types, and a harness-side filter would reimplement all three.

### 5. Repair hints and an environment card

- **(a) Pain:** LLMs write `require('fs')`, `fetch`, `process.env` or `Buffer`, get a bare `ReferenceError`, and burn turns guessing.
- **(b) Design:**
  - Keep an embedder-extensible table from absent identifier to hint (for example `fetch` to `tools.http.get`).
  - Add did-you-mean over registry names.
  - Attach both as `hint` on `ThrownReport` and `CompileDiagnostic`.
  - Have `describe` emit an environment card of about 300 tokens covering what exists, what does not, budgets and session semantics.
- **(c) Why in the VM:** it knows the failing identifier and the realm's contents structurally, where a harness would be matching message strings.

## Recommended breakdown

| Rank | Sub-RFC | Covers | Impact | Complexity |
|---|---|---|---|---|
| 1 | `0015.000` Turn contract | G1, receipts (idea 3), hints (idea 5) | Very high | Low to medium |
| 2 | `0015.001` Input journal | G2, durable turns (idea 2), nondeterminism audit | High | Medium |
| 3 | `0015.002` Tool-surface scaling | Idea 4, the `.d.ts` part of G3 | Medium to high | Low to medium |
| 4 | `0015.003` Capability manifest | Idea 1, with G6 pre-flight as a by-product | Medium to high | Medium |
| 5 | `0015.004` Authority boundary | Host-authoritative policy, G5 seccomp | High | Medium, with ongoing maintenance |
| 6 | `0015.005` Bulk data plane | G7 via the seam, sealed references, artifact lifetime | High | High |

I would write `.000` and `.001` now and the others only when an implementer starts. `.005` ranks last on complexity, but its in-process stage is cheap and could move up.

- **File as issues, not RFCs:**
  - split `sandbox.rs`
  - the native-fuel audit
  - the async-recording guard
  - the cheap worker hardening
  - `--web-core`
  - precompiled prelude
  - protocol parity and hardening
  - the benchmark corpus
- **Do not do:** in-repo SDKs, streaming logs for now, and a `vfs`.
