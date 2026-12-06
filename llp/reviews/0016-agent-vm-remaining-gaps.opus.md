# Panel Seat Review: LLP 0015

**Basis.** I used no tools, as instructed. This review covers the LLP text and rules as pasted, not `HEAD`. I have not verified the line references or the "exists on HEAD" claims. Anything I list as a missed gap is a hypothesis to check.

---

## Part 1: Critique

### Foundational flags

1. **The document does not honor the scope fence.** NOT-DOING's bar is Exact3 data modules at ≤1.0× Hermes. `ibex-agent` is already outside that bar, and 0015 widens it again without naming what comes off the doing-list. Each sub-RFC should land with a one-line "unblocks X" and a removal. Below I propose concrete removals (SDKs, a VFS, seccomp) as the price.

2. **G3's `prelude_sources` breaks a [check] rule as written.** The rule says nothing is compiled at runtime that could be built ahead of time. Embedder preludes are known at the embedder's build time.
   - Correct design: `ibex3c` emits a frozen prelude template image (`IBS0`) offline, and `ibex-agent` boots from it.
   - This is also faster than compiling at boot.

3. **"8.8/10 → 10/10" is not a measurement.** The project's rule is that benchmarks and code are the authority.
   - Replace the score with a pinned corpus of real LLM-written snippets, run async and non-blocking.
   - Track first-try success rate, diagnostic-position correctness, replay fidelity, and turn p50/p99.
   - Without this, G1 and G6 cannot be shown to work.
   - Per RULES §Agents, adding that corpus counts as apparatus and needs explicit human approval.

4. **Working-set budget.** Seven sub-RFCs plus 0015 would take 8 of 15 slots. Under the implementer-and-date rule, write each sub-RFC when someone starts it. Do not pre-write all seven from this panel.

5. **Hot path.** None of G1–G7 needs `dispatch.c` changes if done right. Naive designs would touch it in two places:
   - G7: adding a new handle value kind to the value representation.
   - G2: recording microtask order inside the VM.

   Both are avoidable; see below.

### Per-gap verdicts

**G1: load-bearing, priority #1. The root bug is the string wrapper; fix it in the AST, not with offsets.**

- **Build the wrapper as an Oxc AST that keeps the original spans.** This fixes compile diagnostics and runtime throw-site stacks together.
  - Trap: patching a column offset into `CompileDiagnostic` alone leaves `ThrownReport` positions wrong.
- **Trailing expression.** Rewrite only a top-level final `ExpressionStatement` to `return (expr)`.
  - Do not emulate full completion-value semantics (`if`/`for` completion values).
  - Handle `{ a, b }` as a final statement the way devtools consoles do: if it parses as a block but reparses as an object literal, take the object.
- **Missed trap: top-level `import` inside the IIFE is a syntax error** with a baffling message.
  - Hoist `ImportDeclaration`s to module scope; turns are already ESM.
  - Resolve imports only against the prelude module map.
  - For anything else, emit a diagnostic that lists the available specifiers.
- **Preserve top-level `return`.** Oxc has an option to allow return outside a function.
- **Binding persistence needs one implementation**, moved out of `ibex-repl/src/transform.rs` rather than copied ("Delete; don't deprecate"). Pin these semantics now:
  - (a) Redeclaring `const x` in a later turn must succeed. LLMs do this constantly.
  - (b) A throwing turn keeps the bindings assigned before the throw (notebook semantics). Rollback is the undo.
  - (c) Bindings must live in the heap, not a Rust-side map, so `IBS0` checkpoint and fork capture them.
  - (d) If CapSec lockdown freezes `globalThis`, persisting via globals fails. Prefer a session-private scope object, which also stops snippets from clobbering `tools` or prelude names. Check whether `transform.rs` already does the scope analysis this needs.
- **Second-order effect on results.** Once trailing expressions work, many more results will be Map, Set, BigInt, Date, cyclic, or class instances. Result encoding must fall back to `inspect_fmt`/`ShapeTable` summaries and never fail the turn.
- **Second-order effect on memory.** Persistence makes the session heap grow without bound. It needs a session heap ceiling in `TaskBudget` and per-binding retained size in `describe`.

**G6: real but small. Merge it into G1's pass: one parse, one AST.**

- Keep it in `ibex-agent`. `ibex-compile` should not learn about tools.
- Emit only diagnostics that are certain to be right:
  - `tools` resolves to the global (skip if shadowed or aliased);
  - the tool name is a static member;
  - the argument is an object literal with no spread;
  - the checked value is a literal.

  Stay silent on everything else.
- Add a runtime counterpart: when a call on the tools namespace throws "not a function", add did-you-mean to `ThrownReport` in the throw slow path. This covers dynamic cases at zero hot-path cost.
- `plan` still has a role: it catches control-flow-dependent errors that a microsecond static pass cannot.

**G2: load-bearing for evals and debugging, but the described event shape looks insufficient.**

- `{seq, fulfilled, value}` records which promise settled and in what order. It does not record when, relative to guest execution.
- For determinism, the TurnDriver should settle host promises only at macrotask boundaries, and each record should carry that boundary index (`at_tick`).
- Put tool name and args digest on the call event. On replay, fail with a precise divergence report when the guest's calls differ. That is what makes replay a regression test rather than a value feeder.
- Put `SyncCapReturn` and `PromiseSettle` under one sequence counter. All of this is driver-level; the VM does not change.
- If this program doesn't wire `PromiseSettle`, delete the dead variant.
- **The bigger gap under G2 is a nondeterminism inventory.** Replay is only as good as the sources it virtualizes:
  - `Math.random`;
  - `Date.now` and `new Date()`;
  - `performance.now`;
  - `crypto.getRandomValues` and `randomUUID` (once G3 lands);
  - `FinalizationRegistry`/`WeakRef` timing, which depends on GC;
  - `Intl`, locale, and timezone defaults.

  Test: replay the same bundle in two fresh VMs and require byte-identical output and heap stats.

**G3: load-bearing and mostly wiring.** Beyond the AOT-prelude fix:

- (a) Generate the web-core `.d.ts` from the same table that installs the natives. Build it; don't commit it.
- (b) Check for `structuredClone`. It is probably the global that LLM code reaches for most often, and it is absent from the listed Tier 1.
- (c) `crypto.getRandomValues` and `randomUUID` must draw from the session's seeded source, or G2 breaks.
- (d) `AbortSignal.timeout` must run on the TurnDriver's virtual time.
- (e) `fetch` stays a tool, not a global.

**G4: split it.**

- **Protocol completeness: yes, cheap.** Add `plan`, bounded streaming logs, budget flags, and record/replay frames.
  - Put a protocol version in `describe`. Pre-1.0 the protocol breaks freely, so mismatched clients must fail loudly.
  - Streaming-log trap: if the host doesn't drain stdout, the worker blocks mid-turn. Cap bytes and frames per turn, emit a `truncated` marker, and never let a host pipe stall the guest past a bound.
- **SDKs: no.** Two first-party SDKs in two more languages mean packaging, CI, and an implied stability promise that "no backward compat before 1.0" forbids.
  - Ship golden NDJSON transcripts as the conformance spec.
  - At most, include one ~200-line reference client as a test fixture.
  - Add "no first-party SDKs before 1.0" to NOT-DOING.

**G5: real defense-in-depth for LLM code running through computed-goto C, but the worst leverage per unit of complexity.** Serious harnesses already run workers in containers, microVMs, or gVisor. If you do it:

- Use `no_new_privs`, `setrlimit`, and an allowlist seccomp filter with default EPERM.
- Install it after all files and templates are opened.
- Traps with zero external crates:
  - BPF must be hand-rolled per architecture; x86_64 and aarch64 syscall numbers differ.
  - `clone3` must return ENOSYS so glibc falls back to `clone`, whose flags can be inspected; allow `CLONE_THREAD` only (`VmPool` spawns threads).
  - `io_uring_setup` must be denied. A denylist would miss it, which is why an allowlist is required.
  - The allocator needs `mmap`/`munmap`/`mremap`/`madvise`/`brk`; also allow `getrandom`, `rt_sigreturn`, and `sigaltstack`.
- CI must actually exercise the filter, as an async job rather than a blocking check.
- Rank it last, or trade it away (see the breakdown).

**G7: load-bearing, and likely the biggest context-economy win. But "vfs" is scope creep, and a new `ArtifactRef` value kind would touch the value representation.**

- Build artifacts on what the VM already has: zero-copy host-backed buffers and strings.
  - An artifact is a branded, frozen object wrapping an external read-only ArrayBuffer or string, plus a handle id.
  - The guest slices and greps with its own RegExp and TextDecoder, so no regex crate.
  - When an artifact is passed to Tool B, the bridge sees the brand and forwards the handle id, not the bytes.
- Traps:
  - (a) ES2024 `transfer()`/`transferToFixedLength()` on a host-backed buffer must copy or throw, never detach host memory.
  - (b) `IBS0` cannot serialize host memory. Checkpoints store handle ids, and the host re-resolves them on rollback or fork.
  - (c) Replay records a content digest, and the host re-supplies the bytes.
  - (d) Taint is session-level and monotonic. The useful privacy property is "holding or passing a handle doesn't taint; reading bytes into the guest does."
  - (e) Cover the output direction too: large guest results should become host artifacts, not JSON in the transcript.

### Likely-missed gaps (verify on HEAD)

- **M1. Nondeterminism inventory.** See G2 above.
- **M2. Cancellation does not propagate to the host.** On `Abort` or budget exhaustion, in-flight async tools probably get no cancel signal, so aborted turns leak running side effects.
  - Pass a cancel token to async tool callbacks.
  - Add a `cancel_tool` NDJSON frame.
- **M3. No fan-out cap.** `Promise.all(rows.map(tools.x))` over 5,000 rows is bounded in total by `max_total_tool_calls` but not in concurrency. Add `max_in_flight`, with queueing in the driver.
- **M4. Result-encoding degradation.** See G1.
- **M5. Session heap growth from persistence.** See G1.
- **M6. Double effects after retry.** The auto-respawn that G4 wants SDKs to do implies re-execution, and nothing stops a respawned worker from repeating effects. Idea 1 addresses this.

---

## Part 2: New ideas

### 1. Resumable turns: effect journal and prefix replay

- **Pain.** A script makes four effectful calls, then throws on step 5. Re-running the fix duplicates emails and tickets. The harness cannot tell which calls committed.
- **Design** (all in the driver):
  - Every tool call gets a deterministic idempotency key `(session, turn, seq)`, passed to the host callback.
  - Every turn result includes an ordered `EffectLedger` of `(tool, EffectClass, args digest, outcome)`.
  - `run` accepts `resume_from: ledger`. For the matching prefix of write-class calls, the driver returns the recorded outcomes. The first divergence switches to live execution.
  - Read-class calls go live by default.
  - This reuses the G2 machinery.
- **Why inside the VM.** Only the driver knows the deterministic call order and can splice recorded outcomes into promise settlement. A wrapper outside can observe calls but cannot match them against a rewritten script.

### 2. Deterministic stop explanations

- **Pain.** "Fuel exhausted" or OOM arrives with no location, so the LLM guesses and burns a turn.
- **Design for fuel.** With profiling on, cap the countdown at a quantum (about 16k units) so the existing refill slow path runs periodically, and sample `(mod_id, pc)` there.
  - No `dispatch.c` change; with profiling off, the code is today's code.
  - Samples are deterministic because fuel is.
  - On stop, report the top three source lines by fuel share, mapped through G1's original spans.
- **Design for heap.** On OOM or heap-budget stop, run the `.heap` ShapeTable composition plus a retainer walk from session bindings.
  - Example: "92% of heap: 1.2M `{id,name,payload}` reachable from `rows`."
  - The OOM latch path is already slow, so this costs nothing extra on the fast path.
- **Why inside the VM.** Only the VM has pc→span mappings and shapes, and the feature costs nothing when unused.

### 3. Schema-shaped tool results

- **Pain.** A tool returns 10k rows. They go to JSON text, then through a generic parse, then into dictionary-mode objects. It is slow, and a typo like `row.nmae` silently yields `undefined`.
- **Design.**
  - Tools can optionally declare an output schema, using the same JSON Schema machinery as inputs.
  - Flat object and array outputs materialize through the existing Contract eager pre-shaped path, straight from serde values with no JSON text.
  - Output types are emitted into `.d.ts`.
  - The G6 pass can then flag `.nmae` on known-shape results in simple cases.
- **Why inside the VM.** Pre-shaping is the VM's core competency, and this reuses an existing measured path (~50 µs for 4,096 rows) instead of adding new apparatus. It is the most on-mission idea here.

### 4. Token-budgeted turn report

- **Pain.** Every harness reinvents result rendering for the model. Poor renderings waste tokens and hurt self-repair.
- **Design.** `TurnReport::render(max_bytes)` in `ibex-agent` produces:
  - a value summary;
  - head and tail of logs, with elided counts;
  - errors with a code frame in snippet coordinates, plus did-you-mean;
  - the stop explanation from idea 2;
  - budget used and a ledger summary;
  - a session binding delta (added, changed, removed), computed by slot identity rather than a deep diff.

  The output is deterministic, so replay diffs are meaningful. Expose it as a `run_result` field.
- **Why inside the VM.** The VM has spans and shapes and can compare identities cheaply. Outside, you would have to serialize the heap to diff it.

---

## Recommended breakdown, ranked by impact vs. complexity

| # | Sub-RFC | Contents | Impact | Complexity |
|---|---|---|---|---|
| **0015.000** | Snippet front-end | G1 + G6, import hoisting, runtime did-you-mean, result-encoding fallback | Very high | M |
| **0015.001** | Turn report and stop explanations | Ideas 2 + 4 | High | S–M |
| **0015.002** | Web core and AOT prelude images | G3, built offline; seeded crypto; virtual-time timeouts; generated `.d.ts` | High | S |
| **0015.003** | Host artifacts and shaped results | G7 + idea 3; `transfer()` fix; checkpoint handle story | High | M |
| **0015.004** | Determinism, async replay, resumable turns | G2 + M1 + idea 1 + M2/M3 (cancellation, `max_in_flight`) | Med–high | M–L |
| **0015.005** | Worker protocol completion | G4 without SDKs; version handshake; bounded streaming; golden transcripts | Medium | S |
| *(0015.006)* | Linux self-sandbox | G5 | Medium (security) | L, platform risk |

**Ordering rationale.**
- 000 removes the most common failures: silent `undefined` and wrong positions.
- 001 depends on 000's original spans.
- 004 comes late because it is the most stateful piece and needs 003's artifact digests.

**Trade to satisfy NOT-DOING.** Ship six, not seven. Land these NOT-DOING additions with 000:
- no first-party SDKs before 1.0;
- no guest VFS;
- no bare-specifier resolution in snippets;
- no per-value taint.

Move G5 to NOT-DOING as well, with a deployment note pointing at containers or microVMs.

**Rule compliance.** Everything above needs zero `dispatch.c` instructions and zero new crates; Oxc is already present. The only VM-side change, `transfer()` semantics on external buffers, is a correctness fix that is needed regardless.
