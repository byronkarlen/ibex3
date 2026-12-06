# Panel Review — LLP 0014 (opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind panel review (`skills/panel/SKILL.md`, Pass 1; Seats 1–4 sat: Neon, Fable, Astra, Opus; Seat 5 Grok unavailable — `grok` CLI not signed in)

---

# Panel review: LLP 0014 and sub-RFCs 0014.000–0014.003

I checked the documents' claims against `crates/` without editing anything. Most findings hold: F1, F3, F4, F6, F8 and F10 are accurate. Three claims are only partly true:
- **F2:** `timed_out()`, `budget_exhausted()` and `memory_exhausted()` already exist (`fuel.rs:58-78`).
- **F7:** it is narrower than stated (see B5).
- **"~33 µs reset":** that figure is for the clean starting realm with nothing allocated by user code yet, not for a session that has accumulated data (see B4).

## Part A — Ideas LLP 0014 is missing

**A1. Pause running code instead of killing it, and let the host inspect it.**
- The VM already supports resumable execution: `run_module_stepped`, `call_value_stepped` and `resume_with_fuel` (`fuel.rs:347-600`) keep the call stack alive when they return `OutOfFuel`. But 0014.001 sends interrupts down the path that ends the turn for good.
- Add `InterruptHandle::request(Pause | Abort)`. On `Pause`, `ibex_slow_budget` returns 0 as if fuel ran out, without setting `timed_out`, and the caller gets `RunOutcome::Paused{reason}`.
- While paused, the host reads the frames using the existing `capture_raw_stack`/`resolve_frame`. Showing local variable names needs an opt-in debug section in `.ibc`; `ibex-bc` has no local-name tables today, and production bytecode would stay unchanged.
- The agent harness can then say: "3 s in, line 14, `i = 9.2e6` — continue, abort or patch?" The same side-effect-free inspector can attach handles to truncated output (`… 9,950 more [r1]`), so the next turn can expand it without recomputing.
- None of this adds instructions to `dispatch.c`.

**A2. One deterministic event loop that also records every input.**
- Neither `ibex-vm` nor `ibex-web-core` has timers. `ibex-repl` has its own timer loop (`runtime.rs:585-716`), the CLI has none, and 0014.002 only says "drains microtasks". Yet agent code relies on `setTimeout`, `AbortSignal.timeout`, `Promise.race` timeouts and concurrent tool promises.
- Build one shared loop (the REPL moves onto it) handling timers, the host-promise inbox, stream and WebSocket deliveries, and microtask draining.
- Under `HostClock::Callback` it runs in virtual time and skips ahead when idle, so `await sleep(5000)` is instant in tests and replay.
- Because every host-to-VM input passes through it, it is the natural place to record the replay journal (B3). It can stamp every log line, tool call, settlement and error with `fuel_spent`, a logical clock that is identical across CPUs.
- Time travel then follows: a ring of checkpoints plus the journal gives `seek(fuel)`.

**A3. Make a separate OS process the security boundary for untrusted agent code.**
- Why the VM alone isn't enough:
  - `ibex-vm` and `ibex-heap` contain about 1,465 `unsafe` occurrences, plus the C dispatch kernel.
  - There are no fuzz targets in the repo.
  - I found no limit on AST nesting depth in `ibex-compile`'s lowering, so hostile source could overflow the Rust stack, which aborts the whole process.
- Capability security protects authority inside the VM. It does not protect the host's address space, which holds API keys and other tenants' data.
- Proposed tiers:
  - An in-process pool of VMs for trusted code.
  - For prompt-injected code, one tenant per worker process with no ambient system calls (seccomp-bpf + landlock on Linux, `sandbox_init` on macOS). All authority arrives as `tool_call` messages over the pipe.
- Add continuous coverage-guided fuzzing of source → compile → verify → run, using the existing `node_oracle.js` as a differential check, and of the `.ibc`/`IBS0` loaders.
- Add hostile-input limits to `CompileOptions`: source size, nesting depth, function count.
- This answers 0014 §5's question about security beyond LLP 0013.

**A4. Tag each capability with its effect class, so speculative branches can stage side effects.**
- Each tool declares `pure | read | idempotent | effect`.
- In a `fork()`ed or transactional session, `effect` tools are bound to a stager callback that records the intent and returns an acknowledgement without touching the outside world. The host then commits the intents from the branch it chooses.
- This uses only the existing per-reset rebinding in `reset_from_template_with_caps`.
- Tree-of-thought over code becomes side-effect free, and `eval_transactional` becomes honest.

**A5. For coding agents extending ibex3: make compiler and AOT problems bisectable.**
- The only debug knobs today are `IBEX_GC_STRESS` and `IBEX_AOT_MAX_DEPTH`.
- Add `IBEX_OPT_BISECT=N`, which limits how many `ibex-compile` passes and AOT-selected functions apply (like LLVM's opt-bisect-limit).
- Add a three-way differential runner (interpreter vs AOT vs Node oracle) that reports the first fuel count or output line where they disagree.
- Add an Oxc-AST delta minimizer that emits a ready-to-commit regression test.
- Together these turn "miscompile somewhere" into a binary search that fits RULES' three-round fix limit. They would run asynchronously, so no new blocking check.

## Part B — Fundamental issues, most serious first

**B1. The program widens ibex3's charter without the trade NOT-DOING requires.**
- What the rules say:
  - `RULES.md:3` and `NOT-DOING.md:7-9`: anything not required by the Exact3 bar does not exist.
  - `NOT-DOING.md:19-20` rules out a general-purpose runtime.
  - `NOT-DOING.md:51-52`: moving something onto the doing-list means naming what it unblocks and taking something off.
- 0014 §3 reads NOT-DOING as binary-size discipline ("0 bytes when omitted"). But the real cost of 0014.002/003 is a new crate, a new binary, a wire protocol, a serde surface, a thread pool and a replay format, all maintained indefinitely.
- No LLP other than 0014 mentions Code Mode, and no Exact3 consumer is named.
- RULES:69-72 also requires explicit human approval for apparatus added by an agent, and the Implementer field is "Antigravity".
- **What I'd do:** ship 0014.000 and 0014.001 now; they fall under LLP 0000 goal #2 ("bounded failure, fuel/interruption, reproducible replay"). For 0014.002/003, either write the one-line NOT-DOING amendment naming the consumer and remove something, or hold them back as an example embedding.

**B2. 0014.002 builds a second capability system next to the existing one.**
- ibex3 already has a full path for host capabilities:
  - `exact:*` virtual imports are lowered to `HostCapResolve` (`cap_manifest.rs:1-5`, `builtin_ids.rs:321`).
  - `.ibc` carries a `CapManifest`, checked against `PackagePolicy`.
  - `CapabilityResolver` (`modules_rt.rs:73`) checks requests fail-closed at load time, before any bytecode runs.
  - Per-package lexical `inject_globals` binds globals without touching `globalThis`.
  - LLP 0013 adds three-gate admission and carrier budget accounts.
- §3.2 adds a separate frozen `tools` global with its own argument validation, its own quotas, its own Oxc lint and its own trace. That is two authority paths to audit and two quota systems.
- **What I'd do:** make tools a virtual capability module (`import { search } from "ibex:tools"`), or keep `tools.x()` syntax as a lexical `inject_globals` binding through the same manifest and resolver path. Unknown names then fail before execution for free, and the `.d.ts` becomes `declare module`.
- Take tool definitions as JSON Schema (MCP's `inputSchema`) rather than a new `ParamType` enum. Every agent framework already describes its tools that way.

**B3. Replay records at the wrong boundary, so it is not bit-identical for async tools.**
- §3.4 wraps the tool callbacks. But async tools settle later through `resolve_host_promise`/`reject_host_promise` (`host.rs:757,782`).
- Nothing records the order of those settlements or where they land relative to microtask draining; `fuel_at_call` doesn't pin it. So `Promise.all`/`race` over concurrent tool calls, the dominant Code Mode pattern, will diverge on replay.
- Stream and WebSocket deliveries and timers never pass through a tool callback at all.
- A reset VM from the pool also isn't observationally identical to a fresh one:
  - `external_gc_bytes` is recomputed after each major GC (`gc.rs:969`) and never reset in `restore_regions_inner` (`gc.rs:1289-1345`).
  - As a result, GC timing depends on earlier turns on the same VM, and that is visible to code through `WeakRef` and `FinalizationRegistry`.
- **What I'd do:**
  - Record every host-to-VM input at the embedding API, stamped with `fuel_spent`: run/call/resume arguments, promise settlements with their drain index, stream and WebSocket deliveries, timer fires, clock reads, and random-number draws.
  - On replay, inject each input at the same point. Tool-call arguments become divergence checks.
  - Add a differential test comparing a fresh VM against a dirty pooled one (outputs, fuel, GC counts), and reset all GC scheduling state on restore.

**B4. Checkpoints are neither microsecond-scale nor transactional as specified.**
- **Cost** grows with the live heap:
  - Capture runs one or two compacting major GCs (`realm_template.rs:388-397`).
  - It hashes the template, old space and module bytes one byte at a time (lines 28-58).
  - It copies every live external buffer (lines 409-421).
  - Each reset copies those buffers again (lines 589-604) and walks every heap cell to re-point them (`gc.rs:1341`).
  - A session holding a 5 MB payload therefore pays milliseconds per rollback and 5 MB per checkpoint.
- **Preconditions:** capture refuses while microtasks, live host roots (which include pending host promises, `host.rs:680`) or AbortSignal hooks exist (`realm_template.rs:368-382`). A session with a fetch in flight cannot checkpoint.
- **Semantics:**
  - Rollback restores the heap, not the outside world. `eval_transactional` "keeping session state clean" after a tool has sent an email invites a duplicate send on retry.
  - The forced major GC at capture is itself observable (it clears `WeakRef`s), so replay has to reproduce each checkpoint as an event.
- **What I'd do:**
  - State the cost honestly as memcpy-bound and measure it per MiB.
  - Define "quiescent" precisely.
  - Have rollback return the list of effects from the discarded span.
  - Refuse or stage (A4) `fork`/transactional mode when non-idempotent effects have fired.

**B5. 0014.001's premise about heap poisoning is mostly wrong, and the correct model is simpler.**
- §2.2 says poisoning exists because of half-moved cells after a failed GC. Only `gc.rs:946` is that case.
- `typed_array.rs:71/84/115` and `gc.rs:404` poison a perfectly consistent heap after an over-cap ArrayBuffer or external-buffer request. Guest code calling `new ArrayBuffer(2**31)` is enough. Here poisoning is just serving as the sticky "uncatchable OOM" flag.
- Ordinary over-cap allocation (`alloc_gc`, `gc.rs:501-530`) reports OOM without poisoning, and template reset already works after it.
- **What I'd do:**
  - Split two states:
    - `oom_latched`: the heap is consistent and the turn is over. `memory_exhausted()` reads it and reset clears it.
    - `corrupt`: only the mid-GC case. It forbids heap inspection and snapshots.
  - Most "unpoison" cases then simply disappear.
  - 0014.000's OOM report can include a real heap summary and top retainers from `ibex-inspect`, which is impossible on a truly corrupt heap.

## Part C — Directional forks

1. **`print()` vs `console.*`: keep `print()` ECMA ToString-like and pretty-print `console.*`, inside default `ibex-vm`, with a measured size budget.** `print` is the Test262 harness channel (`test262.mjs` matches stdout strings). `console` is what people and agents read, and agent-authored Exact3 apps need readable logs in production too. Today both use `BuiltinId::Print` with level tag 0 (`host.rs:72-79,1085`), so print needs its own tag. Gate the formatter behind a feature only if it measures over ~16 KiB. **Confidence: 75**

2. **`VmError::Thrown` stack traces: keep `Thrown(String)` concise and add a structured `ThrownReport` built from `roots.pending_exception`, which is already kept.** Tooling reads the first line of the error (`test262.mjs` uses the first stderr line). `.stack` is a string guest code can overwrite, so the report should separate fields the VM produced (such as the throw-site frame) from fields the guest supplied (`message`, `stack`). The CLI should print the stack by default. **Confidence: 85**

3. **OOM-recoverable reset: allow it, after the split in B5.**
   - For the consistent-heap case, plain reset is already safe.
   - For true mid-GC corruption, allow only a forced slow reset. Set `last_template_id = 0` when poisoning, so the fast paths for a repeated template (`realm_template.rs:616-717`) can't reuse shapes, atoms, symbols, regexps, modules or inline caches.
   - Then reset:
     - Heap layout: `old_in_b`, the nursery and old-space pointers, the remembered set and the external tables (most of this is already done).
     - GC scheduling: `external_gc_bytes` and `external_gc_threshold`.
     - VM caches: callback-GC state, `construct_targets`, `join` and `by_val_*`.
     - Execution flags: overdraw/pause flags and profiler slice state.
   - Test it under `IBEX_GC_STRESS` with a real mid-GC abort, plus a fresh-vs-recovered differential run.

   **Confidence: 75**

4. **Agent worker & crate structure: a dedicated `ibex-agent` library plus a thin `ibex3-agent` worker binary, with two-way `tool_call` in v1 — conditional on resolving B1.** The worker process is the security boundary (A3), and Code Mode without tool calls is just a calculator. Don't extend `ibex3-repl`: it carries a filesystem module loader and its own timers, which are ambient authority. Do move the REPL's completion-value and top-level-await wrapping (`transform.rs`) into a shared crate so both use one wrapper. **Confidence: 70**

5. **Multi-threaded concurrency: Option A (a VM pool on pinned threads).** JS turns are CPU-bound and shouldn't run on Tokio executor threads anyway, so `Send` only buys a migration nobody needs. `ibex-vm` has no thread-locals (I checked), so Option B is technically feasible, but it would force `Send` onto `CapCallback` (`cap_table.rs:25`) for no gain. Sessions get thread affinity, and untrusted tenants go to a process pool. **Confidence: 85**

6. **Mid-turn `IBS0` suspension vs replay: defer mid-frame suspension; ship turn-boundary checkpoints, prelude-cap `IBS0` and journal replay, with B3's fix.** Pausing mid-turn in memory already exists through stepped execution. "Wait for a human for days" can be done by replaying a fuel-stamped journal up to the pending call, pinned to the `.ibc` hash and VM build ID. Serializing frames would add a verifier surface over AOT frames and paused registers/inline caches. **Confidence: 85**

7. **Semantic exit codes: always on.** Nothing in the repo depends on exit code 1: `bench/*.mjs` checks `!== 0`, `test262.mjs` checks `!ok`, and pre-1.0 means no compatibility shims. Exit codes are the one signal every shell harness reads without parsing; `--json` carries the detail. **Confidence: 70**
