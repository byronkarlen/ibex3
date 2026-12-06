# Panel Review — LLP 0014 (astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -s read-only -m gpt-6.2-astra -c model_reasoning_effort=max`, with RULES/NOT-DOING/LLP 0014* inlined over stdin because local bwrap blocked shell reads)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind panel review (`skills/panel/SKILL.md`, Pass 1; Seats 1–4 sat: Neon, Fable, Astra, Opus; Seat 5 Grok unavailable — `grok` CLI not signed in)

---

I reviewed the five LLPs and both rules files. The local sandbox failed before opening `crates/`, and the approval service returned `approval request failed` for both a local file listing and a targeted read of `realm_template.rs`. The code references below are the drafts’ source pointers. Their descriptions and the benchmark figures remain independently unverified against this checkout.

## Part A — Missing primitives

1. **Resource-scoped tool grants.** Let a host grant “read these rows from this dataset” or “write this one artifact.” A typed `query` or `writeFile` signature says little about which resources the caller may touch. Derive narrower grants for child tasks and reauthorize them on fork or restore. Since the documented setup starts with `lockdown: false`, make sealing the core and any installed web intrinsics an explicit prerequisite for issuing a runnable agent template.

2. **A host API that distinguishes waiting from completion.** Driving a turn should yield one of `Completed`, `YieldedForFuel`, `WaitingForHost(ids)`, or `Stopped(reason)`. An empty microtask queue can coexist with a pending top-level promise. Scope completion IDs to a VM incarnation so a late tool reply cannot settle a promise in a recycled worker. This gives Rust embedders and the stdio worker one execution model.

3. **A data path for results larger than the model’s context.** Give a turn access to a host-owned Contract batch or buffer through bounded cursor reads. Preserve eager small rows and zero-copy strings and buffers in-process. Across stdio, return an opaque result handle, a preview, and a way to request selected rows or byte ranges. An agent inspecting three rows of a 5 MiB result should pay for those three rows.

4. **Closed, in-memory module graphs for agent programs.** Let the host supply an import-specifier map backed by source or verified bytecode. Include resolved dependency digests, compiler identity, and admission settings in the compilation cache key. Agents could reuse tested TypeScript helpers across turns while resolution stays inside the host-supplied graph.

5. **A reducer for coding agents investigating engine failures.** Give the developer tooling a failing snippet and a predicate such as “interpreter and AOT disagree on this return value.” Reuse the compiler and verifier to shrink it, then report the first differing return, throw, or host call with its available source and bytecode location. That turns a replay into a small regression case for the existing test lane.

## Part B — Fundamental issues, most serious first

1. **The worker gives stdout authority to request host actions.** The protocol puts `tool_call` on stdout. F4 describes a stdout fallback for guest `print()`, while the JSON design specifically mentions capturing `console.*`. Wherever raw guest output can reach that stream, the parent loses the ability to identify who requested a tool action. Give the protocol encoder exclusive ownership of its channel, route every guest output path through bounded log records, and have the parent authorize each call against the live turn grant. [Print dispatch cited by F4](/home/ccheever/projects/ibex3/crates/ibex-vm/src/host.rs:1049)

2. **The proposed limits cover less work than the worker accepts.** A 16,384-fuel slice bounds metered work between polls. It gives no wall-clock bound while Oxc parses a request or a synchronous native callback holds the VM thread. Likewise, `max_heap_bytes` cannot bound the worker’s source input, compilation cache, or queued RPC payloads. Bound requests before parsing, cap aggregate host-side storage and outstanding calls, and use a replaceable worker process where a hard time or memory limit is promised. Measure uncached compile → tool call → report separately from warm reset. [Budget slow path cited by F6](/home/ccheever/projects/ibex3/crates/ibex-vm/src/slow.rs:55)

3. **The checkpoint promise exceeds the stated capture contract.** Section 3.2 of 0014.003 requires `!prelude_cap_invoked` and excludes live host roots and queued work. A session that just used a registered tool can therefore reach a turn boundary and still be ineligible for the checkpoint promised in §3.1. The cited 33 µs also measures a warm reset, whereas capturing and restoring a growing session requires copying live bytes. Expose a fallible checkpoint for explicitly eligible states. Keep effect receipts and quotas outside rollback, and stage writes until commit when offering transactional execution. [Template capture cited by 0014.003](/home/ccheever/projects/ibex3/crates/ibex-vm/src/realm_template.rs:170)

4. **The replay log cannot determine the execution it promises to reproduce.** Two host promises can have identical call order, arguments, and individual results, yet produce different `Promise.race` winners because their settlements reach JS in a different order. JSON also loses distinctions such as `-0` versus `0`. Start with a defined replayable subset. Identify the initial checkpoint, input, and engine build; record settlement delivery order and externally triggered stops; use lossless boundary values or restrict accepted types. An incomplete recording should report that replay is unavailable. [Replay event schema in §3.4](/home/ccheever/projects/ibex3/llp/0014.003-checkpoints-rollback-and-deterministic-replay.rfc.md)

5. **Diagnostics can change the failure they are meant to explain.** The proposed traced `Vec<HeapPtr32>` retains every candidate unhandled rejection until drain. One retained promise can keep a large object graph alive and push a turn into OOM. A poisoned heap also makes ordinary value inspection a poor foundation for reporting that OOM. Bound retained diagnostic state as well as output bytes, report tracking overflow explicitly, and capture only known-safe host-side counters and raw frame IDs on a poisoned stop. Symbolication can happen afterward. [Rejection tracking and stop context in 0014.000](/home/ccheever/projects/ibex3/llp/0014.000-agent-diagnostics-console-and-error-reporting.rfc.md)

## Part C — Directional forks

| Fork | Choice and rationale | Confidence |
|---|---|---:|
| 1. `print()` / `console.*` | **Gate rich formatting off in default `ibex-vm`.** Preserve `print()`’s coercion-like output. Enable bounded, getter-free `console.*` inspection in the agent and REPL builds, where someone consumes it. | 97 |
| 2. Thrown stacks | **Keep `Thrown` concise and expose a structured `ThrownReport`.** Capture VM frame identities while the thrown value and frames are available. Keep guest-writable `.stack` text distinguishable from VM-derived locations. | 98 |
| 3. Poisoned heaps | **Keep poison terminal and recreate the `Vm` from a clean template.** Incoming image lengths establish nothing about outgoing forwarded roots, external resources, or stale host work. Use the existing reset path for an unpoisoned VM that meets its preconditions. | 96 |
| 4. Agent worker | **Dedicated opt-in `ibex-agent` library and `ibex3-agent` worker with bidirectional tool RPC.** This gives Python and TypeScript hosts actual tool access and a process they can terminate. I would cut the parallel `ibex3 --call --args-json` surface from the first delivery. | 87 |
| 5. Rust concurrency | **Option A, thread-owned VMs with bounded job queues.** Move owned requests and reports across threads. Require a compiler-checked `RealmTemplate: Send + Sync` before sharing one, with worker-local templates as the fallback. | 99 |
| 6. Durable suspension | **Defer mid-frame `IBS0`.** Ship eligible turn-boundary checkpoints, prelude-cap images rebound under current host policy, and restricted replay. A durable host wait also needs a persisted operation ID so recovery can reconnect to the original effect. | 98 |
| 7. CLI exit codes | **Use `0/1/2` by default and fine-grained status in `--json`.** Shell callers get success, workload failure, and bad invocation. A structured report can carry a primary stop reason and accompanying failures without forcing them into one integer. | 88 |