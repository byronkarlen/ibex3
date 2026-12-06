# Panel Review — LLP 0014 (fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model fable --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind panel review (`skills/panel/SKILL.md`, Pass 1; Seats 1–4 sat: Neon, Fable, Astra, Opus; Seat 5 Grok unavailable — `grok` CLI not signed in)

---

I read all five documents and both rules files and checked the load-bearing claims against `crates/` (read-only; nothing built or run, so no timings or sizes are mine). F1–F8, F10 and the stale README all check out against source; F9's `!Send` and `RealmTemplate: Send + Sync` claims fit the types I read but are not asserted in code. The problems are concentrated in 0014.003 and in scope.

## Part A — What's missing

1. **Pause and inspect, not only kill.** Fuel exhaustion at top level already leaves frames alive (`run_module_stepped` returns `RunOutcome::OutOfFuel`, `fuel.rs:344-414`). Make interrupt and deadline pause reasons too, and expose a read-only view of paused frames. An agent then sees where it is stuck and can resume or abandon. Showing locals by name needs a cold register-to-name map, which `ibex-compile/src/debug_info.rs` does not appear to emit today.

2. **Two-tier budgets.** Add a soft limit that throws one catchable error at, say, 80% of fuel or heap, with the hard limit staying uncatchable. Today a turn that overruns loses all its work; a soft limit lets generated code return partial results.

3. **One deterministic turn driver with virtual time.** The REPL owns its own timer loop (`ibex-repl/src/runtime.rs:585-660`) and the CLI has none. `ibex-agent` would be a third copy. A shared driver (microtasks, timers, host promises) with a clock derived from fuel plus host-declared waits makes runs reproducible by default and removes the guest's timing channel.

4. **Turn-level flow labels on capabilities.** Capability security stops escape, not misuse of granted tools: injected code reads a secret with one tool and sends it with another. Let tools declare `source: sensitive` or `sink: external`, and deny or escalate a sink call after a sensitive source in the same turn. It lives in the cap-callback wrapper and extends LLP 0013 grants.

5. **A self-describing realm.** Derive the prompt `.d.ts` and an `ibex3 --describe --json` manifest (features, globals, limits, known Test262 failures) by walking the live realm, not by hand. The shape table can also give a cheap type sketch of large results (`Array<{id:number,name:string}>(10432)`). This removes the README-staleness class for coding agents.

## Part B — Fundamental issues

**1. Checkpoint, rollback and fork are not `RealmTemplate` with a nicer name (0014.003 §3.1).**
- **Capture refuses real sessions.** It rejects pending microtasks, live `HostRoot`s, abort hooks and any non-prelude cap (`realm_template.rs:363-382`, `:207`). REPL timers hold `HostRoot`s, so a session with a pending timer or in-flight tool call cannot checkpoint.
- **It is O(live heap), not 33 µs.** Capture runs one or two major GCs, copies template and old space, and deep-clones shapes, atoms, symbols and regexps (`:385-407`, `:499-518`). Reset re-copies all of it and clones every external. If any external exists (any string over 16 KiB or `ArrayBuffer`), it also walks the whole heap (`gc.rs:1341-1378`). The first rollback to a given checkpoint always takes the slow path, with full clones and cold inline caches (`:616-817`).
- **Rollback covers only the JS heap.** Host timers, pending promises and tool side effects are not rolled back, so `eval_transactional` can leave JS state that disagrees with the world.
- **Instead:** measure at 1, 8 and 32 MiB live before naming a number; return a typed `NotQuiescent`; restrict auto-rollback to turns with no effectful cap calls. True microsecond fork is a heap feature (copy-on-write cages) and needs its own measured RFC.

**2. Replay recorded at the tool layer cannot be bit-identical (0014.003 §3.4).**
- **Clock reads between tool calls are not logged.** `performance.now()` reads `Instant` under the system clock (`host.rs:593-602`).
- **Async ordering is not captured.** `RecordedCapCall` merges call and outcome, but the nondeterministic input is when the host settles each `HostPromise` relative to microtask drains.
- **Stops are wall-clock.** Deadlines use `Instant::now()` (`fuel.rs:105-115`) and interrupts are asynchronous; neither is recorded as "stopped at fuel N".
- **State leaks across runs.** `external_gc_bytes` survives template reset (`gc.rs:1311-1326`), so GC timing depends on the previous tenant. Web-core compression uses a process-global handle counter (`compression.rs:34`).
- **`args_json` is lossy.** It cannot represent `undefined`, `NaN`, `-0`, `BigInt` or bytes.
- **Instead:** log nondeterministic inputs at the `ibex-vm` boundary (cap returns, promise settles, clock and RNG reads, stop-at-fuel), forbid the system clock in record mode, and gate the claim on a record-then-replay differential test. Fork 6 depends on this.

**3. The sandbox claim rests on in-process isolation only.** The program targets prompt-injected code, yet F11's fuzzing gap appears in no sub-RFC. The proposed worker pools many sessions in one process. Template reset leaves the previous tenant's bytes in the nursery, the second old space and the register stack; 0014.001's statement that restore "clears `old_b`" is wrong. Reset also restores `rng_state` from the template (`realm_template.rs:883`), so without a host RNG every pooled turn draws the same `Math.random()` stream.
- **Instead:** make tool RPC mandatory in the worker so the process needs only stdin and stdout, run it under an OS jail (seccomp or equivalent), make fuzzing a deliverable, and scrub memory on tenant switch.

**4. This is a second product that has not been traded, and 0014.002 is over-scoped.** `NOT-DOING.md` says everything not required by the Exact3-versus-Hermes bar does not exist, and that ibex3 is not a general-purpose runtime. LLP 0014 treats the fence as a binary-size rule and names nothing coming off the doing-list. The "Date" on all four RFCs is the authoring date. The work also lands in files near the 1,500-line cap: `promise.rs` 1,462, `gc.rs` 1,462, `slow.rs` 1,459, `snapshot.rs` 1,419.
- **Instead:** ship 0014.000, the interrupt, and CLI fail-closed parsing as ordinary Exact3 dev-loop work. For the rest, write the trade line or build `ibex-agent` out of tree and let it show which VM hooks are missing.
- **Cut from v1:** the private `ParamType` language (accept a JSON Schema subset), the Oxc tool lint, and the `serde` bridge (`DynamicValue` already exists at `ibex-seam/src/direct.rs:317-390`, and the wire format is JSON anyway).

**5. Interrupts and `StopContext` ignore the existing pause machinery, and the latency claim is false for natives.** Top-level fuel stops already preserve the stack, so eager capture is only needed where a stop unwinds: deadline and nested Rust-to-JS re-entry. "Microseconds" holds only for bytecode loops. I found no fuel or deadline polling in the JSON, string, typed-array-method or BigInt code, and regexp is bounded only by 4M backtrack steps per exec.
- **Instead:** model interrupt as a pause reason, capture eagerly only on unwinding paths, and either charge fuel in long natives or state the real bound.

## Part C — Forks

| # | Choice | Rationale | Confidence |
|---|---|---|---:|
| 1 | Keep `print()` `ToString`-like; pretty-print `console.*`, behind a Cargo feature that CLI, REPL and agent enable | `tests/conformance.mjs` compares exact stdout with Node for `console.log`, so console should move toward Node. `print` is the harness primitive; both share `BuiltinId::Print`, so `print` needs its own tag. The RFC's own zero-bytes rule forces the gate. | 75 |
| 2 | Keep `Thrown(String)` concise; add a structured `ThrownReport` | `pending_exception` survives the throw (`string_ops.rs:122-128`), so a report needs no type change. `format_thrown` also feeds rejection messages (`promise.rs:515`), and `.stack` is guest-writable. | 85 |
| 3 | Allow unpoisoning on a fully successful reset | Reset never reads the old heap and rebuilds every root. Keeping it terminal gives hostile code a cheap way to force `mmap` churn. Clear the flag last: today a failure after the `memcpy` (`rebind_external_ptrs()?`) leaves a half-reset heap. Also reset `external_gc_bytes` and assert `callback_gc.active == false`, `nested_rust_depth == 0`, `pause_pending == false`; `intl_state` and `regexp_scratch` need the same audit, which I did not do. | 65 |
| 4 | Dedicated `ibex-agent` crate plus a thin NDJSON worker with tool RPC | Library first, worker as a small binary over it. The RPC is what lets the worker hold zero authority (B3). Reuse the REPL's transform and timer code; do not extend the REPL binary. This assumes the scope trade in B4 is made. | 65 |
| 5 | Option A, `VmPool` on pinned threads | `CapCallback`, `PrintSinkFn`, `EvalCompilerFn` and `HostCapFn` are all non-`Send` boxed closures. Option B would push `Send` bounds through the whole embedding API to save a 33 µs reset. Add the static `Send + Sync` assert on `RealmTemplate`; none exists today. | 90 |
| 6 | Defer mid-frame `IBS0` suspension | Snapshots reject paused stacks today (`snapshot.rs:319-324`), and frames hold raw pointers. Replay-to-continuation gives the same feature, but only after B2 is fixed. | 85 |
| 7 | Always-on semantic exit codes | Pre-1.0 has no compatibility duty, and every failure exits `1` today. A shell-driving agent gets the failure class without parsing; `--json` carries detail. Update scripts to test `!== 0`. | 80 |
