# Panel Review — LLP 0016 Sub-RFCs (Pass 1, astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -s read-only -m gpt-6-astra -c model_reasoning_effort="max"`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel RFC review (`skills/panel/SKILL.md`, Pass 1, HEAD `162063e`)

---

**Needs major reshape — confidence 94/100.** All six RFCs have fundamental concerns below. I reviewed all seven documents; code references are to **HEAD `162063e`**, excluding worktree modifications.

1. **0016.000, 0016.002, 0016.003, 0016.005 — The shared async execution prerequisite is substantially incomplete.**

   The problem extends beyond rejecting two replay-event variants. HEAD’s clock callback does not record reads ([driver.rs:62](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/driver.rs:62)); async tool returns do not record settlements ([tools.rs:539](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/tools.rs:539)); and the timer driver selects `(due_ms, id)` itself ([driver.rs:304](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/driver.rs:304)). Moreover, native ABI delivery settles an inbox **batch**, whereas 0016.000 mandates draining microtasks after every settlement ([runtime.rs:1184](/Users/ccheever/projects/ibex3/crates/ibex-native-abi/src/runtime.rs:1184)). Settlement order alone therefore does not describe the actual execution schedule.

   This is fundamental because replay, simulation, and regression capture could exercise different async semantics while sharing an apparently authoritative witness.

   **Change:** Make 0016.000 first deliver a common recording/execution driver with stable invocation identities, explicit delivery batches and microtask-drain boundaries, and selectable ready events. Preserve the selected host’s timer-order contract. Gate the dependent async features on round trips through that driver.

2. **0016.000, 0016.003, 0016.005 — The shared witness is neither generally lossless nor self-contained.**

   `ReplayBundle` contains source and events, but no initial session state, exact bytecode/compiler configuration, or tool-policy manifest ([replay.rs:651](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/replay.rs:651)). Offline replay constructs fresh tools classified as `Read`, without their original taint policy ([sandbox.rs:1331](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/sandbox.rs:1331)). That cannot reproduce arbitrary stateful captures or support trustworthy authority comparisons.

   `ReplayValue` also rejects cycles, skips accessors, and converts unsupported object kinds into inspection strings ([replay.rs:216](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/replay.rs:216), [replay.rs:261](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/replay.rs:261)). Its Rust `String` representation cannot preserve the lone UTF-16 surrogates proposed by 0016.005. Separately, pseudonymization cannot preserve arbitrary branches against literals, signatures, or substrings; legacy captures already contain altered payloads ([tools.rs:506](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/tools.rs:506)).

   **Change:** Define a versioned scenario artifact containing bytecode identity, entry/input, reproducible setup, host initialization, and tool metadata. Specify a supported value domain and reject unsupported values explicitly. Treat pseudonymized captures as transformed tests requiring baseline validation, and absent fidelity as unknown. Drop the v1 compatibility requirement; [RULES.md:57](/Users/ccheever/projects/ibex3/rules/RULES.md:57) explicitly permits that simplification.

3. **0016.000, 0016.003 — `HostModelFallback` mixes incompatible state histories.**

   The proposed responder returns recorded results for matching calls and executes only unseen calls against the model. A recorded `put("x", 1)` therefore need not mutate the model; a subsequent new `get("x")` sees its initial state. Likewise, matching reads solely by arguments can replay a pre-write response after a write. HEAD’s `Read` classification means external reads, not referential transparency ([tools.rs:21](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/tools.rs:21)).

   These are impossible hybrid histories, capable of both manufacturing regressions and hiding real ones. Comparing the resulting host snapshots does not repair them.

   **Change:** Ship two distinct execution modes: strict recorded-trace reproduction, and complete execution against independently cloned host models. Permit response reuse only for explicitly pure operations. Remove generic recorded-response/model fallback; state-dependent reordering requires an actual model or an explicitly declared independence contract.

4. **0016.002, 0016.005 — The fault oracles invent application transaction semantics.**

   “Neither initial nor successful state” does not imply torn state. Valid failures can retain audit records, progress, compensation receipts, or completed independent work. `EffectClass` describes individual tools; it does not declare whole-turn atomicity, operation identity, or exactly-once business requirements.

   The proposed `plan()` parity check is especially misleading: HEAD substitutes `{staged, tool, args}` for write results ([tools.rs:395](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/tools.rs:395)). A valid workflow that uses a newly created record’s ID will naturally follow a different path during planning.

   This makes ordinary application behavior produce authoritative-looking errors and pushes developers toward satisfying the harness instead of their domain.

   **Change:** Require explicit permitted-state invariants, operation/idempotency identities, and durable commit semantics for transactional findings. Make unclassified state differences observations. Simulate writes against a disposable host-model clone when comparing execution plans. Implement one crash/restart runner in 0016.002 and make 0016.005 upgrades scenarios for that runner, rather than a second engine.

5. **0016.001, with downstream effects on 0016.002–0016.005 — The “GC-exact” oracles assume semantic information HEAD does not retain.**

   Async suspension is lowered into ordinary closures, captured state numbers, and returns ([resumable.rs:695](/Users/ccheever/projects/ibex3/crates/ibex-compile/src/resumable.rs:695)); `PromiseCell` has no suspended-frame/source-location field ([cell.rs:319](/Users/ccheever/projects/ibex3/crates/ibex-heap/src/cell.rs:319)). A heap scan cannot simply recover exact suspended frames or distinguish every intentionally pending promise from unfinished turn work.

   Retention’s cross-collection node-set comparison is also invalid: graph identities are `HeapPtr32` addresses ([inspect_hooks.rs:95](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/inspect_hooks.rs:95)), while major GC flips semispaces and moves survivors ([gc.rs:868](/Users/ccheever/projects/ibex3/crates/ibex-heap/src/gc.rs:868)). Four warmups followed by 16/32 turns also cannot distinguish an unbounded leak from a larger bounded cache.

   **Change:** Audit explicitly tracked completion obligations and resources. Make retention a configured growth-budget diagnostic over repeated turns in one realm, using paths from the final snapshot without cross-GC address identity. Exact await attribution should be a separately scoped compiler/debug-metadata feature, not two “tiny” read-only helpers.

6. **0016.004, 0016.005, and shape findings in 0016.001 — “Boundary truth” conflates type validity with stronger behavioral policies.**

   `readonly` does not establish runtime ownership: freezing a shared argument changes behavior through other aliases and freezes more than a particular readonly view promises. TypeScript `number` includes `NaN`; rejecting it introduces a separate numeric policy. Meanwhile, seam shape identity is an optimization, not a validity requirement: `RecordView` explicitly supports objects whose shapes have changed ([views.rs:272](/Users/ccheever/projects/ibex3/crates/ibex-seam/src/views.rs:272)).

   The numeric domains already differ: `ContractShape::Number` accepts an `f64` ([lib.rs:1020](/Users/ccheever/projects/ibex3/crates/ibex-seam/src/lib.rs:1020)), while JSON Schema numbers must be finite ([json.rs:634](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/json.rs:634)). 0016.005’s unified generator feeds these distinctions directly into 0016.004’s stricter checks.

   This creates failures caused by instrumentation or mismatched schema domains rather than incorrect guest code.

   **Change:** Narrow the first release to explicit plain-data boundary schemas and non-null assertions. Remove automatic freezing. Make finite-number, safe-integer, immutability, and shape-performance requirements separately declared policies. Preserve each source schema’s value domain through generation, validation, and shrinking.

7. **0016.001 — The proposed work meter misses its flagship workload under the stated constraints.**

   Dense-array `includes`/`indexOf` scans execute directly in C for lengths up to 4,096 ([dispatch_native.c:512](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch_native.c:512)), bypassing Rust builtins ([dispatch.c:691](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch.c:691)). That includes the entire proposed 16–256 scaling grid. Adding Rust `charge_builtin_work(n)` while prohibiting `dispatch*.c` changes leaves those scans invisible. Existing folded profiles also consume fuel, not the proposed independent work counter ([profiler.rs:580](/Users/ccheever/projects/ibex3/crates/ibex-inspect/src/profiler.rs:580)).

   This invalidates the advertised detection and attribution of nested `includes` complexity.

   **Change:** Initially ship versioned fuel and capability-call ceilings. Defer element-work complexity claims until a separately built instrumentation mode covers both C and Rust execution paths and carries that metric through profiling. Keep its features isolated from production workspace builds.

8. **0016.000, 0016.003, and suite budgeting — Fuel bisection is not an exact cross-version divergence coordinate.**

   Different bytecode versions reach corresponding operations at different fuel offsets; intermediate inequality need not be monotone. Pausing also has real granularity limits: nested callbacks and non-pausable calls defer pauses ([interrupt.rs:161](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/interrupt.rs:161)), and nested execution can overdraw fuel ([fuel.rs:221](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/fuel.rs:221)).

   Consequently, “exact first divergence” does not follow from binary-searching fuel. Nor do 33-µs resets establish 2–10-ms replay/minimization costs: those estimates omit executing the workload, cloning host state, collection, and oracle evaluation.

   **Change:** Find the first differing observable event by comparing transcripts, recording its stack and fuel at the boundary. Use existing thrown reports for exceptions; retain fuel localization only as approximate same-binary diagnostics. Budget complete trials with measurements, and keep substantial searches asynchronous under [RULES.md:30](/Users/ccheever/projects/ibex3/rules/RULES.md:30).
