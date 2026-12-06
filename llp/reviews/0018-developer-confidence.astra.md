# Panel Brainstorm — LLP 0016 (astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -s read-only -m gpt-6-astra -c model_reasoning_effort="max"`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel brainstorm (`skills/panel/SKILL.md`, HEAD `162063e`)

---

HEAD is `162063e`. Its public offline replay path explicitly rejects `ClockRead` and `PromiseSettle`, despite the replay module’s completeness claim. That is a prerequisite to resolve for S1 and S6. The strongest additional ideas are independent protocol oracles, deterministic cost limits, and rehearsing app upgrades against durable data.

**My vote: prioritize explicit business-behavior oracles, controlled host simulation, and deterministic resource limits.** Cheap execution becomes valuable when failures identify a violated intention.

One prerequisite: at `162063e`, the public [offline replay implementation](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/sandbox.rs:1314) explicitly rejects `ClockRead` and `PromiseSettle`. That contradicts the supplied async-completeness premise. Resolve this before making S1/S6 depend on arbitrary async replay.

All proposals below belong in optional leaf tooling, host adapters, or test-only compiler output, adding zero bytes or branches to the default VM.

1. **N1 — Temporal protocol oracles: test whether a workflow obeys its business rules across calls and turns.**

   **Confidence gap:** TypeScript can validate a payment response’s shape while missing “charge only after authorization,” “cancellation prevents subsequent writes,” or “retry never charges twice.” Ordinary mock expectations often encode one successful sequence.

   **Mechanism:** Developers supply a small, independently authored state machine in ordinary TS or Rust. `ToolRegistry` wrappers feed capability invocations, settlements, and virtual-time advances into it. A resettable host model tracks durable effects. Check permitted transitions, bounded progress, conservation rules, and permitted write sets. Report the first violation with its source location and replay witness. This supplies an oracle for S1 rather than another schedule generator.

   **Biggest risk:** An agent can reproduce its implementation’s misunderstanding in the model. A smaller, independently reviewed model and explicit counterexamples matter more than automatic specification generation. Unbounded liveness remains outside the claim.

2. **N2 — Executable cost envelopes: make excessive work and retention reproducible failures.**

   **Confidence gap:** Correct outputs can hide quadratic processing, N+1 queries, or a cache that grows forever. Wall-clock assertions are noisy; types say nothing about these behaviors.

   **Mechanism:** Run declared workload families at increasing sizes using `RealmTemplate`; measure existing deterministic fuel, capability-call counts, and post-GC retention through `ibex-inspect`. Assert concrete envelopes: “one page requires at most two storage calls,” “processing these sizes stays below this fuel curve,” “retained heap plateaus after eviction.” Host adapters separately account for native buffers.

   **Biggest risk:** Fuel measures instrumented work, not latency or energy. Compiler changes alter fuel counts; heap snapshots omit some host costs. These are versioned regression bounds over tested inputs, not asymptotic proofs.

3. **N3 — Upgrade and restart rehearsals: exercise the transition from yesterday’s app data to tomorrow’s app.**

   **Confidence gap:** Fresh-install tests miss migrations, interrupted upgrades, and recovery from partially completed workflows. Comparing old and new outputs does not test the transition between versions.

   **Mechanism:** Execute the old `.ibc` against a stateful test storage capability to create realistic durable data. Start the new `.ibc` in its own fresh template, run the actual migration, and verify domain invariants through Contract schemas. Interrupt at declared storage commit boundaries and restart. Test deletion, defaults, record identity, and restart idempotence. VM heap snapshots are accelerators within a version; durable app data crosses versions.

   **Biggest risk:** Correctness depends on faithfully modeling the storage backend’s atomicity and durability. Keep this scoped to a real Exact3 app migration; otherwise it becomes a speculative database-testing product.

4. **N4 — Capability-model conformance: test whether the mocks deserve to be trusted.**

   **Confidence gap:** A perfectly deterministic test can confidently validate behavior against a fictional backend. Schema-valid responses say little about ordering, idempotency, partial failure, or commit-before-error behavior.

   **Mechanism:** Run a shared behavioral suite against both the deterministic capability model and the real Rust adapter backed by an isolated test store. `ToolMeta` schemas generate legal argument shapes; separately authored assertions specify semantics. Compare durable state, errors, return values, and effect receipts for the same command sequence. Start with storage and one consequential mutation capability.

   **Biggest risk:** Matching a test adapter still does not establish production-service fidelity. Some external behaviors cannot be reproduced locally. Explicitly enumerate unsupported semantics instead of labeling the model “complete.”

5. **N5 — Ownership and lifetime rehearsals: expose application assumptions that zero-copy types cannot express.**

   **Confidence gap:** A TS `Uint8Array` type does not communicate “detached after this scope,” and a record type does not explain revision identity or cache invalidation. Applications can retain the wrong thing while every access remains memory-safe.

   **Mechanism:** A test-only `ibex-seam` harness supplies declared owned, borrowed, and copy-on-write inputs. Exercise actual `DetachedBufferScope` expiry, `end_seam_turn`, row-revision changes, and capability revocation at legal boundaries. Run the application’s caching and asynchronous paths; check its declared retention and publication behavior. Use `ShapeTable` and heap inspection for diagnostics.

   **Biggest risk:** This can drift into retesting VM containment instead of application behavior. Only exercise legal host contracts, and require a concrete application expectation such as “this cached payload remains usable after the callback.”

6. **N6 — Decision witnesses: show which business conditions have never independently influenced a tested decision.**

   **Confidence gap:** Both outcomes of `member && approved` can be covered without ever testing whether membership independently gates approval. Coverage percentages conceal this.

   **Mechanism:** An optional Oxc lowering pass records predicate outcomes and source spans in test bytecode, preserving short-circuiting and single evaluation. Across cheaply reset executions, find witness pairs demonstrating each condition’s independent influence. Return concrete missing cases around designated business guards, with links to existing tests.

   **Biggest risk:** Infeasible condition combinations, side effects, and generated code create noise. Even complete decision coverage cannot discover an entirely missing requirement. Restrict this to nominated functions; a general coverage platform is poor differentiation.

I would build in this order:

| Rank | Investment | Why it earns its place |
|---|---|---|
| **1** | **N1: protocol oracles** | Supplies the missing definition of correctness for stateful applications. Start with a few real workflows. |
| **2** | **S1: bounded DST** | Explores failures cheaply once those oracles and host models exist. Repair async replay first. |
| **3** | **N2: cost envelopes** | Small implementation, reproducible signal, direct relevance to mobile data modules and agent-generated code. |
| **4** | **S2: scoped behavioral comparison** | Excellent change-review evidence when comparing explicit business projections and capability effects. |
| **5** | **N3: upgrade/restart rehearsal** | High consequence and strong Exact3 fit. Anchor the first implementation to an actual migration. |

N4 should accompany each consequential host model as a small conformance suite. N5 comes next when a real seam consumer supplies retention expectations. N6 is lower priority.

The seeds need substantial narrowing:

- **S1:** Randomize *legal host delivery choices*. Arbitrarily reordering ECMAScript microtasks manufactures impossible executions. Checkpoints cannot capture pending async work; exploration must replay prefixes from quiescent boundaries. Measure complete trial throughput—33 µs template reset does not imply 33 µs simulation.
- **S2:** Exact replay and revision comparison need different semantics. New code may legitimately change call order, arguments, or fuel. Feeding old responses positionally can produce nonsense. Use request-aware host models, explicit observation projections, and separate old/new templates; restoring old closures does not install new code. Node parity finds engine/platform disagreements, not business intent.
- **S3:** Property generation and shrinking belong inside the shared runner. **Arbitrary bytecode mutation is a trap:** invalid mutants test the verifier, equivalent mutants inflate noise, and lowered operations obscure actionable source changes. If mutation becomes worthwhile, select semantic mutations from Oxc and emit verified bytecode.
- **S4:** Ordinary executable assertions are useful immediately. A pure-TS SMT product is premature: IEEE-754, coercions, exceptions, aliasing, and unsupported constructs require exact semantics and honest rejection. Mathematical-real arithmetic silently proves the wrong program. Require a demonstrated business function that benefits before funding this.
- **S5:** Manifest diffs are a cheap, useful review feature. The current turn/session taint latch supports conservative sink restrictions; it does **not** establish precise value provenance or general noninterference. Full dynamic taint would threaten the hot-path constraint. Avoid presenting coarse taint as a secret-leak proof.
- **S6:** Small failure artifacts and command-line replay are shared infrastructure worth finishing. A timeline GUI is premature. Quiescent checkpoints do not provide arbitrary reverse stepping, and redaction can change branches or destroy reproducibility. Distinguish faithful, transformed, and unreplayable captures.

The crucial shared foundation is **a complete test-world state**:

`guest state + host-model state + pending deliveries + oracle state + budget policy`

The current [checkpoint/fork implementation](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/sandbox.rs:568), consistent with LLP 0014.003 §2.1, snapshots guest state and shares task budgets across forks. It does not snapshot arbitrary host state. Cloned capability handlers can still reference shared external state. Independent trials therefore need explicit host-model cloning and budget initialization; production rollback protections should remain intact.

Build one optional runner around that boundary. Share logical observations, bounded shrinking, source attribution, and failure artifacts across protocol checks, DST, behavioral comparisons, and upgrade tests. Keep exact replay strict; make comparison equivalence explicit. Pin artifacts to code, compiler, and model versions.

Use the existing test check for a bounded corpus and asynchronous runs for exploration. For humans and coding agents, the valuable output is a small counterexample showing the rule, offending effect, and source location—not a universal “confidence score.”
