# Panel Brainstorm — LLP 0016 (grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -p ... -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel brainstorm (`skills/panel/SKILL.md`, HEAD `162063e`)

---

I'll read the constraints and the primitives already on HEAD so the new ideas stay specific to ibex3, then rank the combined set.The VM is already the trusted part. Guest confidence comes from oracles that fall out of journals, shapes, and schemas. Most of S1–S6 are one mechanism — fork a quiescent checkpoint, run, compare a canonical trace — in different costumes. Build that once, in a dev-only crate.

## Additional ideas

### N1. Turn-hygiene oracle
A turn is wrong when the return value is right and a timer, rejected promise, minted cap, or retained closure is left behind.

Node tests assert return values. Leaked `setInterval`s, unhandled rejections, and stashed host caps are invisible there, and V8 snapshots are nondeterministic and too slow to assert on.

`Checkpoint` already refuses a non-quiescent VM. After the turn, diff that checkpoint: empty microtask queue, empty timer table, empty unhandled-rejection tracker, `CapTable` back to prelude slots, `external_gc_bytes` flat, globals equal to the template plus an explicit export list. Read this through `ibex-agent`, `ibex-inspect`, and `describe_realm`. `dispatch.c` stays untouched.

Stateful modules legally retain caches. An implicit "heap must equal the template" check is noise unless the retain-set is an explicit export list.

### N2. Effect-class honesty by double execution
`Pure`, `Read`, and `Idempotent` are claims. Run the turn twice from one `fork()` and check the claim.

Tool authors and agents label effects optimistically. A mock cannot show that the second `Charge` carries different arguments.

Apply one `ReplayBundle` to two forks. `Pure`: identical `ReplayValue` (this encoding already keeps `-0` and `NaN` bits), no `CapInvoke`, equal quiescent heap digest. `Read`: digest unchanged apart from the return, only `Read` tools. `Idempotent`: both runs' `(tool, args)` receipts match. `Effect`: do not re-execute; `plan()`'s `IntendedEffectPlan` must match the committed `CapInvoke` list. This sits beside `EffectClass` in `ibex-agent`.

The journal freezes clock, RNG, and promise order, so a read of a journaled value looks pure. Honesty is relative to the recorded host. `Effect` is only checked against `plan()`, which never sees branches that depend on a refused call's result.

### N3. Type-lie fuzzer at assertion holes
Generate values that cross a real boundary and violate the nearest `as`, `!`, or `any`.

The bugs TypeScript ships are erased assertions at JSON and tool boundaries. `tsc` is silent. Whole-function random JSON drowns the signal.

The Oxc parse `ibex-compile` already performed has spans for `TSAsExpression`, non-null assertions, and `any`. The generator alphabet is the boundary `ContractShape` or `ToolMeta` JSON Schema, including `NaN`, `-0`, missing keys, and thenables. Each case resets through `RealmTemplate`. The oracle is rejection at that span, or `summarize_value_shape` agreeing with the declared return. The existing `file:line:col` maps point at the assertion.

Interior casts have no generator alphabet. Aimed at every `as` in a repo, this is a noise machine. Restrict it to values that cross the seam or a tool schema.

### N4. Schema round-trip as the automatic oracle
The Contract shape or tool schema is already a predicate. Stop asking humans to write a second one.

Hand-written tests drift from `ToolMeta.output_schema` and from pre-registered hidden classes. The failure then appears as a `TypeError` deep in the callee.

`ibex-seam` already registers one monomorphic `ShapeId` per `ContractShape`. A dev-only runner feeds valid `TypedSlab` rows and asserts that `ShapeId` holds and the output validates, and feeds rows the codec must reject and asserts the rejection happens in the codec. A reset is tens of microseconds, so ten thousand rows is a fraction of a second. This validates and materializes existing shapes. It does not interpret Contract, so `NOT-DOING.md` stays intact.

A schema-valid wrong number passes. This catches boundary and monomorphism bugs, not business intent.

### N5. Temporal assertions on the effect journal
Assert order and cardinality of host calls: at most one `Email`, `Commit` before `Email`, no `Effect` after abort.

Agent-written bugs are often the right calls in the wrong order, or twice. Return-value equality stays green for a doubled charge. Mocks delete the trace the assertion needs.

Four predicates over the existing `ReplayEvent` stream plus `EffectClass`: `before`, `at_most(n)`, `exactly(n)`, `absent_after`, evaluated on `CapInvoke`, `TimerFire`, and `StopAtFuel`.

A checked-in full-trace digest is S2 under another name. The predicate language will accrete into a bad linear temporal logic. Ship four predicates. The journal also cannot see pure guest branches that never called out.

### N6. First-divergence slice
On any mismatch, binary-search fuel and emit the shortest `ReplayBundle` prefix plus the source span of the first differing safepoint.

The throw stack is the symptom. An agent repairs faster from "first diverging `CapInvoke` at `billing.ts:40`" than from a 4 MiB journal. A scrubber assumes a human with time.

`InterruptHandle::Pause` and `StopAtFuel` already stop a consistent VM. Exponential search between two forks compares `ReplayValue` returns and the next `CapInvoke`, only at pause safepoints. `CallFrame.mod_id` maps through the debug source map. Run this only on the failing case.

A copying collector will hash two equal graphs differently if the digest walks addresses or raw `ShapeId` assignment order. The digest has to be a canonical walk: sorted atoms, IEEE bits, generation-stripped caps. Per-opcode blame on allocating code points at the allocator. Stop at the first diverging host event or return.

### N7. Falsification-gated invariant mining
Propose invariants from seam columns and effect receipts, try to kill them, and let a human accept only the survivors.

Property-based testing and SMT stall because nobody writes the property. Mining open JavaScript objects is useless under prototypes and aliasing. Mining `ContractShape` columns, `taint_mask`, and `CapInvoke` scalars is a finite language.

An offline pass over a corpus proposes linear relations on numeric fields, shape-id stability, taint-bit implications, and effect cardinalities. A candidate is acceptable only after the N3/N4 generator fails to kill it within a fixed fuel budget. Accepted lines live in a lockfile the N4 runner already consumes.

Survivors of a weak search become law, and the next generator improvement flags the world. Cap the accepted set to a handful of lines per module, and store the seed that failed to kill each one.

### N8. Rust twin on the same rows
Where a Rust function already implements the logic, diff it against the TypeScript module on one `TypedSlab`.

Fixture tests rebuild a JSON cousin of the real row and miss fields the seam actually passes.

The harness calls the Rust function and the guest export on the same borrowed row, encodes both as `ReplayValue`, and resets. A full 256-row seam turn is about 200 µs, so this is an ordinary unit test.

A Rust twin written only to be an oracle is a second product and will drift. The harness pays off only for logic that already exists on the Rust side.

## Rank

### Worth building now

1. **N1 together with a narrowed S1.** Enumerate the nondeterminism that actually exists: `TimerFire` order, `PromiseSettle` order, `StopAtFuel`, and `oom_latched` only. The terminal `corrupt` heap is not a recoverable schedule. Check each schedule with the hygiene oracle. Random simulation with no oracle produces flakes and gets deleted. The tens-of-microseconds reset is what makes a few thousand schedules a local test. This is the thing Node cannot offer: the interleavings ran, and the realm came back clean.

2. **S2, offline, on one bundle.** Run old `.ibc` and new `.ibc` from one `ReplayBundle`. Diff `ReplayValue`, `ThrownReport` spans, hygiene, and `CapInvoke` arguments. That is the refactor oracle. N6 turns the diff into a span an agent can patch.

3. **N4, with N3 limited to those same boundaries.** Schemas and hidden classes already exist, so this is the only new oracle that does not need a human predicate. N8 is a mode of the same comparator where a Rust function already exists.

4. **S5 narrowed to manifest and journal diffs, plus N2.** A pull request that adds a `cap_spec` to a verified `CapManifest`, or whose journal grows an `Effect`, should fail a dev test. Twin execution makes the `EffectClass` label honest. N5's four predicates fit in this gate as about a hundred lines. A temporal language does not.

5. **N6 as the only failure surface.** Every winner above should emit one minimized bundle and one source span. That is the artifact an agent can consume, and it is the interface of the shared foundation.

### Traps

**S4 is a tarpit.** A pure-TypeScript SMT subset duplicates TypeScript and `ContractShape`, pulls a solver into the dev loop, and dies on objects, `NaN`, exceptions, and getters. The existing Z3 QF_FPBV setup models ibex `Value`, not guest programs. Revisit only after N7 has numeric invariants that search cannot kill and someone still cares. Until then the subset grows without an owner.

**S3's mutation half is a vanity metric.** `.ibc` is verified on load for register bounds, control-flow integrity, and the builtin allowlist. Most byte mutations fail verification or trap, so every test "kills" them. Survivors are dead stores and equivalent opcode swaps. The fast-reset property-testing half of S3 is real, and it is S1/N4 plus a user predicate. Source-level mutation of comparison operators is a modest known win and does not need this VM.

**S6 as a product.** Production capture plus a scrubber is a second product. `SecretRedactor` cannot see implicit flows, because `taint_mask` is an explicit `u64` that tools set, not a PII analysis. A mobile embedding should not record journals. Agents do not scrub timelines. The piece worth keeping is "save this `ReplayBundle` as a test." The debugger is `Pause` plus N6.

**`--diff-node` inside S2.** ibex is an ES2024 subset with lockdown and no ambient I/O. Cross-engine diffs report those choices as guest bugs. Engine parity already has a home in the Test262 gate.

**Fuel ceilings as a blocking oracle, and coverage gates.** `StopAtFuel` is a good probe inside N6. Checked-in fuel budgets move whenever `ibex-compile` or the AOT selector changes, and interpreter fuel does not measure AOT'd code. A greater-than-2× fuel or allocation delta is a non-blocking note. Line coverage as a merge condition is a weak proxy and creates pressure to instrument `dispatch.c`. Coarse coverage is already implied by which functions appear on `CapInvoke` stacks and `ThrownReport` frames.

**N7 with the falsification gate removed.** Accepted accidents become a golden-trace lockfile with worse diagnostics than S2.

### Shared foundation

One dev-only crate, linked into neither `ibex-vm` nor the `ibex3-agent` worker, speaks a single quiescent turn record:

- the existing `ReplayBundle` (`ClockRead`, `RngDraw`, `TimerFire`, `CapInvoke`, `SyncCapReturn`, `PromiseSettle`, `StopAtFuel`)
- `ReplayValue` results and thrown spans
- hygiene delta (timers, rejections, cap-table generation, retain-set digest)
- `CapManifest` digest, `EffectClass` multiset, `taint_mask`
- output `ShapeId` and `summarize_value_shape`
- the generator seed

Digest heaps only at quiescence, canonically, with generations stripped. Schedule search, old/new diff, schema checks, effect honesty, and blame all read and write that record. Blame single-steps only the minimized failure, so the release interpreter never grows a trace flag. This is ordinary `cargo test` on modules a human opts into. It is not a sixth blocking check, and it stays inside the 60-second gate. Patch filtering falls out later from function ids already recorded on frames, once a corpus exists.

Five sub-RFCs that each invent a trace format will fragment the only advantage this VM has: the trace is already deterministic, already lossless, and already small.
