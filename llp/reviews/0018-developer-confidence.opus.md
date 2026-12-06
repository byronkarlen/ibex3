# Panel Brainstorm — LLP 0016 (opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel brainstorm (`skills/panel/SKILL.md`, HEAD `162063e`)

---

# Seat report: tools that give developers confidence in their own JS/TS code

## Repo facts that change the seed ideas

- **Checkpoints only exist between turns.** `AgentSession::checkpoint` (`crates/ibex-agent/src/sandbox.rs:571`) refuses whenever there are active frames, pending microtasks, timers or host roots. So nothing can fork in the middle of a race. A tool that needs to branch mid-turn has to restart from a `RealmTemplate` reset (about 33 µs) and replay a fixed sequence of host decisions up to that point. At 33 µs a restart is cheap, so this is the right design anyway.
- **All nondeterminism comes from the host.** In single-threaded JS the spec fixes microtask order. What varies is host-side: the order capability calls complete in, timer ties, latency, faults, and clock, random-number and timezone seeds. That space is small enough to explore systematically, not just sample.
- **`taint_mask` is a single u64 per turn.** Tracking taint per value would need tag bits on every `Value`, which costs on the hot path.
- **Fuel undercounts built-ins.** It is charged per dispatch, so an O(n) `includes` call costs one unit.
- **Nine Test262 issue clusters are open** (`issues/20261205-test262-*`). A passing test on ibex3 is evidence only for targets that run ibex3. Exact3 web targets run the browser's engine.

## New ideas

**N1. TS Truth Mode: enforce what TypeScript takes on trust, in test builds only.**
- **Hook:** every place TypeScript accepts the developer's word becomes a runtime check that reports exact `file:line:col`.
- **Gap it closes:** `as T`, `x!`, `readonly`, `JSON.parse(s) as T`, `assertNever` defaults, and `any` coming back from capability results are exactly where humans and agents lie to the checker. Hermes and V8 never see types. Normal test pipelines strip them. ibex-compile still has the TS AST while it lowers.
- **Mechanism:** a `--truth` flag for test-build lowering in ibex-compile.
  - `x!` becomes a null check that throws `TruthViolation(span)`.
  - `as T`, `JSON.parse(...) as T` and capability results get a structural check, but only for types declared syntactically in the same file (interfaces, literal unions, arrays, optional fields). Results are cached per ShapeId through a test-only native, so after warmup a check costs about one inline-cache hit.
  - `readonly` and `Readonly<T>` parameters are frozen on entry using the existing shape-flag derivation, so code that mutates its input throws at the offending line.
  - It emits only existing opcodes into a separate `.ibc`. `dispatch.c` and the default build are untouched.
- **Biggest flaw:** Oxc has no type checker. Generic, imported, mapped and conditional types must be reported as "unchecked", never guessed. Drifting toward reimplementing `tsc` is the real risk, so cap it at in-file syntactic types.

**N2. Fault-site sweep with exception-safety classification.**
- **Hook:** inject exactly one fault at each place the code awaits a capability call, and report what the code does with it.
- **Gap it closes:** error paths are almost never tested. The common real bug is a torn update: the second `await` throws and leaves state half-written. Random simulation testing finds that only by luck.
- **Mechanism:**
  - The capability manifest plus the AST list the K fault sites statically.
  - Run K+1 cases from a fresh template (roughly K × 33 µs): one baseline run, then one run per site i with site i rejected.
  - Classify each site as: propagated, handled, silently swallowed, unhandled rejection, or **torn**. Torn means state reachable from the module's exports matches neither the starting state nor the success state.
  - Output is a table of sites with source spans, plus a `ReplayBundle` for every bad cell.
- **Biggest flaw:** without declared state roots, "torn" is noisy. Some partial commits are intentional and need an opt-out annotation.

**N3. Hidden-input perturbation and flaky-test forensics.**
- **Hook:** rerun each test with different timezone, locale, clock origin, random seed and completion order. Any change in outcome is a hidden input.
- **Mechanism:** every input already arrives through `HostClock`, `HostRng` or capability completions, and is recorded. Diff the two `ReplayBundle`s, find the first host event where they differ, and report the JS stack that consumed it. That stack is captured at an existing off-hot-path boundary.
- **Gap it closes:** root-causing a flaky test in Node needs a record/replay debugger such as rr, or luck.
- **Biggest flaw:** it is worthless until the harness exists, and only matters if Exact3 apps actually have flaky async tests.

**N4. Deterministic resource contracts.**
- **Hook:** two exact, CI-stable assertions: `fuelComplexity(fn) ≤ n log n` and `retainsNothing(fn, 1000)`.
- **Gap it closes:** wall-clock performance tests are too noisy to write, so nobody does. Accidental O(n²) (an `includes` or spread inside `reduce`) is the typical agent-written performance bug. Leak tests on V8 are flaky because its GC is nondeterministic.
- **Mechanism:**
  - Complexity: run at n = 2^k under fuel and fit the exponent.
  - Retention: run N iterations, force a GC, compare reachable bytes. On failure, report the retainer path from an ibex-inspect heap snapshot.
- **Biggest flaw:** because fuel undercounts built-ins, complexity fitting needs a `work-meter` cargo feature that charges per element touched, compiled only into a test VM build. Without it the fit lies, which is worse than having no check. Retention assertions work today.

**N5. Capability-boundary contracts and mock drift.**
- **Hook:** validate every fake or recorded capability response against the tool's `output_schema`, which already exists on `ToolMeta` (`crates/ibex-agent/src/tools.rs:61`).
- **Gap it closes:** hand-written mocks encode the author's assumptions, so tests pass against a host that doesn't exist.
- **Mechanism:**
  - Call `validate_json_schema` at the fake boundary.
  - Build fakes from recorded `ReplayBundle` responses, not by hand.
  - When a host's schema changes, flag fakes that are no longer possible.
- **Biggest flaw:** schemas don't capture stateful behavior, such as create-then-get consistency.

**N6. Function-level test-result caching that is actually sound.**
- **Hook:** key each test's outcome on hashes of the bytecode it actually executed, its host-decision script, the template hash and the VM build. Skip tests that are provably unaffected.
- **Gap it closes:** this kind of caching is unsound in Node because of hidden inputs. ibex3's inputs are closed, so it can be sound here.
- **Biggest flaw:** it needs per-function hashes that survive constant-pool renumbering. More importantly, 33 µs resets mean suites are already fast. It solves a problem ibex3 mostly doesn't have.

**N7. Mining invariants from observed object shapes.**
- **Hook:** record ShapeIds, nullability and value ranges at exported boundaries, then surface contradictions. Example: "`user.email` was undefined in 3% of replayed production calls, but TS says `string`."
- **Biggest flaw:** Daikon-style invariant mining has a history of mostly noise. The useful part is contradictions between declared and observed types, which is N1's data. Don't build it as a separate project.

## Critique of S1–S6

- **S1 (simulation testing):** right goal, wrong mechanism.
  - Forking checkpoints mid-schedule isn't possible because of the quiescence rule.
  - Drop OOM and fuel-exhaustion injection from app-facing runs. Those exercise the VM, and app code can't meaningfully handle being terminated.
  - Recast it as systematic exploration of host completion orderings: exhaustive while about 6 or fewer completions are pending at once, random beyond that. Minimize failures with ddmin over the host-decision script.
  - N2 is the first slice that can ship.
- **S2 (behavioral diffs):** the strongest signal for agent PRs. The hard, unglamorous part is normalizing the diff: object identity, generated IDs, timestamps, and the order of Maps built from capability results. Specify that up front or reviewers drown in noise.
  - Split `--diff-node` out. It measures ibex3's own conformance (the open Test262 gaps), not the user's code. It's useful, but it's a different product with a different owner.
- **S3 (property tests and mutation testing):** build property-based testing.
  - Bytecode mutation is a trap. `.ibc` mutants mostly hit register allocation and peephole artifacts, many mutants are equivalent, and failures land at bytecode locations rather than source lines.
  - Mutate the Oxc AST instead, and only on lines the diff changed. That answers "would your tests notice if this new line were wrong?", which directly targets agent-written tests that assert nothing.
- **S4 (contracts and SMT):** runtime contracts used as property-test oracles are cheap and good.
  - Z3 over a "pure TS subset" is a trap. Floating-point and NaN/−0 behavior, `ToPrimitive` coercion, arrays being objects, and closures leave a tiny tractable subset, and app developers won't write `ensures` clauses.
  - The team's Verus/Z3/Lean fluency makes this look closer than it is. Verifying the VM is not the same as verifying apps.
- **S5 (capability diffs and taint):** a per-PR manifest diff is nearly free and worth building.
  - Per-value taint tracking is a trap because of hot-path tag bits.
  - Use **canary taint** instead: in test runs, give secrets and PII unique canary values, then scan every sink for them. Sinks are logs, capability arguments, `ReplayBundle` outputs and thrown messages. Also match common encodings: base64, hex, JSON-escaped, URL-encoded, and substrings of 8 or more characters. This costs nothing in the VM and catches the common leaks.
- **S6 (time-travel debugging and production replay):**
  - Debugging within a turn is feasible: `fuel_spent` is a deterministic logical clock, so restart from the last quiescent point and pause at fuel N with `InterruptHandle`.
  - But a scrubbing UI or debug-adapter frontend is a big build with little value for agents. Agents need queries ("when did `x.total` last change?", answered by a watchpoint over a re-run), not a timeline to scrub.
  - Production replay capture is valuable, but `SecretRedactor` does lossy string replacement. Redacted inputs can change control flow, so the replay diverges and the test silently covers a different run. It needs divergence detection and format-preserving redaction tokens.

## Ranking

**Build now, in this order:**
1. A shared harness, plus N2 (fault-site sweep) and S1 recast as host-schedule exploration on the same host-decision script.
2. S2 behavioral diffs over the replay corpus and property-test inputs, including a diff of the ordered capability calls.
3. N1 TS Truth Mode, limited to in-file types.
4. S3 property testing with S4-style runtime contracts as oracles, plus mutation testing on the AST, limited to changed lines.
5. Lightweight S5: the manifest diff plus canary taint.

N3 and N5 are cheap add-ons once the harness exists. N4's retention assertions are fine now. Its complexity fitting waits until the work meter exists.

**Traps or premature:**
- SMT proofs over app code (S4)
- bytecode-level mutation (S3)
- per-value taint (S5)
- a time-travel UI (S6)
- OOM/fuel injection in app-facing simulation runs (S1)
- N4's complexity fitting before the work meter exists
- N6 caching
- N7 as a standalone project

## Shared foundation that makes these compound

All three pieces are opt-in crates or flags and add zero bytes to the default `ibex-vm`.

1. **One host-decision script (`HostScript`).** It is a single serializable record of every host decision: completion order, latencies, a fault at site i, clock/timezone/random seeds, and capability responses.
   - Every tool above is just a different generator of scripts plus a different check on the outcome.
   - A `ReplayBundle` is a recorded script, and minimization is ddmin over the script.
   - Every failure ships as a bundle plus a generated TS regression test.
   - If each tool invents its own schedule, fault and fake formats, you get five fragmented products.
2. **One outcome record and one normalized diff.** The record holds:
   - the canonical return value or thrown error
   - the ordered list of capability calls
   - the change in state reachable from exports
   - fuel used and heap size

   S2, N2's torn-state check, N3 and mutation scoring all consume it. Define the normalization rules once.
3. **Test-only compilation in ibex-compile.** Truth checks, fault-site IDs and function-entry sets are emitted as existing opcodes into a separate `.ibc` that the existing bytecode verifier checks. That means no new opcodes, no `dispatch.c` changes, and everything built ahead of time, consistent with the rules.

**Scope fence:** the harness runs Exact3 modules against host capabilities. No Jest or Vitest API emulation and no npm test-runner compatibility. That is exactly the creep toward a Node CLI replacement that `NOT-DOING.md` forbids. Per `RULES.md`, each sub-RFC needs an implementer and a date. Write the `HostScript` and outcome-record RFC first, because every other piece depends on them.
