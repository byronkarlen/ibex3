# Panel Review — LLP 0016 Sub-RFCs (Pass 1, fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model fable --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel RFC review (`skills/panel/SKILL.md`, Pass 1, HEAD `162063e`)

---

**Verdict: Needs major reshape.** The direction is sound (one deterministic world, nondeterminism only at the host boundary, no SMT, per-value taint or GUI). But the foundation is scoped as a repair of machinery that does not exist, and 0016.001 rests on VM internals that work differently at HEAD. **Confidence: 80.**

Everything below was checked against `git show HEAD:` (162063e), read-only. I ran no builds or tests, so gate-time compliance is unmeasured and the Cargo feature-unification point in 3c is from resolver semantics, not a build.

## 1. Async record/replay does not exist to be "repaired" (0016.000; blocks .002 and .003)

- **Issue:** §2.1 frames the work as lifting the rejection at `sandbox.rs:1314-1318`. Nothing at HEAD ever emits `ClockRead` or `PromiseSettle`.
  - The only producers are `driver.rs:329` (TimerFire), `sandbox.rs:415` (RngDraw), `tools.rs:479/516/588` (CapInvoke/SyncCapReturn) and `sandbox.rs:842/1195` (StopAtFuel).
  - The `ToolOutcome::Async` arm in `tools.rs` records the call and nothing at settlement.
  - The library drive loop (`drive_timers_and_microtasks` in `driver.rs`) handles timers and microtasks only. Host promises are settled solely by the worker-RPC loop in the binary (`bin/ibex3-agent.rs:465`).
  - `HostClock::Callback` is `Fn() -> i64` (`driver.rs:~62`) with no VM access, so .002's "JS stack at the first `ClockRead`" needs a default `ibex-vm` API change.
- **Why fundamental:** .002's `PendingSettleQueue` and .003's capture story assume a scheduler and recorder that must be designed from scratch. It is the largest piece of the program and is budgeted as a patch.
- **Change:** Make .000's first deliverable a library-level host-promise scheduler plus settlement recording in `ibex-agent`. That scheduler is the single seam .002 later permutes. Drop the v1-bundle compatibility language (RULES: no compat before 1.0).

## 2. The unit under test is the agent snippet, not an Exact3 module (all; worst in .002 and .005)

- **Issue:** The witness format only covers Code Mode turns, and two engines test contracts nobody has defined.
  - `ReplayBundle` embeds `source`, and replay recompiles it as a wrapped async snippet (`sandbox.rs:~346-385`, `replay_with_limits`).
  - `EffectClass`, `taint_mask`, `ToolMeta` and `plan()` exist only in `crates/ibex-agent`.
  - The Exact3 boundary (`ibex-seam`, `ibex-native-abi`) has no journal, effect class or recorder.
  - No storage, commit or migration capability exists in any crate. 0016 §4.2 item 5 concedes real adapters are not in-repo.
- **Why fundamental:** The findings have no ground truth, so they are false-positive traps.
  - `CRASH_DOUBLE_EFFECT` flags every effect-calling turn not written as an idempotent workflow, though no retry contract exists.
  - `TornState` ("neither initial nor success") flags any handler that durably records a failure status.
  - `UpgradeRehearsal` results depend on the commit granularity of an invented `KvHostModel`.
  - This is the speculative-spec case RULES.md:60-65 bans, and `NOT-DOING.md:9` ("Everything not required by that does not exist") is unaddressed.
- **Change:**
  - State the unit explicitly: agent Code Mode turns over `ToolRegistry`.
  - Cut `CrashResumeChecker`, `UpgradeRehearsal` and `KvHostModel` until a real storage adapter and retry contract exist.
  - Keep the fault sweep, but classify against a user-supplied state invariant.
  - Move IBW1 round-trips and codec-rejection tests into the `ibex-native-abi` and `ibex-seam` test suites. They test the VM, not guest code.

## 3. All three 0016.001 oracles assume VM internals that differ at HEAD

**a. Hung-await detection has no frame to find.**
- **Issue:** Async functions are state machines over ordinary closures and upvalue cells (`ibex-compile/src/resumable.rs:1-8`). `ibex-heap/src/cell.rs:416-439` has no generator or frame kind, and I found no state-to-span table in `.ibc` debug info. The canonical case, `await new Promise(() => {})`, is also unreachable from roots, because the pending promise holds the continuation and not the reverse.
- **Why fundamental:** `pending_async_frames` scanning "reachable from roots" returns nothing for the RFC's own test 1.
- **Change:** Ship rejection, timer, cap and handle checks plus the turn-level hang already detected at `sandbox.rs:~771`. Defer per-await spans until the compiler emits an await table.

**b. Retention diffing uses node IDs that do not survive a collection.**
- **Issue:** The nursery is Cheney-evacuated and the old generation is two-semi-space copying (`ibex-heap/src/gc.rs:3-4`). Node IDs are addresses (`heap_snapshot.rs:95-101`).
- **Why fundamental:** Every `collect_major()` moves every object, so "in `S_2k`, not in baseline" is meaningless.
- **Change:** Keep the byte/count plateau, which needs no identity. For attribution, diff a histogram keyed by kind/shape plus retainer-path signature, and print the shortest path to the fastest-growing class.

**c. The work meter cannot see its own example without breaking its constraints.**
- **Issue:** `Array.prototype.includes/indexOf` and `String.prototype.includes/indexOf` run in C fast paths (`dispatch_native.c:512`, `:290`) shared by the interpreter and AOT. They never reach Rust.
- **Why fundamental:**
  - Metering them means editing `dispatch*.c` or disabling fast paths, which the RFC forbids or which changes the VM under test.
  - CI runs `cargo test --workspace --all-features` and `cargo build --release --bin ibex3` from the workspace root (`ci.yml:38,51`). A feature that `ibex-verify` enables on `ibex-vm` therefore unifies into the tested and released VM. §4 step 4's `-p ibex-cli` build hides this.
  - The Rust builtin files are already at the cap (`array_generic.rs` 1,485, `collections.rs` 1,495, `vm.rs` 1,497).
- **Change:** Cut `builtin-work-meter` and the log-log fit from v1. Ship `max_cap_calls` (N+1) and advisory fuel ceilings. Document that fuel counts back-edges and calls only (`dispatch.c:529,632,658,683`), so builtin scans are invisible.

## 4. Tolerant responder modes produce an incoherent host (0016.000 §2.3, 0016.003 §2.1)

- **Issue:** `MatchByToolArgs` serves responses keyed by `(tool, args)`. For a stateful tool, a response is only valid at its recorded position relative to writes. `HostModelFallback` then mixes recorded responses with a model that never saw the recorded writes. Separately, a bundle is source-hash and fuel-parity checked (`sandbox.rs:~1277`, `~1470`), so it cannot be replayed against `new.ibc` without a new format.
- **Why fundamental:** New code that moves or adds a read around a write gets an answer from the wrong logical time. Twin diffs then yield both false diffs and false "no diff".
- **Change:**
  - Keep `StrictSeq` for reproduction only.
  - For twin diffs, run both versions against identical `HostModel` clones.
  - Use a bundle only as an input source, and mark it invalid past the first call-sequence divergence.
  - Move `SynthesizeFromSchema` out of the foundation.

## 5. Instrumented builds are not the program being verified (0016.004, 0016.005; couples to .000, .001, .003)

- **Issue:**
  - `--check-boundaries` and `--instrument-branches` add calls, loops, allocations and property reads. Getters and Proxy traps fire during validation.
  - `Object.freeze` on `readonly`/`Readonly<T>` parameters is a semantic error. TS `readonly` constrains the callee's view; freezing permanently breaks the caller's later legitimate mutation, and modules are strict, so it throws. Default NaN rejection on `as number` has the same character.
  - "5–10 line hooks" understates the compiler work. TS wrappers are peeled at 18 unwrap call sites (receivers and callees at `ts.rs:695,767` and `expr.rs:855`; place targets at `expr.rs:581-589`). So `resp.data!.x` and `(v as T).m()` bypass the `expr.rs:335-338` hook. `lower.rs` is at 1,473 lines.
  - In-file-only types exclude the normal case of imported types.
- **Why fundamental:** Witnesses are fuel-indexed and replay enforces fuel parity. Instrumented runs cannot replay captured bundles, and cost envelopes measured there do not describe release `.ibc`. Yet .005 composes hygiene, boundary truth and coverage in one trial.
- **Change:**
  - Split .004. Ship `x!` checks and harness-side `ToolMeta.output_schema` validation of mocks and replays; neither needs a type table.
  - Defer `as T` structural checks until measured on real Exact3 code. Drop freezing.
  - Declare that fuel, cost and replay oracles run only on uninstrumented `.ibc`.

## 6. Six RFCs frozen before the foundation has one consumer, and the abstraction does not fit them (program-level)

- **Issue:**
  - `Oracle::check(&TurnOutcome)` is a pure function of one outcome. `RetentionOracle` needs a live VM across 36 turns, `CostEnvelopeOracle` runs a workload five times, and the sweeps, twin diff and upgrade rehearsal are drivers.
  - `TurnOutcome.hygiene` is "populated by 0016.001".
  - Running a turn needs `eval_isolated`, which is private and already near-duplicated by `eval_internal` in a 1,478-line `sandbox.rs`.
  - `bisect.rs` is redundant. Tool callbacks receive `&mut Vm`, so each `CapInvoke` can record its stack span (the RFC's own `stack_span`). First divergence is then a linear transcript compare. Throws already carry `ThrownReport` frames. Fuel offsets are not comparable between old and new code.
- **Why fundamental:**
  - .001–.005 are written against APIs that will change once .000 is built.
  - All seven documents share one date, and 0016 takes 7 of 15 working-set slots (14/15).
  - §4.3 cites `NOT-DOING.md` for Jest and DAP exclusions that the file does not contain.
- **Change:**
  - Collapse to one RFC now, containing:
    - the scheduler and recording from issue 1;
    - a `TestWorld` runner extracted from the duplicated eval paths;
    - `Finding` and the report format;
    - quiescence checks;
    - the invariant-based fault sweep;
    - the static manifest diff.
  - Leave out the `Oracle` trait, responder modes, bisect and a new CLI until two consumers demand them.
  - Write later RFCs after that slice lands, each with its own date and one line naming what it unblocks.

## Per-RFC status

No RFC is free of fundamental concerns as a whole document. These parts have none:

- **0016.002:** the legal-host-schedule premise and the four protocol predicates.
- **0016.003:** the static `CapManifest` diff (`ibex-bc/src/manifest.rs:40`, `format.rs:968`) and canary-taint scanning.
- **0016.004:** `x!` checks and tool-schema validation.
