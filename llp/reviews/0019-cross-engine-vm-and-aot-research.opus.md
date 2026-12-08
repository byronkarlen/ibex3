# Panel Review: LLP 0019 & 0019.000–0019.004 — Opus

- **Documents:** `llp/0019-cross-engine-vm-and-aot-research.research.md`, `llp/0019.000`–`0019.004` (Pass 1 Draft)
- **Reviewer:** Seat 4 (Weight 4) — Opus (`claude -p --model claude-opus-4-6 --effort xhigh ...`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

## Blind panel review of LLP 0019 and 0019.000–0019.004

I found five fundamental issues, listed most serious first. Each one was checked against the code, not just the RFC text.

---

### 1. 0019.004: the safety rule for memoizing `(pc, pos)` doesn't fit ibex3's compiled RegExp ops. It wrongly allows some patterns and wrongly rejects others.

**The issue.** The rule assumes an `Op::EmptyCheck` that is only emitted for loops whose body can match empty. ibex3 has no such op. Its ops are in `regexp.rs:288-313`, and two of them break the RFC's assumptions:

- **Counted-repetition ops are not excluded, and memoizing with them is unsound.** `{n,m}` compiles to `SetCounter`/`DecCounter`/`DecAndJnz`/`JZero` (`regexp.rs:765`, `:807-813`). The counter is part of the matcher state, but the memo key `(pc, pos)` ignores it. Counterexample: `/^(?:a|aa){3}b/` on `"aaaaaab"`.
  - The path a, a reaches the alternation's `Split` at position 2 with one iteration left, and fails.
  - Later, the path `aa` reaches the same `(Split, 2)` with two iterations left. The memo prunes it.
  - The result is `null`. The correct answer is a match (`aa,aa,aa,b`).
- **The progress-check ops are emitted for every general loop, so excluding them disables the RFC's own examples.** `MarkProgress`/`CheckProgress` are ibex3's empty-iteration check. They are emitted for every general `*`, `+`, `{n,}` and `{n,m}` loop, whether or not the body can match empty (`regexp.rs:~836-841`). So `/(a+)+b/` and `/(a|aa)+b/` contain them. A rule that "strictly excludes" the empty check excludes the RFC's headline catastrophic cases, so the `< 0.1 ms` targets can't be met.

**Why it's fundamental.** The rule as written gives wrong `null` results on ordinary `{n}` patterns, and it never applies where the feature is supposed to help.

**What I'd do instead.**
- Compute at compile time whether each loop body can match empty, and emit `Mark`/`CheckProgress` only when it can. For bodies that can't match empty the check always passes, so memoizing them is exact.
- Exclude counter ops from memoization, or unroll small `{n,m}` loops before memoizing.
- State that the linear-time guarantee only holds while `memo_ids × (len+1) ≤ 2M bits`. Above that, the matcher falls back to the exponential backtracker, and the attacker controls `len`.
- Postpone Teddy and OnePass until a measured workload needs them. NOT-DOING says only what the Hermes bar requires gets built.

---

### 2. 0019.001 §2.3: direct calls without a `CallFrame` can't recover from a bailout once the callee has a loop or side effects

**The issue.** The existing `direct_num.rs` pattern is sound only because it has "zero mid-recursion replay bailouts" (`direct_num.rs:16`). The RFC extends it to callees that contain a specialized loop over a TypedArray. Those loops jump to `L_pc_{pc}` generic code when a check fails mid-loop (out-of-bounds index, non-number value, a fast leaf bailing, a cold IC). Generic code needs a frame: it spills registers to `fp->regs` so the GC can find them. A frameless `{prefix}_direct_fn_{id}` has nowhere to spill.

The "trap guard" (return 0 with zero side effects, then the caller retries through the normal `CallFrame` path) also doesn't hold for the RFC's own target. `setHeight` writes `sums[n] = h` *before* its loop's preheader (`gate1-exact3-bench.mjs`, `setHeight`). Retrying runs that write a second time and charges fuel twice.

**Why it's fundamental.** The design has no sound way to fall back mid-loop, and the side-effect-free retry it relies on doesn't exist for `setHeight`.

**What I'd do instead.** Ship §2.1 (pre-validated TypedArray raw workers) by itself. That is where most of the `splitSum` win is, and it looks sound. Then re-measure. If frame cost still matters, pick one of:
- push a real but cheap `CallFrame` (no zero-fill when the verifier proves every register is written before it's read) and call `{prefix}_fn_{id}` directly; or
- build the frame lazily at the bailout point: push a frame, spill live registers, and resume the generic function at that pc.

---

### 3. 0019.003: the cold-boot root cause and the "≥ 2×" target don't hold up

**The issue.**
- **The benchmark mostly measures process launch.** `boot-*` is whole-process wall time (`bench/run.mjs:7`, `:301`).
- **The recorded data contradicts the attribution.** On macOS, `boot-empty` takes 6.4–7.0 ms, *more* than `boot-1400str` at 6.2 ms (`results-m5ultra-pgo.json`). The RFC's own numbers have `boot-empty` (8.02 ms) at about 2× `boot-512str` (4.27 ms). An empty script can't be slower because of string copying, so noise and OS launch cost dominate.
- **ibex3 already beats Hermes here.** On Linux, `boot-empty` is 2.5 ms against Hermes at 5.0 ms.
- **Module strings are already materialized lazily and cached once per string id** (`modules_rt.rs:488-491`). §2.2 therefore saves roughly 170 KB of one-time memcpy, which is tens of µs. In return, long literals become `StringSlice` cells that miss the flat-string fast paths on every use. The `def_prop_attrs` descriptor churn is also well under 1 ms.

**Why it's fundamental.** The ≥ 2× target can't come from these changes, and §2.2 trades a one-time cost of microseconds for a cost on every use.

**What I'd do instead.**
- Measure inside the process first: `Vm::new`, module load, top-level init, and dyld/page-in/code-signing time.
- If intrinsics setup turns out to matter, boot AOT binaries from an embedded IBS0 intrinsics snapshot. `Vm::from_snapshot` already exists and skips intrinsic setup entirely.
- Drop §2.2.
- §2.1 is harmless; keep it if you want it.
- §2.3 (`--aot-select auto`) and §2.4 (single-shot `JSON.parse`) are sound and worth keeping.
- §2.5 is chasing a 0.9% interpreter gap, which is within the noise of a 5-sample median.

---

### 4. 0019.002: it assumes `last` is a register, but it's a heap cell, which breaks "zero mutations" in 0019.000

**The issue.** In `microBody`, `let last = null` is declared at the top level of the script (`workloads.mjs:252`, `:281-284`). It is captured by the hoisted `benchMain` and reassigned there, so it compiles to an upvalue cell, the same way `f` in `m-call0` does.

Each iteration therefore does:
- a `LoadCell` of `last` for the comparison, and
- a `StoreCell` of a nursery object into a cell that is old-generation after the first GC. That store goes through a write barrier (`dispatch_call.inc.c:138-154`), which can set `DISPATCH_OOM`.

The RFC's model is "`boxed_regs r{last}`, zero write barriers". That is wrong. Allocation-tolerant `loop_cfg` would have to accept heap writes in the specialized loop.

That collides with the body-wide flags in 0019.000, which allow hoisting only when the loop has "zero `StoreCell`s" (for `LoadCell`) and "zero property writes" (for `CallProp0`). Once both RFCs land, whoever loosens those flags for 0019.002 could quietly break 0019.000's hoisting.

The `fresh !== prior` fold is sound, but it exists only because the micro-benchmark's `last` variable was written to stop the allocation from being optimized away. It's shaped around the benchmark. Recorded results already have ibex3 about 3× faster than Hermes on `m-alloc-obj4`.

**What I'd do instead.**
- Give `loop_cfg` one explicit per-iteration effect summary, shared by both RFCs: which cells and arrays are written, which allocations happen, and whether anything can GC.
- Make hoisting depend on those write sets possibly aliasing, not on a body-wide "no StoreCell" flag.
- Support `StoreCell` plus the barrier in the fast path, including the OOM check.
- Re-derive the targets from a real bytecode dump.
- Keep the identity fold only as a by-product, not as a goal.

---

### 5. Across 0019.000, 0019.001 and 0019.002: `loop_cfg` is turning into a second compiler

**The issue.** Every AOT gap in the table comes from `loop_cfg` being all-or-nothing: one unsupported op rejects the whole loop. All three RFCs respond the same way. Each one teaches `loop_cfg.rs`/`loop_emit_cfg.rs` (1,042 and 1,057 lines today) its own copy of semantics the generic emitter already has:
- polymorphic inline caches (PICs) and `proto_epoch` checks (already in `emit_ic.rs`);
- forwarding values from freshly allocated objects (already in `alloc_opt.rs`);
- cells, method calls, and nursery allocation.

Every feature now has two implementations whose behavior has to match, and both files will exceed the 1,500-line cap.

**What I'd do instead.** Let a specialized loop handle an op it doesn't support by writing its unboxed values back to the `r{}` registers around that op, then calling the generic `emit_inst` for it. Registers hold NaN-boxed `u64`s, so writing a double back is just a bit-cast. Exit the loop only for ops that can GC or mutate. `loop_cfg` then owns only the unboxed representation of values, and the special-case paths (field-load merging, raw TypedArray workers) get added where a measurement shows they're needed.

---

### Verdict per document

| Document | Verdict |
|---|---|
| **0019** (research) | No independent issues; inherits items 3 and 4. Several rows (boot, `m-call`, `m-alloc`, `j3-json`) are already well under Hermes in recorded results, so the doc should say the targets are Node/Rust, not the Hermes bar. |
| **0019.000** | **READY.** The soft fallback is fine: the preheader sits at `L_pc_{loop_top}`, so iteration 2 re-enters the fast path. Fast leaves contain no `StoreCell`, so hoisting `LoadCell` is sound. Its only exposure is the item 4 interaction with 0019.002. |
| **0019.001** | §2.1 and §2.2 **READY**; §2.3 **not ready** (item 2). |
| **0019.002** | **Not ready** (item 4). |
| **0019.003** | §2.3 and §2.4 **READY**; §2.1 harmless but mis-targeted; §2.2 drop; §2.5 within noise (item 3). |
| **0019.004** | **Not ready** (item 1). |
