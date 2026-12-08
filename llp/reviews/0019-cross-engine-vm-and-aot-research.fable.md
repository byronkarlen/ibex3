# Panel Review: LLP 0019 & 0019.000–0019.004 — Fable

- **Documents:** `llp/0019-cross-engine-vm-and-aot-research.research.md`, `llp/0019.000`–`0019.004` (Pass 1 Draft)
- **Reviewer:** Seat 2 (Weight 2) — Fable (`claude -p --model fable --effort xhigh ...`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

**Verdict:** 0019.004, 0019.001 and 0019.002 each have a soundness hole as written, 0019.003's boot half is unmeasured, and 0019.000 is ready apart from one section that belongs in the frontend. Nothing was built or run; this is from reading code, and the RegExp counterexample is hand-traced against the compiled op sequence.

| RFC | Verdict |
|---|---|
| 0019.000 | READY, except §2.2 (issue 4) |
| 0019.001 | Not ready: §2.3 (issue 2); §2.1 superseded by issue 4; §2.2 specifies nothing |
| 0019.002 | Not ready: issue 5; §2.2 array fusion is fine |
| 0019.003 | §2.4 JSON and §2.3 `--aot-select auto` READY; boot and §2.5 not ready (issue 3) |
| 0019.004 | Not ready: issue 1 |

### 1. 0019.004 — the `bitstate_safe` predicate is wrong against the real op set
- **Issue:** The predicate names ops that don't exist (`EmptyCheck`, `Lookahead`); the real set (`regexp.rs:288`) has `MarkProgress`/`CheckProgress` and counter ops.
- **Unsound:** `{n}` with n ≥ 2 compiles to `SetCounter`/`DecAndJnz` (`regexp.rs:765-771`), which the predicate does not exclude, so `(pc,pos)` is not the full state. `/^(?:a|aa){3}$/.test("aaaaaa")` must be true (aa·aa·aa). Path a,a reaches the Split at pos 2 with one iteration left and fails; path aa then reaches it with two left and is pruned, giving false.
- **Inert:** `CheckProgress` is emitted for every unbounded loop over a group, nullable or not (`regexp.rs:829-845`). Excluding it excludes `/(a+)+b/` and `/(a|aa)+b/`, the RFC's own acceptance patterns.
- **Instead:** Make the predicate an allow-list of ops that depend only on `(pc,pos)`. Add a nullability analysis so non-nullable bodies drop the progress ops. Engage memoization only after the plain backtracker has burned some multiple of the input length, which avoids clearing the bitset on every `/g` match. Cut OnePass and Teddy: they have no measured workload, and `regexp.rs` is at 1,494 of 1,500 lines.

### 2. 0019.001 §2.3 — frameless loop calls have no recovery after side effects
- **Issue:** The RFC only covers preheader failure ("return 0 with zero side effects"). `CfgUnboxedLoop` also bails mid-loop to `L_pc_{pc}` in a generic body, which needs a frame. `setHeight` stores `sums[n] = h` before its loop and stores again inside it.
- **Why fundamental:** The cited precedent does not transfer. `direct_num.rs` has no mid-body bailouts by construction and keeps the outer `CallFrame`; it only elides self-recursive frames.
- **Instead:** Restrict to effect-free callees (`findOffset`, `prefixOffset`), where replay is safe. Writers keep the frame unless every guard is proven before the first store, which needs the range analysis §2.2 declines to build.

### 3. 0019.003 — the boot root cause is unmeasured and the numbers contradict it
- **Issue:** The boot metric is wall time around `spawnSync('/usr/bin/time', …)` (`bench/run.mjs:122-130`), so it includes two process spawns.
- **Evidence against the stated causes:**
  - `boot-empty` (8.02 ms) is slower than `boot-512str` (4.27 ms) on the interpreter, which is noise, not VM work.
  - 888 extra 123-byte strings cost 0.14 ms in total, so the slab cannot matter.
  - About 250 `def_prop_attrs` calls are, by my estimate, well under 0.3 ms.
- **Why fundamental:** "≥ 2× faster" is unreachable from in-VM work unless in-process boot is over half of wall time.
- **Instead:** Measure with the existing `--print-boot-ms` and re-base targets on that. Drop §2.2, which adds a new root table and snapshot surface for roughly 0.1 ms. Keep §2.3; it addresses the one real signal (AOT `boot-1400str` +2.85 ms).
- **§2.5:** It chases a 0.9% gap measured with `interpRuns: 1`. That is noise.

### 4. 0019.000 §2.2 and 0019.001 §2.1 — the frontend already has both mechanisms
- **Issue:** The AOT re-derives weaker versions of facts `ibex-compile` knows exactly. A `const` cell is immutable after initialisation whatever the loop does; the RFC's rule needs zero `StoreCell` and only pure leaf calls.
- **What exists:** `loops.rs:241` hoists root `const` bindings into loop preheaders. `expr.rs:16` inlines stable leaf functions, limited to single-return-expression bodies (`facts.rs:148`).
- **Instead:**
  - Extend the inliner to small bodies with early returns. `splitSum` then disappears, and `prefixOffset`/`findOffset` become ordinary TypedArray loops with no raw-worker ABI. The interpreter also loses 458k calls, which makes §2.5 of 0019.003 unnecessary.
  - Hoist `const` cell loads in the frontend, keeping the TDZ check at the use. `m-call0/1/3` then hit the existing `invariant_callee_regs` path.

### 5. 0019.002 — the identity fold targets the benchmark's own guard, and forwarding has a bail-in hole
- **Wrong problem:** `if (o !== last)` exists in `m-alloc-*` only to keep the allocation observable. Folding it is sound but has no value outside those four rows, which have no reference engine in the gap table. Drop the fold and justify allocation-tolerant loops on the real-app corpus.
- **Soundness:** Forwarding is safe today because it clears at every label, and labels are where specialised-loop bailouts land (`loop_cfg.rs:872-879`). Bailouts restore only bytecode-live registers (`loop_emit_cfg.rs:933`). Keeping state across labels lets a forwarded read use a dead temp after a bail-in between the allocation and the read; §2.3 creates exactly those bail-ins.
- **Test gap:** GC-stress bails at `alloc_pc`, before tracking starts, so the listed verification never exercises this.
- **Instead:** Treat every bailout, OSR and handler label as a full forwarding barrier.
