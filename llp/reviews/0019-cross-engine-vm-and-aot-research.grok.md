# Panel Review: LLP 0019 & 0019.000–0019.004 — Grok

- **Documents:** `llp/0019-cross-engine-vm-and-aot-research.research.md`, `llp/0019.000`–`0019.004` (Pass 1 Draft)
- **Reviewer:** Seat 5 (Weight 5) — Grok (`grok -p ... -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

I'll read the six LLP documents and check the VM and AOT code they depend on, then report only fundamental issues.The designs hinge on a few invariants in the VM and AOT. I'll check those against the code before judging them.**0019.000 is READY.** The research note has no separate defect beyond the regexp claim judged in 0019.004. The other four RFCs each have a load-bearing hole.

## 1. 0019.004 — `(pc, pos)` memoization is not exact on this bytecode

`BitState` prunes a `Split` once `(memo_id, pos)` has been seen. In `regexp.rs` the backtracker state that actually changes control is `scratch.prog`, saved and restored on every `Split` (`regexp_exec.rs`). Bounded repeats compile to `SetCounter` / `DecAndJnz` / `JZero`, and nullable `*` / `+` compile to `MarkProgress` / `CheckProgress`. None of those are `Op::EmptyCheck`, `Op::BackRef`, `Op::Lookahead`, or `Op::Lookbehind`. Those names are not in the opcode enum, so the written `bitstate_safe` predicate does not describe this engine.

Concrete miss: `/^(?:a|aa){3}$/` on `"aaaaaa"`. That pattern has no backref, lookaround, or progress check (`min == max == 3` emits only `SetCounter` + `DecAndJnz`). Leftmost-first takes `a`+`a`, reaches the loop-head `Split` at index 2 with one repetition left, and fails. Backtracking then takes a leading `aa` and reaches that same `Split` at index 2 with two repetitions left, which matches. A visited bit keyed only by `(pc, pos)` prunes the match.

The acceptance pattern `/(a+)+b/` is the other horn of the same bug: `+` always emits `CheckProgress`, which the RFC itself says cannot be keyed by `(pc, pos)`.

Keep the budgeted backtracker as the reference. Prune with a visited bit only when the key includes every live `scratch.prog` slot (counters and progress), and only on programs with no `Backref` and no `Lookaround`. That covers `/(a+)+b/` without treating a failed visit at one counter as failure at another.

## 2. 0019.003 §2.1 — direct `transition_add` on the cells boot actually defines

`def_prop_attrs` is how constructors get `.prototype`. `object_ctor` is a `NativeFnCell` (`intrinsics.rs`), and `header.extra` on that cell is the builtin id, not a shape. `builtin_define_property` and the existing `put_own_prop_with_attrs` send `NativeFn`, `Closure`, and `Array` through an aux props object. The RFC's algorithm instead calls `transition_add` on the target and falls back to `define_own_property` only when the key exists or the object is already a dictionary.

Doing that to `Object` overwrites the builtin id and stores `.prototype` at offset 16, which is `bound_cap` / `props`, not an inline slot. The same call sites cover the other constructors. The realm would boot with the wrong `Object.prototype` chain.

Call the existing `put_own_prop_with_attrs` for every bootstrap define, including symbol keys via `to_property_key_atom`. Keep `builtin_define_property` for any target whose kind is not a plain `Object`.

## 3. 0019.001 §2.3 — a loop-bearing direct call cannot fail safely

`{prefix}_fn_{id}` takes a `CallFrame *` and bails by spilling `fp->regs` (`emit.rs`: `paused_regs`, `DISPATCH_BUDGET`, `L_pc_*`). §2.3 replaces that with `{prefix}_direct_fn_{id}(vm, cage, a0..a3, out_ret)` and, on failure, returns 0 so the caller runs the whole function again through a normal frame.

`VM_FLAG_FAST_DIRECT_OK` only means unlimited fuel, no deadline, no interrupt, and no profiler (`lockdown.rs`). It does not mean the body cannot bail. `setHeight` writes the `Float64Array` inside the loop; a later out-of-bounds or guard failure has already stored. Re-entering at the first instruction applies those stores twice. There is no frame to resume at the failing `pc`.

§2.1 is the right fix for the 458k `splitSum` calls: the raw leaf is inlined into a caller that already has a frame, and a 0 return bails at the call `pc` before the caller commits. Leave `setHeight` / `prefixOffset` / `findOffset` on the normal frame. If a light entry is still worth it, the helper should be the real function body, and the first failing guard should allocate a frame, spill the registers already updated, and resume at that `pc`.

## 4. 0019.002 — unboxed `i` and `NewClosure1` do not implement `for (let)`

`for (let i ...)` with `() => i & 1` is a per-iteration cell. `clone_loop_cells` (`loops.rs`) does `LoadCell` + `NewCell` at the start of each iteration, and the `i++` update `StoreCell`s that same cell. The arrow is a `fast_leaf` that `GetUpval`s `cl_off` and `LoadCell`s (`fast_leaf.rs`). `NewClosure1` stores that cell (`emit.rs`).

§2.3 unboxes `i` into `_di`, allocates a closure, and calls the leaf. It never mentions `NewCell` or `StoreCell`. A closure kept in `last`, or called after the increment, then observes the pre-increment value. The microbenchmark hides this because `c()` runs before `i++`. The parity requirement in §3 is the case that breaks.

Count the per-iteration `NewCell` as one of the two nursery allocations. On `i++`, update `_di` and `StoreCell` the iteration cell together. Invoke the leaf with that closure's `cl_off`.

The nursery test is also the wrong predicate. `Heap::try_alloc_nursery` refuses the bump when `charged_bytes + size > max_heap_bytes` even though `nursery_ptr + size <= nursery_end`. A loop that only checks `nursery_end` and `gc_stress` keeps allocating past the heap cap, so the `max_heap_bytes` OOM parity in §3 does not hold. Bail on the full `try_alloc_nursery` condition before any bump.

## 5. 0019.004 §2.3 — `OnePass` is checked for bytes `0..128` on a UTF-16 engine

`Lit` and `Class` match `u16` code units (`regexp.rs`). `IsOnePass` as written proves "at most one next state" only for bytes `0..128`. A pattern such as `/^(\u00A0)|([\u0080-\u00FF])/` is deterministic on ASCII and ambiguous at U+00A0, so the leftmost alternative's captures are not what a byte-128 automaton will record.

Prove the one-next-state property for every code unit the pattern can see, including one residual class for every non-Latin-1 unit. If that residual is ambiguous, stay on the backtracker.

§2.1–2.2 of 0019.001, the JSON and module-string sections of 0019.003, and the Teddy prefilter (case-sensitive ASCII, `hi == 0` on UTF-16) do not have this class of problem.
