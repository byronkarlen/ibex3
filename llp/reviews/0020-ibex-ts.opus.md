# Panel Review — LLP 0020 (opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

# Panel review: LLP 0020 (Ibex TS)

I found three fundamental issues. They come from one root problem. The RFC invents a new semantics and then implements it in each backend. It could instead define Ibex TS as a checked subset of TypeScript whose meaning is exactly what its type-erased JS does.

## Fundamental issues

### 1. Ibex TS changes what its TypeScript means; the erased JS should define the semantics

**Issue.**
- **`i32` arithmetic.** Fork 3A lowers `i32` `a + b` to `(a + b) | 0`. Read as plain TypeScript, `i32` is a type alias that disappears, so `a + b` is ordinary double addition with no wrapping. The same `.ibx.ts` file therefore gives different results under Node/Bun type-stripping, `tsx`, an IDE run, or standard `ibex-compile` on the source. If `--target ibc` goes through the Typed IR instead, it is a separate lowering of a new dialect. Either way, the source does not mean what it says as TS.
- **Array indexing.** Under `--strict`, `a[i]: T`. In JS, an out-of-bounds read returns `undefined`, and an out-of-bounds write grows the array or leaves holes. A native `double*` can represent neither. The RFC never says what native does in these cases. `bounds-hoisted` implies that bounds checks exist, but not what happens when one fails, and `throw` isn't admitted.
- **Result.** "100% valid TS" holds only for syntax. `tsc --strict` checks nothing meaningful about the numeric types. "Bit-identical" only holds if every backend reimplements the new dialect.

**Why it's fundamental.** This one choice decides three things:
- whether you need three code generators or one;
- whether the existing Lean `.ibc` oracle is already the spec;
- whether agents' TS habits help them or trap them.

**What I'd do instead.** Adopt one rule: *an accepted program means exactly what its type-erased JS means, and native code is a refinement that checker proofs allow.*
- **Integers:** use the asm.js "intish" rule. `i32`/`u32` arithmetic that isn't proven in range must be coerced explicitly in the source (`|0`, `>>>0`, `Math.imul`). Simple range analysis keeps common loops annotation-free: `for (let i = 0; i < a.length; i++)` needs nothing.
- **Index reads:** type them `T | undefined` unless proven in bounds. This is `noUncheckedIndexedAccess`, which tsc already implements, so tsc agrees with the checker.
- **Index writes:** allow them only when proven in bounds, or through `push`.

What this buys:
- `--target js` becomes type erasure plus a small rewrite for seam views.
- `--target ibc` is the existing `ibex-compile`, unchanged.
- The existing Lean oracle already gives every Ibex TS program its formal semantics.
- `bounds-hoisted` becomes *bounds-proven*: no checks are emitted, so there is no failure behavior to define.
- Testing correctness means comparing native output with `ibex-vm` on the same file.

### 2. Mixed mode (`--target ibex-aot`) carries the design but is unspecified, and "same C11 body plus a thin wrapper" fails in two ways

**Heap ownership.** Mutable `class` instances and `T[]` that cross between Ibex TS and dynamic JS need two heaps to agree on identity and mutation.
- The Cheney GC doesn't trace `ibx_rt` objects, and IBS0 snapshots don't capture them.
- In the other direction, "validate and unbox once" costs O(graph) and goes stale as soon as dynamic code writes a string into an `f64` field.
- The only correct options are copying, which breaks identity (the SC6001 bug the RFC says it avoids), or one shared heap (2B).

**Fuel and snapshots.** Today's ibex-aot has exact fuel and OSR (on-stack replacement) parity because its C is *derived from the `.ibc`*. Typed IR → C has no op-for-op mapping to `.ibc` frames or heap layouts (`ValueArray`, unboxed fields). As a result:
- A native kernel can't exit to the interpreter when fuel runs out.
- It can't be captured in IBS0.
- It uses fuel at a different rate than the `.ibc` OTA fallback, so the same turn could fit its budget on one device and not on another.

That last point breaks ibex3's headline determinism property.

**What I'd do instead.** Define v0.1 mixed mode as **atomic leaf calls across a seam-typed boundary**:
- **Allowed across the boundary:** scalars, `Value<T>` (copied), `TypedArray`/`SlabView`/`BytesView`/`FrameBuffer` (zero-copy, since both sides already understand them), and strings (copied).
- **Not allowed:** mutable Ibex TS objects escaping, or callbacks into dynamic JS. The Ibex TS heap is therefore empty on return.
- **Fuel:** charged at source-level points (loop back-edges and calls), both by native code and by the interpreter through a per-function flag on functions that came from Ibex TS.
- **Snapshots:** taken only at call boundaries.
- **Mid-kernel suspension:** add it to NOT-DOING. If it's ever needed, 2B's typed cells are the way to get it.

This keeps all of 2A's standalone wins and makes "native == `.ibc`" true for fuel as well as output.

### 3. The certification contract repeats the type system and has an escape hatch that undoes soundness

**Issue.**
- In a sound, closed subset, `no-dynamic`, `unboxed`, and `no-copy-upcast` follow from type checking. Every accepted function already has them, so T0/T1/T2 mostly relabels typing results.
- T2 plus `// @ibx:allow` brings dynamic code back into `.ibx.ts`. That code can't run under `--target native` without the full ES2024 VM, and it breaks the bit-identical guarantee. It will also become the default way agents silence a hard diagnostic.
- `vectorizable`, and bounds-check removal left to LLVM, are decided by Clang. A 2 ms frontend pass can't prove them.

**What I'd do instead.**
- **No T2 inside `.ibx.ts`.** Dynamic code goes in ordinary `.ts` files that import `.ibx.ts`. The module boundary, which is the seam boundary from issue 2, is the escape hatch.
- **Certify only what the frontend controls and typing doesn't already imply**, as opt-in assertions that fail compilation where they're written:
  - `no-alloc` (which gives safepoint-free for free with the collector in Fork 2);
  - `bounds-proven`;
  - **`no-indirect-call`** (virtual dispatch on non-final classes, closures) — missing today;
  - **a code-size limit on monomorphization** — also missing.

  These last two are the remaining hidden slow paths in a typed subset.
- **Clang optimization-remark checks:** keep them as non-blocking benchmark CI. Also say explicitly that nothing about JS-target speed can be certified, because V8/JSC decide it.

## Fork answers

**Fork 1: choose 1A (85%).** tsc can't be the checker you need, because Ibex TS's sound type system is different from tsc's. So 1B still requires writing a second checker, plus an external runtime dependency.

The ergonomics cliff to catch now is that **a clean IDE doesn't mean the Ibex TS checker accepts the code**. With scalar types as aliases and the full `lib.d.ts`, tsc accepts code Ibex TS rejects and autocompletes APIs it doesn't support.
- Give `*.ibx.ts` its own tsconfig with `noLib` and a library declaring only what Ibex TS supports.
- Surface Ibex TS diagnostics in the editor through an LSP or tsserver plugin.

Two related fixes:
- TS idiom centers on `undefined` (`?:`, `?.`, `??`, `.find`, `Map.get`, and unproven indexing under issue 1). Make `T | undefined` the standard optional type, not `T | null`.
- Admit `throw` as an abort that can't be caught inside Ibex TS and is reported at the boundary. Agents write it reflexively.

**Fork 2: choose 2A, amended as in issue 2 (75%).** 2B pulls the whole VM into standalone binaries and forces GC changes before the first prototype runs. 2A's problems go away by narrowing the boundary rather than unifying the heaps.

**Standalone memory model: a variant of (iii) (60%).**
- **Design:** a non-moving mark-sweep allocator with size classes, precise heap layouts, and a conservative, interior-pointer-aware scan of the C stack and registers. Collection runs only at allocation sites.
- **Mutator cost:** no reference-count updates, no write barriers, and no shadow-stack spills. So `no-alloc` implies `safepoint-free` automatically.
- **Determinism:** collection timing can't be observed, because Ibex TS has no `WeakRef` or finalizers.
- **Embedded mode:** for leaf calls in a module with no heap-typed globals, collection reduces to resetting the heap on return. That is arena behavior, and it is sound here because the boundary guarantees nothing escapes.

Why not the alternatives:
- **Arena only:** unsound without region typing, which is a non-goal, and memory grows without bound in long loops.
- **ARC plus cycle collector:** reference-count traffic on every store is exactly the hidden cost certification should rule out, and the cycle collector is the most complex option.

Also, the RFC's own `Expr` is a recursive `Value`, which would have infinite size. "`Value<T>` is stack/register/`repr(C)`" holds only for non-recursive values. The compiler must box recursive variants automatically. They are immutable and acyclic, so either collector handles them easily.

**Fork 3: choose 3A (90%); reject 3B.** Two amendments:
- **Exactness should come from erasure-exact source** (issue 1), not from wrapping the compiler inserts.
- **Transcendental math can't be bit-identical.** ECMA-262 lets engines approximate `Math.sin`/`cos`/`pow`/`exp`/`log`. V8 (an fdlibm port), JSC, and platform math libraries don't agree to the last bit, so "native == Node == Bun" can't hold for these functions. Ship one fdlibm in both native and `ibex-vm`, and state the JS-target guarantee as "exact, except for engine-approximated `Math` functions."

On Open Question 3:
- `|0` is fine. Range analysis removes it from index and loop arithmetic, and agents know the asm.js idiom.
- Prefer `x | 0` as the canonical spelling over `i32(x)`, which would need a runtime function once types are erased.
- `Value<T>` without `===` is fine.

**Fork 4: choose 4A, restructured as in issue 3 (70%); reject 4B.** Re-scope the Lean work in Phase 3. If issue 1 is adopted, the existing `.ibc` oracle already defines the semantics. What's left to prove is type soundness, not a new formal model of the Typed IR.

## Open Question 5: is there a simpler shape?

**Yes: a checked-erasure language with one new native backend (70%).**
1. The `ibex-ts` checker over Oxc is the authority. It enforces the erasure-exact subset and the certification assertions.
2. `--target js` is type erasure plus a seam-view rewrite.
3. `--target ibc` is the existing `ibex-compile`, plus the source-point fuel flag.
4. The only new code generator is Typed IR → C11 with a small runtime. It produces standalone binaries and atomic leaf calls inside `ibex-vm`.
5. Correctness is checked by comparing native output with `ibex-vm` and the Lean oracle.

**Change the order of work.** The agent-ergonomics trial needs only the checker, because erased output already runs on `ibex-vm` and Node. Run it before building any C backend. It's the cheapest test of the core bet, and the RFC currently schedules it after everything else is built.

**Process gap.** The RFC doesn't engage `rules/NOT-DOING.md`. Under the repo rules, adding a language and a native runtime must name what it unblocks and what comes off the list. I couldn't check that file's contents under the no-tools constraint.
