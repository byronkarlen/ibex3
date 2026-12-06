# Panel Review — LLP 0017 (neon)

- **Family:** neon
- **Provider / Runtime:** Gemini / Neon (`agy -p --model gemini-4-neon-xhigh --effort xhigh --mode plan --sandbox`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

## Fundamental Issues (Most Serious First)

### 1. The Two-Heap & Fuel/OSR Contradiction Between `--target native` and `--target ibex-aot`

* **The issue:** Fork 2 (Option 2A) claims that one unboxed C11 body (`ibx_raw_fn`) can run both standalone against a tiny `ibx_rt.h` heap (`--target native`) and embedded inside `ibex-vm` (`--target ibex-aot`) with only a "thin entry/exit wrapper", while simultaneously supporting mutable `class`, `T[]`, `string`, exact JS reference identity (`===`), `IBS0` snapshots, and `ibex3`'s deterministic resumable fuel / OSR parity.
* **Why it is fundamental:** That assumption holds *only* for pure scalar/value/buffer kernels, and breaks the moment `.ibx.ts` allocates or shares heap objects (`class`, `T[]`, `string`):
  1. **Two incompatible heaps:** If `ibx_raw_fn` allocates on `ibx_rt.h` while embedded in `ibex-vm`, you end up with two separate memory managers in one process. Passing a mutable `T[]` or `class` across the JS ↔ Ibex TS boundary either copies it (breaking `===` identity and O(1) interop) or creates cross-heap references that neither GC can cycle-collect and that `IBS0` snapshots cannot serialize. Conversely, if `--target ibex-aot` allocates on `ibex-heap` (a moving Cheney GC), every pointer live across an allocation requires shadow-rooting and post-safepoint reload — so it is no longer the same C11 codegen as `ibx_rt.h`.
  2. **Resumable `--step-fuel 1` OSR vs. unboxed C11:** Untyped `ibex-aot` achieves `--step-fuel 1` OSR parity because its frames map directly to `.ibc` bytecode PCs and VM register slots. Unboxed, monomorphized, SROA'd C11 from `TypedIR` has no 1:1 mapping to `.ibc` frames and cannot suspend/OSR mid-loop into the interpreter. Moreover, putting a deterministic fuel check inside an inner loop directly prevents LLVM from auto-vectorizing it.
* **What I would do instead:** Enforce strict **`LLP 0007` `ibex-seam` boundary isolation** for *both* Rust and `ibex-vm`. Keep `ibx_rt`'s heap strictly private and per-instance (`OpaqueHandle`), and permit **only** `ibex-seam` types across the native boundary: scalars, POD `Value<T>`, `TypedArray`/`FrameBuffer`, `SlabView<T>`, `BytesView`, and `OpaqueHandle`s (never raw mutable JS `Object`/`Array` references). Drop `--step-fuel 1` OSR parity for native `.ibx.ts` in favor of **strip-mined, chunked aborting fuel** (outer-loop fuel check wrapping a vectorizable inner chunk), reserving `.ibc` for resumable/snapshotable execution.

---

### 2. The `tsc --strict` / Type-Erasure / `--target ibc` Contradiction on `i32` and `u32`

* **The issue:** The RFC simultaneously promises (a) 100% valid `tsc --strict` checking via `ibex-ts.d.ts`, (b) type-directed 32-bit wrapping arithmetic for `i32`/`u32` (`+`, `-`, `*`, truncating `/`), and (c) compiling `.ibx.ts` directly through `ibex-compile` (which erases TS types) for `--target ibc` with bit-identical semantics across all three targets.
* **Why it is fundamental:** These three requirements are mutually inconsistent:
  1. **Branded `i32`/`u32` fails `tsc --strict`:** If `ibex-ts.d.ts` brands `i32` (`number & { readonly __i32: never }`), `tsc --strict` rejects every numeric literal (`let i: i32 = 0`) and every arithmetic expression (`a + b` widens to `number` in TS), forcing ugly casts everywhere and destroying ergonomics.
  2. **Unbranded `type i32 = number` breaks type erasure (`--target ibc`):** If `i32` is an unbranded alias, `ibex-compile` (as well as `tsc`, `esbuild`, Bun, and Node type-stripping) erases it to IEEE-754 `f64` — so `3 / 2` silently becomes `1.5` instead of `1`, `2147483647 + 1` becomes `2147483648` instead of `-2147483648`, and `SlabView<T>`/`ValueArray<T>` lowerings vanish. Bit-identical `native == js == ibc` fails immediately.
  3. **Silent operator redefinition hurts AI agents:** Humans and LLMs have strong TypeScript priors that `/` is floating-point division; silently making `a / b` truncate when `a, b: i32` is a classic AssemblyScript footgun.
* **What I would do instead:**
  1. **Eliminate direct `.ibx.ts → ibex-compile`:** Define `--target ibc` as **`TypedIR → --target js → ibex-compile`**. This deletes an entire 4th backend and guarantees `--target js` and `--target ibc` are bit-identical by construction (including `| 0`, `Math.imul`, and `SlabView` `TypedArray` loads).
  2. Be explicit that `.ibx.ts` is **syntactically valid TS (`type i32 = number` in `ibex-ts.d.ts`), not semantically type-erasable TS** — it must always be compiled through `ibex3c --ibx`.
  3. **Reject bare `a / b` on `i32`/`u32`** in `ibex-ts`, requiring explicit `idiv(a, b)` / `udiv(a, b)` (or `(a / b) | 0`) vs. `f64(a) / f64(b)` so `/` never silently changes meaning.

---

### 3. `Value<T>` Conflates Acyclic POD Structs with Recursive & GC-Referencing Types

* **The issue:** The RFC specifies `Value<T>` as stack/register-allocated, packable inline into contiguous `ValueArray<T>`, and `#[repr(C)]`-compatible with Rust — yet its own Language Surface defines a **recursive** `Value<T>` discriminated union (`Expr` containing `readonly a: Expr; readonly b: Expr`) and does not forbid GC-managed fields (`string`, `T[]`, `class`) inside `Value<T>`.
* **Why it is fundamental:** A recursive by-value struct has infinite size (`sizeof(Expr) == ∞`) and cannot compile in C11 without hidden heap/arena indirection — breaking stack allocation, `no-alloc`, inline `ValueArray<T>`, and `#[repr(C)]`. Likewise, allowing GC pointers inside `Value<T>` invalidates `#[repr(C)]` Rust FFI and forces the GC to trace inside `ValueArray<T>` and stack value structs.
* **What I would do instead:** Make **`Value<T>` strictly acyclic and POD/blittable** (scalars and nested `Value<U>` only — zero self-recursion, zero GC references). That makes `#[repr(C)]`, zero-GC-scanned `ValueArray<T>`, `SlabView<T>`, and scalar replacement sound by construction. Model recursive ADTs (`Expr`) and GC-referencing records either as heap-allocated tagged `class`/union nodes on `ibx_rt`'s GC heap or via explicit integer indices (`u32`) into a `ValueArray<Node>` arena.

---

### 4. `--certify` Certifies Type-System Tautologies While Missing Real Static-AOT Cliffs

* **The issue:** Three of Fork 4's five `T0` properties (`no-dynamic`, `unboxed`, `no-copy-upcast`) are already guaranteed merely by passing `.ibx.ts` type checking (since the language bans `any`, dynamic access, and structural copies). Meanwhile, `bounds-hoisted` checks loop structure in the frontend and relies on Clang optimization remarks (`--verify-opt`) to confirm LLVM actually hoisted bounds checks and vectorized — while omitting the actual silent performance cliffs of statically typed C11 AOT: C pointer aliasing blocking SIMD (`out[i] = a[i] + b[i]`), virtual/indirect calls from inheritance or un-inlined callbacks, and VM boundary calls inside loops.
* **Why it is fundamental:** Checking a loop pattern in the frontend while still emitting per-iteration bounds checks into C11 is **not a compile-time proof** — aliasing or `-O1` builds can leave bounds checks in the hot loop, and Clang YAML remarks are notoriously unstable across compiler versions and arm64/x86_64 targets. Certifying tautologies creates false confidence while letting pointer aliasing or indirect dispatch degrade "certified `T0`" loops by 5×–10×.
* **What I would do instead:** Replace the five properties with **non-tautological, codegen-enforced guarantees**:
  1. `no-alloc` — zero allocations *and* the emitter literally elides GC shadow-stack/safepoint instructions in C11.
  2. `bounds-eliminated` — `ibex-ts` proves loop-invariant length and `0 <= i < len` and **directly emits a single pre-loop guard + unchecked raw pointer indexing** in C11 (guaranteed even at `-O1`, and directly provable in Lean 4).
  3. `no-indirect-call` — zero vtable, function-pointer, or un-inlined closure calls in the loop.
  4. `disjoint-buffers` — proven non-aliasing or emitted runtime overlap guard + `__restrict__` fast path so Clang can auto-vectorize reliably.
  5. `no-vm-boundary` — zero calls crossing back to untyped `ibex-vm` inside the loop.
  Keep Clang `-fsave-optimization-record` strictly as an optional benchmark diagnostic, never a CI certification gate.

---

### 5. Severe v0.1 Scope Inflation Relative to `ibex3`'s Budget (A Materially Simpler Architecture Exists)

* **The issue:** Phase 1 bundles together: a custom Rust TS checker with constrained structural generics (`<T extends { readonly x: f64 }>`), control-flow narrowing, class inheritance, and multi-module resolution; an SSA Typed IR with SROA, escape analysis, callback fusion (`.map`/`.filter`/`.reduce`), devirtualization, and loop/alias analysis; a new C11 GC runtime; and four targets (`native`, `ibex-aot`, `js`, `ibc`) sitting beside the existing untyped `ibex-aot`.
* **Why it is fundamental:** Constrained structural generics (`<T extends {...}>`) pull the pure-Rust checker halfway toward re-implementing `tsc`'s structural subtype solver; class inheritance drags in vtables, variance, and devirtualization; callback fusion complicates IR lowering and loop certification; and a dedicated `.ibc` emitter duplicates `--target js`. Under `rules/RULES.md` (1,500 lines/file cap, 60s gate), this inflates the compiler by ~4–5× without being necessary for any of the four core goals, delaying delivery and making Lean 4 formalization far harder.
* **What I would do instead:** Cut v0.1 to a **two-emitter, strictly nominal, seam-isolated core**:
  * **Two codegens instead of four:** `TypedIR → C11` (serving both `--target native` and seam-isolated `--target ibex-aot`) and `TypedIR → Plain JS` (with `--target ibc` = `--target js → ibex-compile`).
  * **Strictly nominal v0.1 types:** Closed `final` classes only (no inheritance/vtables — use discriminated unions for polymorphism), unconstrained parametric generics only (`ValueArray<T>`, `SlabView<T>`, simple `fn<T>` — defer `<T extends {...}>`), and defer `.map`/`.filter`/`.reduce` callback fusion to v0.2 (explicit `for` loops are clearer for AI agents and for `bounds-eliminated` proofs).

---

## Explicit Answers to Architectural Forks & Open Question 5

* **Fork 1 (Frontend): Choose Option 1A (Pure-Rust Oxc subset checker) — Confidence: 90%**
  * Shelling out to `tsc`/`tsgo` breaks the sub-millisecond compile loop and self-contained Rust toolchain while still forcing you to write a soundness/rejection pass anyway. Option 1A is decisively better **provided** you keep the type system strictly nominal (no constrained structural generics or TS utility-type machinery) and stop claiming `tsc` enforces Ibex TS's scalar/value rules.

* **Fork 2 (Native Runtime & Memory Model): Choose Option 2A (with strict `ibex-seam` boundary isolation) + Memory Model (iii) — Confidence: 85% (Option 2A + seam isolation), 80% (memory model)**
  * Option 2B drags a ~1.5 MiB ES2024 VM and Cheney moving-GC barriers into standalone native/Rust-FFI code, defeating a primary goal. Option 2A is the right split **only if** you abandon raw mutable JS-object sharing across `ibex-vm` ↔ `ibx_rt` and route all cross-boundary calls through `LLP 0007` `ibex-seam` (`TypedSlab`, `FrameBuffer`, `SharedBytes`, POD `Value<T>`, `OpaqueHandle`).
  * **Standalone memory model choice:** **(iii) Tiny non-moving precise mark-sweep GC with an explicit C shadow-root stack (completely elided in `no-alloc` functions), plus optional per-call bump-arena reset for stateless Rust/turn kernels.** Pure bump arenas leak in general stateful/looping programs; ARC + cycle collection adds refcount traffic on every graph read/write and non-trivial cycle-collector bugs/bloat. Non-moving mark-sweep is ~500–800 LOC of C11, handles cyclic graphs cleanly, requires zero write barriers or pointer relocations, and imposes **zero** overhead inside `no-alloc`-certified `T0` loops.

* **Fork 3 (Cross-Target Numeric & Value Semantics): Choose Option 3A (Bit-identical semantics, with amendments) — Confidence: 95%**
  * Option 3B (C signed-overflow UB / fast-math) destroys differential testing (`native == js == ibc`), silent-diverges from browsers, and breaks formal verification. Choose 3A, amended to: (1) route `--target ibc` through `--target js → ibex-compile`, (2) forbid bare `i32 / i32` in favor of explicit `idiv`/`udiv`, and (3) keep `Value<T>` strictly acyclic POD.

* **Fork 4 (Compile-Time Efficiency Certification): Choose Option 4A (Strict `--certify` gate, redesigned) — Confidence: 90%**
  * Advisory warnings (4B) fail the core goal of statically certifying performance for humans and coding agents. Choose 4A, but replace tautological properties with codegen-enforced ones (`no-alloc`, `bounds-eliminated`, `no-indirect-call`, `disjoint-buffers`, `no-vm-boundary`), and demote Clang `-fsave-optimization-record` to an optional benchmark diagnostic rather than a hard gate.

* **Open Question 5 (Materially Simpler Shape): Yes — Confidence: 88%**
  * The materially simpler shape that still achieves all four goals is: **(1) strictly nominal pure-Rust checker over Oxc** (POD-only `Value<T>`, final classes, discriminated unions, `SlabView<T>`/`BytesView`, unconstrained generics, explicit loops), **(2) a single `ibex-seam`-isolated C11 backend** with non-moving mark-sweep `ibx_rt` (elided in `no-alloc` `T0` code) shared verbatim by `--target native` and `--target ibex-aot`, **(3) one plain-JS emitter** that also powers `--target ibc` via `ibex-compile`, and **(4) codegen-enforced `--certify` checks** where the compiler itself eliminates bounds checks and GC safepoints rather than delegating proof to Clang.
