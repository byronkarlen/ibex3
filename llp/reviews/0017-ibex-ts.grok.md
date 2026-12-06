# Panel Review — LLP 0017 (grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -p -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

The direction is right: a sound, annotation-light kernel subset, a pure-Rust checker, unboxed C11, plain JS, and a hard certify gate. As specified, five load-bearing claims do not hold. Any of them will force a redesign after the first real program.

### 1. Mutable identity cannot be one Typed IR lowered three ways

`class`, `T[]`, and `string` have JavaScript `===` and shared mutation. The RFC then puts them in three different heaps: a standalone `ibx_rt` arena, the moving Cheney heap inside `ibex-vm`, and ordinary JS objects. “Unbox once, run one C body, box the result” preserves identity only for a single call that does not let a pointer escape.

That breaks as soon as a `Node` is returned to JS, mutated, and passed back, or as soon as native code holds an interior pointer into a VM object. Cheney moves objects. A safepoint-free C loop that keeps a raw pointer into that heap is use-after-move. Arena reset has the same dangling-pointer failure if the pointer outlives the call. Plain JS adds a third identity domain the checker cannot see once the file is imported by ordinary TS.

**Do this instead.** The certified signature is scalars, flat values, and borrowed views of non-moving memory (`IBSL` slabs, `ArrayBuffer`s, `FrameBuffer`s). Allocation inside a kernel is call-local and must not escape. `--target ibex-aot` is a GC-atomic call: no VM pointers on the C stack, fuel polled only at chunk edges, result is scalars or values. Identity-bearing objects stay on whichever side of the boundary already owns a real heap.

### 2. Recursive `Value<T>` contradicts the unboxed ABI

`Value<T>` is specified as finite, `#[repr(C)]`, register-passed, packable into a contiguous `ValueArray<T>`, and allocation-free. The showcase `Expr` union is recursive through `a` and `b`, so its inline size is infinite. Making the children pointers reintroduces allocation, sharing, and aliasing — the costs `Value` was introduced to remove — and a hidden box will not show up as a copy in the source, which is an `SC6001`-shaped hole.

**Do this instead.** `Value<T>` is flat, non-recursive, and contains no references. Discriminated unions are allowed only when every arm is flat and the size is finite. Trees are an explicit pool: a `Value` node plus an integer index into a `ValueArray`, or an ordinary VM object outside the kernel. Both lower cleanly to C, to JS objects or typed arrays, and to `.ibc`.

### 3. Cross-language mutable slabs are unsound without an owner

Goal 4 requires raw-pointer reads and writes of `IBSL` slabs and `#[repr(C)]` structs. The language surface then makes `SlabView` read-only. Those cannot both be the contract. Unchecked native stores into memory Rust also holds are data-race UB under Rust’s aliasing rules, and a JS `TypedArray` on the same buffer is a third writer. Intra-function `bounds-hoisted` aliasing does not cover the FFI edge. Layout computed again inside `ibex-ts`, instead of taken from `ibex-seam`, will drift in stride and offset.

**Do this instead.** `SlabView` and `BytesView` are read-only borrows. Mutation is a separate exclusive capability (`SlabBuf<T>` / `FrameBuffer`) that Rust grants for a region and takes back before Rust runs again. One writer. Layout comes from `ibex-seam`.

### 4. Bit-identical native == browser JS == `.ibc` is false for the admitted language, and it fights fuel

`f64` `+`, `-`, `*`, `/`, and `sqrt` can match across Clang (`-ffp-contract=off -fno-fast-math`), JS, and `ibex3` on IEEE targets, and the specified `i32`/`u32` wrap rules can too, including `div(x, 0)` and `div(INT32_MIN, -1)`, if C emits helpers rather than naked signed division. `Math.sin` and `Math.cos` cannot. ECMAScript defines them as implementation approximations; Clang libm, V8, and JSC already disagree. A parity gate that includes them will fail on a correct compiler.

Two related contract holes sit in the same claim. JS out-of-bounds reads produce `undefined`, which is not an `i32`; an unboxed array has to trap when the proof does not cover the index. And a `safepoint-free` loop cannot also have `--step-fuel 1` OSR or a mid-loop snapshot. `ibex-aot`’s fuel model has to be chunked, with parity defined at chunk boundaries.

**Do this instead.** The differential oracle is the correctly rounded subset only. Transcendentals are admitted as approximate and excluded from the bit-exact gate. Out-of-bounds is a trap. Fuel is decremented per chunk, not per arithmetic op.

### 5. `tsc --strict` cannot certify the subset that makes codegen legal

The properties native codegen depends on are not TypeScript type-system properties. There is no operator overloading, so a branded `i32` does not survive `a + b`. Arrays are covariant. `===` is legal on every type. `as` is legal. An `ibex-ts.d.ts` prelude can make the file parse in an editor; it cannot reject the programs that box, copy, or break invariance, and it will red-squiggle `i32` arithmetic that Ibex TS must accept. Agents that trust `tsc` will “fix” the wrong compiler. Two authorities will drift, which removes the soundness argument for skipping `tsc`.

**Do this instead.** `ibex3c --ibx` is the only semantic compiler. Bidirectional inference inside an `i32`/`u32` context keeps `a + b` an `i32` without a cast at every operator. Ship the `.d.ts` for navigation, and state that `tsc` does not certify Ibex TS. `--diagnostics-json` is the agent interface.

---

### Forks

**Fork 1 — 1A, 86%.** A pure-Rust checker over Oxc is the option that can be sound, under 2 ms, and small enough to formalize. Explicit parameter and return types, with local bidirectional inference, match how agents already write kernels. 1B is a second frontend you would still have to reject for soundness, and it misses the compile-time budget by orders of magnitude. The real cliff is issue 5, not missing conditional types.

**Fork 2 — 2A, 82%.** Standalone codegen must not link the ES2024 VM or wait on a Cheney/`Gc.lean` change. Memory model: **(i) bump arena plus reset, and only for allocations that do not escape the call.** If a class or array must outlive the call, an arena is the wrong design; use **(iii) a non-moving mark-sweep with an explicit root stack**, not ARC. ARC pays on every store and still needs a cycle collector for the graphs in the RFC. With the kernel shape below, v0 has no general heap at all: `ibx_rt.h` is inline helpers (wrap, div0), and the caller owns every buffer. Mixed mode does not allocate Ibex TS objects in the VM heap; it borrows non-moving slabs for the duration of a GC-atomic call.

**Fork 3 — 3A, 93%.** Exact wrap and IEEE semantics are the parity oracle. Fast-math or C signed-overflow UB would make native runs silently disagree with the browser and with `.ibc`. 3A needs the narrower operator set in issue 4. `Value` versus `class` is ergonomic enough once `Value` is flat and non-recursive: forbid `===` on values, infer `i32` across operators, and keep `i32(x)` for the f64 boundary only.

**Fork 4 — 4A, 80%.** A strict gate is the product. Advisory warnings will not stop an agent from landing a silent deopt. `no-dynamic`, `unboxed`, and `no-copy-upcast` are the right always-on T0 checks. `no-alloc` and `safepoint-free` stay opt-in. `bounds-hoisted` belongs in T0 for loops that index buffers. `vectorizable` does not: a pure-Rust verifier cannot honestly claim LLVM will vectorize, and requiring it will contort code. Add `no-escape` and exclusive-borrow of buffers. Keep Clang remark checks as optional CI evidence, not as part of the 2 ms gate. Point the Lean proof at the native lowering of this IR, not at plain JS, where V8/JSC still insert their own guards.

**Open question 5 — yes, there is a simpler shape, 85%.** v0 is a closed kernel, not a second object language. One source, three emits, no runtime heap: scalars, flat `Value`s, monomorphized functions, loops, `TypedArray`s, and read-only or exclusively borrowed seam views. Certification is the revised T0 set. JS emit is `| 0` / `>>> 0` / `Math.imul` plus direct typed-array loads. `.ibc` is type-stripped execution on the VM you already have. Classes, inheritance, UTF-16 strings, and recursive ADTs stay in ordinary TS on `ibex-vm` until a kernel benchmark shows they are the remaining gap. That still meets valid TS syntax, plain browser JS, Rust-level native code, zero-copy slabs, and a compile-time efficiency proof, and it deletes the second GC.
