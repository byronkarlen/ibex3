# Panel Review — LLP 0020 (fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model claude-fable-5-1 --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

Reviewing from the RFC text alone, no tools, as a blind panelist.

**Verdict first.** The core bet is right. Without a JIT, static types are the only route to unboxed code on iOS, and a sound TypeScript subset with a certifier is the right vehicle. The RFC's problem is internal consistency: several headline claims cannot all be true at once, and the first issue below must be decided before any code is written.

## Fundamental issues

**1. The meaning of `i32` in source is undecided, and each answer breaks a headline claim.**
Fork 3 says the JS backend emits the `| 0` and `Math.imul` coercions, which implies the source does not contain them. Open Question 3 says authors write them. Those are two different languages. If wrapping is implicit from types, the same file run through type-erasing ibex-compile does f64 arithmetic where native wraps. The `.ibc` target is then not bit-identical, and the file means something different under tsc and Node than it does natively. Under tsc, a branded `i32` rejects plain `a + b` and forces wrappers everywhere, while an aliased `i32` makes tsc check nothing that matters. If wrapping is explicit, every target agrees by construction. JS emit becomes type-stripping, the ibc target becomes plain ibex-compile, and the checker verifies coercions instead of inserting them. This is asm.js, the closest prior art, which the RFC never names. asm.js failed for human authors but validated in linear time and compiled ahead of time. Agents tolerate coercion discipline, and TS annotations on top are the right ergonomic upgrade.
*Do instead:* explicit coercions in source, verified by the checker. Demote tsc to an editor affordance. The Rust checker is the only soundness oracle.

**2. Mixed-mode `--target ibex-aot` is the hard target, and the RFC specifies it as a thin wrapper.**
Two sub-problems. First, reference types across the boundary. A class instance living in ibex-heap has NaN-boxed slots. "One Typed IR, two backends" means a field read lowers to a direct offset in standalone mode but to an unbox in VM mode, which is exactly the boxing the certificate forbids. The alternatives are copy-in/copy-out, which breaks identity and mutation for shared objects, or a typed cell kind in ibex-heap, which is Option 2B's cost that 2A claims to avoid. Second, fuel and snapshots. The existing AOT parity works because emitted C mirrors bytecode op boundaries. Typed IR has no op-for-op correspondence with the type-erased bytecode, so an unboxed loop cannot be charged or resumed the way the interpreter would. Kernels must be either fuel-atomic with a static cost or resumable only at loop headers, and each choice changes what a mid-kernel snapshot means.
*Do instead:* in v0.1 the boundary admits scalars, `Value<T>` by copy, TypedArrays and slab or bytes views by shared buffer, and opaque handles. Classes and mutable arrays do not cross. Decide the fuel policy in the RFC, not during implementation.

**3. The standalone `ibx_rt.h` runtime is a second JavaScript runtime and the wrong deliverable.**
It must implement UTF-16 strings, shortest-round-trip number formatting, console formatting, array growth, and a collector, all with semantic parity to ibex3 that then needs its own differential suite. The 10 to 40 KiB estimate is not credible once number-to-string and string operations are correct. The user's stated goal is Rust-speed compute plus zero-copy slab sharing, and that needs neither strings nor a heap.
*Do instead:* define a kernel profile. A kernel's transitive closure touches only scalars, POD values, TypedArrays, slab views, and caller-provided fixed storage. Kernel C needs zero runtime, is C-ABI by construction, compiles into a Rust crate through `cc`, and is the only code for which the Rust-speed claims actually hold. Defer full standalone with heap and strings. If it ever ships, link the existing AOT runtime rather than writing a third.

**4. `Value<T>` is two incompatible things.**
The RFC's own `Expr` example is a recursive value type. A register-passable, repr(C), slab-packable POD cannot contain itself. Recursive positions must become pointers, which brings allocation, aliasing, and lifetime back and fails `no-alloc` on construction.
*Do instead:* `Value<T>` is POD. Fields are scalars or other POD values, never recursive, never references. Recursive algebraic data types are closed immutable classes: heap-allocated, reference-typed, discriminant-tagged, switch-lowered. Both are valid TypeScript, and only POD maps to slab rows, which cleans up the seam story too.

**5. The certificate mixes what the frontend decides with what LLVM decides.**
`no-dynamic`, `unboxed`, `no-copy-upcast`, and `no-alloc` are facts about the Typed IR and are sound to certify. `bounds-hoisted` and `vectorizable` are LLVM outcomes. The frontend can prove preconditions only. Leaning on Clang remark parsing makes T0 either unsound or Clang-version-flaky, and the user asked for a guarantee, not a hint.
*Do instead:* the frontend performs the hoist itself and emits the hoisted form in C11 with restrict-qualified pointers and loop pragmas, so the certificate describes emitted code. Drop `vectorizable` from the certificate. Keep remark parsing as an advisory CI check.

## Fork answers

- **Fork 1: 1A, 90%.** The subset is small enough that a sound checker is a few thousand lines, and tsc's inferred types could not be lowered anyway. One amendment: tsc is not a validator of Ibex TS semantics, only an editor affordance, per issue 1.
- **Fork 2: 2A over 2B, 75%,** but modified per issues 2 and 3. The kernel profile has no heap. Mixed mode uses the host heap and restricts what crosses. If a standalone heap is ever built, choose arena with deterministic reset, about 70%. ibex3's turn-bounded execution and memcpy-able snapshots both favor arenas. Reference counting with a cycle collector is scriptc solving a problem ibex3 does not have.
- **Fork 3: 3A, 95%,** with two corrections. Wrapping is explicit in source. Bit-identity is scoped to IEEE-exact operations: add, subtract, multiply, divide, sqrt, floor, ceil, abs, min, max, imul, clz32. Sine and cosine are not bit-identical across V8, JSC, Apple libm, glibc, and Rust std. Exclude them from certified kernels, or ship one fdlibm in both native runtimes and document the JS target as one-ulp rather than certified.
- **Fork 4: 4A, 80%,** narrowed per issue 5. For the Lean phase, prove Typed IR type safety and the boundary validation theorem. Skip safepoint-elision proofs until mixed mode has a decided heap model.
- **Open Question 5: yes, a simpler shape exists, 85%.** Checker plus Typed IR plus two emitters: type-strip JS and kernel-profile C11, with the C callable from Rust and from ibex-aot using typed-array and slab arguments. That delivers all four user goals. Classes, strings, standalone binaries, garbage collection, and the eight-system benchmark ledger are later phases.
