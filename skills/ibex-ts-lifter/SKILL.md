---
name: ibex-ts-lifter
description: Lift hot TypeScript kernels into statically verified, zero-GC `.ibx.ts` modules using `ibex3c --ibx` (`--verify`, `--explain`, `--facts-at`, `--spec-lock`, `--falsify`, `--spec-strength`) and differential testing across native C11, WebAssembly, JS, and Stock Node.
---

# ibex-ts-lifter

Use this skill when lifting compute-, memory-, DSP-, or simulation-heavy TypeScript code into certified Ibex TS (`*.ibx.ts`) kernels without breaking Stock-Node executability or weakening specifications.

## 1. Decide What to Lift

Lift pure compute loops, parsers, codecs, search/ranking scorers, SIMD/DSP pipelines, physics/simulation steps, and compact binary/AoS walkers. Keep I/O, network, DOM, dynamic JSON graphs, and irregular heap object graphs in ordinary TypeScript outside the kernel boundary.

## 2. Shape the Kernel Boundary

1. **Hoist caller-owned buffers:** Replace internal heap allocations with explicit `In<TypedArray>`, `InOut<TypedArray>`, or `Out<TypedArray>` parameters (`export function` kernels must be transitively `no-alloc`).
2. **Choose data layout deliberately:**
   - **SoA (`TypedArray`s):** Fastest default; vectorizes cleanly with `f32x4` / `i32x4` / `u8x16`.
   - **Mutable AoS (`StructView<Row>`):** Keep the export parameter as `In` / `InOut` / `Out<Uint8Array>`, declare `const LAYOUT = [["field", "f32"], ...] as const`, and open `const view = openStructView<Row>(buf, LAYOUT)` (C-ABI aligned) or `openPackedStructView<Row>(buf, LAYOUT)` (1-byte packed, zero padding) inside the kernel. Admit only bit-complete scalar fields (`bool`, `i8`/`u8`, `i16`/`u16`, `i32`/`u32`, `f32`, `i64`/`u64`, `f64`).
   - **Read-only string/record tables:** Use `SlabView<Row>` (`openSlab`).
   - **Small fixed local scratch:** Use `FixedArray<T, N>` (immutable by value, <= 4 KB) or non-escaping constant-size `new TypedArray(N)` (stack-promoted, <= 8 KB).
3. **Make numeric & prelude imports explicit:**
   - Import from `@ibex/prelude` (and `@ibex/std/*`) with strict `verbatimModuleSyntax` (`type` on pure types like `In`, `Out`, `InOut`, `StructView`, `Brand`, `Ranged`).
   - Replace bare integer `/` and `%` with `idiv`/`imod`/`udiv`/`umod`; use `Math.imul`, `| 0`, `>>> 0`, or explicit `i64`/`u64` wrapping helpers (`i64AddWrap`, `u64MulWrap`).
4. **Declare certification target upfront:**
   - General hot kernel: `certify("no-alloc", "bounds-eliminated", "no-trap", "terminates")`
   - Deterministic replay/netcode: `certify("rollback-deterministic")` (+ `@ibex/std/hash` `stateHash*` / `hashMix*`)
   - Real-time audio / DSP: `certify("realtime-audio")` (optional `max-stack(N)`, stateful `InOut` buffer + optional `initState(state, sampleRate)`)

## 3. Run the Proof-Guided Repair Loop

Never delete `certify(...)` facets or weaken `ensures(...)` just to get green. Drive repairs from the verifier's machine-readable diagnostics:

```sh
# 1. Verify and emit structured RepairPackets (counterexamples + exact PatchAnchors)
ibex3c --ibx --verify --explain kernel.ibx.ts

# 2. Inspect exact DBM intervals, difference constraints, and Farkas facts at a residual line
ibex3c --ibx --facts-at kernel.ibx.ts:42 kernel.ibx.ts
```

Apply minimal, true specifications at the reported anchors:
- Missing buffer/length relation -> add `requires(n >= 0 && n <= buf.length)` (or `requires(imod(buf.length, STRIDE) === 0)` for `openStructView`).
- Unproved `while` loop -> add `invariant(...)` and `decreases(hi - lo)` (or rewrite as a canonical counted `for` loop).
- Aliased local buffer write -> mutate the owning parameter directly or disjoint `.subarray(a, b)` slices.

## 4. Lock, Falsify, and Audit Spec Strength

Once `--verify` is clean, lock the theorem surface and probe for vacuous specs or missed edge cases:

```sh
# Lock requires/ensures/certify surface against silent weakening in future edits
ibex3c --ibx --spec-lock kernel.lock.json kernel.ibx.ts

# Bounded counterexample search + mutation/perturbation spec-strength check
ibex3c --ibx --falsify --spec-strength kernel.ibx.ts
```

Fix any surviving mutant or degenerate warning by tightening `ensures(...)` or boundary preconditions before shipping.

## 5. Compile and Differential-Test

Emit the required target(s) and verify bit-exact parity against the original TypeScript implementation:

```sh
ibex3c --ibx --target native kernel.ibx.ts -o kernel_bin
ibex3c --ibx --target wasm kernel.ibx.ts -o kernel.wasm
ibex3c --ibx --target wasm --emit-worklet kernel.worklet.mjs kernel.ibx.ts -o kernel.wasm
```

Always test: empty (`length === 0`) buffers, 1-element buffers, unaligned `subarray(1)` slices, `NaN`/`-0.0`/subnormal floats, `i32` min/max wrap edges, and trap inputs (OOB indices, non-divisible `StructView` byteLength, overlapping mutable buffers). Verify the raw `.ibx.ts` file also runs directly in Stock Node and type-checks under `tsc --noEmit --strict`.

## 6. Common Diagnostics Quick Reference

| Code | Cause | Fix |
|---|---|---|
| `IBX1012` | Bare `/` or `%` on `i32`/`u32` | Use `idiv`/`imod`/`udiv`/`umod` or `f64(a) / f64(b)` |
| `IBX1015` | Pure prelude type imported as value | Mark `type In`, `type StructView`, etc. |
| `IBX1031` / `IBX1040` | Write through `In<T>` / readonly view | Change parameter to `InOut<T>` or `Out<T>` |
| `IBX1044` | Read from write-only `Out<T>` | Change parameter to `InOut<T>` |
| `IBX1086` | `Brand`/`Ranged`/`i53`/mismatch in `StructView` | Use bit-complete scalars & matching `as const` layout |
| `IBX1087` | Bare `view[i]` or escaping `StructView` | Use `view[i].field`, `view.get(i)`, or pass `Uint8Array` |
| `IBX2001` | Allocation reachable from export | Pre-allocate caller buffer or constant scratch <= 8 KB |
| `IBX2002` | Residual bounds check in loop | Add `requires(...)` or counted `for (let i: i32 = 0; i < len; i++)` |
| `IBX2013` | Residual trap under `no-trap` | Discharge div/cast/stride via `requires(...)` or `imod` guard |
| `IBX2020`–`IBX2022` | Recursion, compiled `-fstack-usage` > cap, or `console.log` | Iterate, shrink stack buffers, remove logging |
