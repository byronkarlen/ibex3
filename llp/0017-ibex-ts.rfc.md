# LLP 0017: Ibex TS (`*.ibx.ts`) — Sound, Statically Verified AOT Kernel Subset of TypeScript

**Type:** RFC
**Status:** Active (v0.1.1 hardened with pure-2A exports, 4-arm fuzzer, `ibex-seam` E2E leaf bridge, and Lean 4 `TypedIR` proofs; post-v0.1 Gate 1 evidence & `2026-12-20` decision in [LLP 0017.001](./0017.001-ibex-ts-post-v01-direction.rfc.md))
**Systems:** Compiler, AOT, Seam, Runtime, Verification
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-05
**Revised:** 2026-12-05 (Post 5-seat weighted blind panel review by Neon, Fable, Astra, Opus, and Grok recorded verbatim in `llp/reviews/0017-ibex-ts.{neon,fable,astra,opus,grok}.md`: narrowed v0.1 to a zero-runtime, seam-isolated Typed Kernel Core with two codegens (`TypedIR -> C11` and `TypedIR -> Plain JS`, with `--target ibc` routed via `--target js -> ibex-compile`); restricted `Value<T>` to strictly acyclic flat POD structs/unions; forbade bare `i32`/`u32` `/` in favor of explicit `idiv`/`udiv`; scoped bit-identical parity to the IEEE-exact core excluding `sin`/`cos`; eliminated `// @ibx:allow` dynamic escape hatches inside `.ibx.ts`; replaced tautological certificate checks and LLVM `vectorizable` with codegen-enforced `no-alloc`, `bounds-eliminated`, `no-indirect-call`, `disjoint-buffers`, and `no-vm-boundary`.)
**Related:** LLP 0000, LLP 0001, LLP 0002, LLP 0004, LLP 0007, LLP 0008, LLP 0014, LLP 0015, LLP 0017.001

## Summary

`ibex3`'s untyped `.ibc -> C11` AOT compiler (`LLP 0004`, `LLP 0008`) already beats Hermes 21/21 (`0.25x` geomean) and matches Node/Bun on compact `J` kernels. Yet because `ibex-compile` erases TypeScript types during parsing, untyped AOT still leaves 3x-20x on the table against Rust, C, V8/JSC JITs, and `scriptc` on multi-function compute, structured record/union kernels, and zero-copy `TypedSlab` scans: every cross-call argument is NaN-boxed, non-Smi float field stores allocate `BoxedDouble`s, object accesses probe 4-entry `Pic4`s, unknown calls force GC-safepoint spills, and authors/agents have **no static compile-time guarantee** that code stays off slow paths.

This RFC specifies **Ibex TS (`*.ibx.ts`)**: a **sound, statically verified, zero-runtime AOT kernel subset of valid TypeScript** that compiles from **one source** via **one pure-Rust Typed IR** to **two emitters** covering all three deployment targets:

1. **Native C11 / machine code (`TypedIR -> C11`, serving `--target native` and seam-isolated `--target ibex-aot`):**
   - Zero ES2024 VM and zero GC runtime required (`ibx_kernel.h`, ~150 lines of inline C11 helpers for wrapping `i32`/`u32`, `idiv`/`udiv`, and `IBSL` v1 `TypedSlab` header/row readers).
   - Unboxed scalars (`i32`, `u32`, `f64`, `bool`), strictly acyclic flat `#[repr(C)]` `Value<T>` structs and flat tagged unions, contiguous `ValueArray<T>` pools, `TypedArray` views (`Float64Array`, `Int32Array`, `Uint32Array`, `Uint8Array`, `Float32Array`), read-only `SlabView<T>` / `BytesView` over `LLP 0007` `IBSL` v1 slabs, direct C calls/inlining, and frontend-emitted pre-loop bounds guards + `restrict`-qualified disjoint-buffer fast paths.
   - Compiles to tiny standalone native binaries / direct `extern "C"` Rust libraries (`< 100 KiB` stripped, `< 1.5 ms` cold start) **and** seam-isolated atomic leaf calls inside `ibex-vm` (strip-mined chunked aborting fuel; zero cross-heap mutable JS objects).
2. **Plain browser JavaScript (`TypedIR -> Plain JS`, `--target js`, zero Wasm, zero runtime library):**
   - Clean, idiomatic ES modules preserving exact `i32`/`u32` wrapping (`| 0`, `>>> 0`, `Math.imul`, `idiv`/`udiv` helpers), fixed-key-order monomorphic object literals for V8/JSC, and direct `Float64Array`/`Int32Array`/`Uint32Array` loads for `SlabView<T>` over `wasmMemory.buffer` or Transferable `ArrayBuffer`s.
3. **Bytecode (`--target ibc = --target js -> ibex-compile`):**
   - Routes directly through the existing `ibex-compile` pipeline with zero fourth backend, guaranteeing `--target js` and `--target ibc` are bit-identical by construction while keeping iOS OTA updates, `--step-fuel 1` OSR, and `IBS0` snapshots intact.

Every `.ibx.ts` function and loop is verified at compile time by `ibex3c --ibx --certify` (sub-millisecond pure-Rust checker over Oxc, zero fail-fast) against **five codegen-enforced efficiency guarantees** (`no-alloc`, `bounds-eliminated`, `no-indirect-call`, `disjoint-buffers`, `no-vm-boundary`), reporting all errors and blockers in one structured JSON pass (`IBXxxxx`, `file:line:col`, rewrite hints).

---

## Panel Decision Record (Pass 1 — Unanimous 5/5 Across 4 Families)

Reviews recorded verbatim in `llp/reviews/0017-ibex-ts.{neon,fable,astra,opus,grok}.md` (weighted panel order **Neon > Fable > Astra > Opus > Grok**):

| Decision | Neon (w1) | Fable (w2) | Astra (w3) | Opus (w4) | Grok (w5) | Settled Direction |
|---|---|---|---|---|---|---|
| **Fork 1 (Frontend)** | **1A** (90%) | **1A** (90%) | **1A** (93%) | **1A** (85%) | **1A** (86%) | **1A:** Pure-Rust Oxc checker is the sole soundness oracle; `ibex-ts.d.ts` + `tsc` is an editor affordance only. |
| **Fork 2 (Runtime/Heap)** | **2A + seam isolation** (85%) | **2A kernel profile** (75%) | **2A kernel core first** (82%) | **2A atomic leaf + seam** (75%) | **2A kernel core first** (82%) | **2A narrowed to Zero-Runtime Kernel Core + `LLP 0007` seam boundary.** No second GC/UTF-16 string runtime in v0.1; if an unrestricted standalone heap is ever added later, use non-moving mark-sweep with call-local arena reset (never ARC). |
| **Fork 3 (Semantics)** | **3A amended** (95%) | **3A amended** (95%) | **3A amended** (98%) | **3A amended** (90%) | **3A amended** (93%) | **3A amended:** IEEE-exact deterministic core (excluding `sin`/`cos` from bit-identity), explicit `idiv`/`udiv` (ban bare `i32 / i32`), `--target ibc` via `--target js -> ibex-compile`, acyclic POD `Value<T>`. |
| **Fork 4 (Certification)** | **4A redesigned** (90%) | **4A narrowed** (80%) | **4A narrowed** (95%) | **4A restructured** (70%) | **4A narrowed** (80%) | **4A redesigned:** Remove tautologies & `// @ibx:allow`; certify 5 codegen-enforced properties; demote Clang remarks to optional CI evidence. |
| **Open Q5 (Simpler Shape)** | **Yes** (88%) | **Yes** (85%) | **Yes** (94%) | **Yes** (70%) | **Yes** (85%) | **Yes:** Two emitters (`TypedIR -> C11` + `TypedIR -> Plain JS`), strictly nominal POD kernel core, no inheritance/constrained structural generics/callback fusion in v0.1. |

### `rules/NOT-DOING.md` Check
Ibex TS complies cleanly with `rules/NOT-DOING.md`: it builds **no JIT**, **no bespoke parser** (reuses `oxc_parser` 0.158), **no second JS runtime/GC**, **no lazy `RecordView` proxy** (reuses `LLP 0007` `IBSL` v1 `TypedSlab`s), and **no browser replacement** (emits plain browser JS). Mid-kernel `--step-fuel 1` OSR suspension for native `.ibx.ts` is explicitly **not built** (`.ibc` handles resumable suspension and `IBS0` snapshots).

---

## 1. Settled Language Design (v0.1 Typed Kernel Core)

Every `.ibx.ts` module is **syntactically valid TypeScript** that navigates cleanly in editors using a minimal `noLib`-compatible `ibex-ts.d.ts` prelude (`type i32 = number; type u32 = number; type f64 = number; ...`). **`ibex3c --ibx` is the sole semantic and soundness oracle** (`tsc` does not certify Ibex TS soundness or `i32` overflow).

### 1.1 Type System (Strictly Nominal, Sound, Acyclic POD)
1. **Primitives:**
   - `f64` (and `number`): IEEE-754 binary64 (`double` in C11, compiled with `-ffp-contract=off -fno-fast-math`).
   - `i32`: 32-bit signed wrapping two's-complement (`int32_t`, wrapping via unsigned cast in C11 — zero signed-overflow UB; `| 0` / `Math.imul` in JS).
   - `u32`: 32-bit unsigned wrapping (`uint32_t` in C11; `>>> 0` in JS).
   - `boolean` (`bool` / `uint8_t`), `void`.
2. **Flat Acyclic Value Structs (`Value<T>`):**
   - Declared via `type Point = Value<{ readonly x: f64; readonly y: f64 }>;` or `interface Point { readonly x: f64; readonly y: f64; }`.
   - **Strictly acyclic and POD/blittable:** fields may contain only scalars, other acyclic `Value<U>` structs, or flat tagged unions of PODs — **never** self-recursion and **never** heap references.
   - `#[repr(C)]`-compatible layout computed deterministically in declaration order (natural alignment, trailing padding to struct alignment), directly shareable with Rust `#[repr(C)]` and `IBSL` v1 rows.
   - Forbids `===` / `!==` reference identity, mutation, `delete`, and dynamic indexing → safe to pass in registers, stack-allocate, and pack contiguously into `ValueArray<T>` (`T*` AoS) with zero divergence from fixed-key-order JS object literals.
   - Recursive trees/graphs use explicit flat arena pools: `Value<Node>` with `i32` index fields into a `ValueArray<Node>` (cache-local, zero GC, works identically in C, Rust, JS, and `.ibc`).
3. **Flat Tagged Discriminated Unions:**
   - `type Shape = Value<{ readonly kind: 0; readonly r: f64 }> | Value<{ readonly kind: 1; readonly w: f64; readonly h: f64 }>;`
   - All arms must be acyclic POD `Value<T>` with a shared literal integer `kind` discriminant. Lowers to C `struct { int32_t kind; union { ... } u; }` + dense `switch`, and fixed-key object literals + `switch (x.kind)` in JS. Exhaustiveness is checked statically.
4. **Contiguous Buffers & Zero-Copy Rust Seam Views (`LLP 0007`):**
   - **TypedArrays (mutable exclusive or read-only borrowed buffers):** `Float64Array`, `Float32Array`, `Int32Array`, `Uint32Array`, `Uint8Array`. Backed by raw `(T *ptr, uint32_t len)` slices in C11 (`IBEX_SLAB`/`ArrayBuffer` pointer across Rust/VM FFI) and standard JS `TypedArray`s on Web.
   - **`ValueArray<T>`:** Contiguous array of flat POD `Value<T>` (`T *ptr, uint32_t len, uint32_t cap`) — zero per-element heap headers, zero pointer chasing, directly compatible with Rust `&[T]` / `&mut [T]`. In plain JS: dense JS array of fixed-shape object literals (or typed-array backed when lowered from slabs).
   - **`SlabView<Row>` (strictly read-only borrow over `LLP 0007` `IBSL` v1 `TypedSlab`):**
     - Row layout uses the exact `ibex-seam` `IBSL` v1 natural-alignment rules (`f64`/`i53` 8B, `i32`/`u32`/`boolean` 4B, optional 8B null mask, 8-byte-aligned row stride).
     - Methods: `slab.length` (`u32`), `slab.at(i).field`, `slab.rowRev(i)` (`f64` / `u32` low bits), `slab.has(i, field)` (when nullable).
     - **Native C11:** direct raw pointer offset load `*(const double*)(rows_ptr + (size_t)i * stride + FIELD_OFF)` with 0 allocations.
     - **Plain Web JS:** direct inline `Float64Array`/`Int32Array`/`Uint32Array` view load over the `IBSL` `ArrayBuffer` (0 JS objects allocated per row!).
   - **`BytesView` (strictly read-only borrow over `SharedBytes` / `Uint8Array`):** `bytes.length`, `bytes[i]` (`u32` byte `0..255`).
   - **Exclusive write rule (no cross-language aliasing UB):** `SlabView<T>` and `BytesView` are read-only. Writable buffers (`Float64Array`, `Int32Array`, `Uint8Array`, `ValueArray<T>`) obey single-writer ownership across Rust/`ibex-vm` calls (`LLP 0007` `FrameBuffer` / `DetachedBufferScope` contract) and are checked for disjointness (`disjoint-buffers`) inside hot loops.

### 1.2 Operators, Arithmetic, & Bounds Semantics
- **Explicit integer division (no silent `/` truncation):** Bare `a / b` on `i32`/`u32` is **rejected** (`IBX1012`) with fix hint: use `idiv(a, b)` / `udiv(a, b)` / `imod(a, b)` / `umod(a, b)` for truncating 32-bit integer division (`div(x, 0) -> 0`, `idiv(-2147483648, -1) -> -2147483648`, matching JS `(a / b) | 0`), or `f64(a) / f64(b)` for floating-point division.
- **Explicit & bidirectional `i32`/`u32` arithmetic:** Both explicit asm.js coercions (`(a + b) | 0`, `Math.imul(a, b)`, `(a + b) >>> 0`) and typed `i32`/`u32` expressions (`+`, `-`, `*`, `&`, `|`, `^`, `<<`, `>>`, `>>>`) are accepted. C11 emits unsigned-wrapping helpers (`ibx_i32_add`, etc., which Clang lowers to a single `add`/`mul` instruction with zero UB); `--target js` emits `| 0` / `>>> 0` / `Math.imul` only where range analysis has not already proven the result fits in 32 bits.
- **Scalar conversions:** `i32(x)`, `u32(x)`, `f64(x)` (also accepting `x | 0` and `x >>> 0`) lower to explicit truncation/conversion in C11 and JS.
- **Deterministic IEEE-exact numeric core (bit-identical across Native == Plain JS == `.ibc`):**
  - `+`, `-`, `*`, `/`, `%`, unary `-`, comparisons, `Math.sqrt`, `Math.floor`, `Math.ceil`, `Math.trunc`, `Math.abs`, `Math.min`, `Math.max`, `Math.imul`, `Math.clz32`, `Math.fround`, and all `i32`/`u32` ops + `idiv`/`udiv`/`imod`/`umod`.
  - Transcendentals (`Math.sin`, `Math.cos`, `Math.tan`, `Math.exp`, `Math.log`, `Math.pow`) are admitted for convenience but explicitly documented as **1-ULP approximate** and excluded from the bit-exact differential gate (libm vs. V8/JSC differ by 1 ULP).
- **Bounds safety:** Out-of-bounds reads/writes on arrays/views trap cleanly (abort with diagnostic / `RangeError` at boundary). Inside `bounds-eliminated` loops, the compiler proves `0 <= i < len` and emits a **single pre-loop guard + unchecked raw pointer indexing** in C11.
- **Zero dynamic escape hatches in `.ibx.ts`:** No `any`, `unknown`, `as` casts, `!`, `var`, `eval`, `Function`, `with`, `delete`, `arguments`, `Proxy`, `class` inheritance/vtables, closures escaping a function, or `// @ibx:allow`. Dynamic JS/TS lives in ordinary `.ts` files that call `.ibx.ts` kernels across the typed seam boundary.

---

## 2. Codegen-Enforced Efficiency Certification (`--certify`)

Instead of tautologies or trusting LLVM blindly, `ibex3c --ibx --certify` verifies **five concrete, codegen-enforced properties** on the Typed IR (emitting structured `--certify-json` + all-at-once `--diagnostics-json` with `IBXxxxx` codes and rewrite hints):

| Property | Scope | What `ibex-ts` Proves & Enforces in C11 Codegen |
|---|---|---|
| **`no-alloc`** | Function / loop | Zero heap allocations in transitive callee closure; C11 emits zero allocator/safepoint calls (all local `Value<T>` temporaries live on C stack/registers). |
| **`bounds-eliminated`** | Counted `for` loop | Loop-invariant array/slab length + monotonic `0 <= i < len` induction variable proven by frontend; **frontend emits one pre-loop guard + unchecked raw pointer indexing** (`ptr[i]`) in C11 (holds even at `-O1`). |
| **`no-indirect-call`** | Function / loop | Every call target is a statically resolved direct C function (eligible for Clang inlining); zero function pointers, vtables, or closure calls. |
| **`disjoint-buffers`** | Function / loop | For every writable buffer parameter paired with another buffer of compatible element type: either statically proven disjoint (distinct local/immutable buffers) OR **frontend emits a single pre-loop overlap check branching to a `restrict`-qualified fast loop**, enabling reliable NEON/AVX2 auto-vectorization. |
| **`no-vm-boundary`** | Function / loop | Zero calls crossing back into untyped `ibex-vm` inside the function/loop. |

Functions/loops can assert requirements inline via doc/pragma comments (`// @ibx:require(no-alloc, bounds-eliminated, disjoint-buffers)`) or globally via `--certify-strict`, failing compilation loudly with exact `file:line:col` and rewrite hints if any guarantee is lost. Optional `--verify-opt` parses Clang optimization remarks in benchmark CI as advisory backend evidence, never as part of the `< 2 ms` frontend gate.

---

## 3. Seam-Isolated Embedded Execution (`--target ibex-aot`) & Fuel

When an `.ibx.ts` module is compiled with `--target ibex-aot` for mixed-mode execution inside `ibex-vm`:
- **Atomic leaf boundary (`LLP 0007`):** Only scalars, POD `Value<T>` (by value), `TypedArray` / `FrameBuffer` (zero-copy pinned external pointer for the duration of the call), `SlabView<T>` / `BytesView` (zero-copy `IBSL`/`SharedBytes` pointer), and `OpaqueHandle`s cross between `ibex-vm` and the native C11 kernel. No moving `ibex-heap` `ObjectCell` pointers ever enter the unboxed C11 core.
- **Fuel contract:** Pure native `.ibx.ts` loops support **strip-mined, chunked aborting fuel** (outer loop checks `fuel_budget_left` once per 1,024-iteration chunk; inner chunk has zero fuel branches so Clang auto-vectorizes at full native speed; exhaustion aborts cleanly with `DISPATCH_BUDGET`). Exact `--step-fuel 1` mid-loop OSR and `IBS0` mid-kernel snapshots are served by `--target ibc` (via `--target js -> ibex-compile`).

---

## 4. Architecture & Implementation Plan (`crates/ibex-ts/`)

New self-contained workspace crate `crates/ibex-ts/` (respecting `rules/RULES.md` 1,500-line file cap, flat `Vec`/index arenas, zero `HashMap<String>` on hot paths):

```text
crates/ibex-ts/src/
  lib.rs          — public API (`check_source`, `check_and_certify`, `emit_c`, `emit_h`, `compile_c_to_binary`, `emit_js`, `compile_to_ibc`, `ibex_ts_prelude`)
  types.rs        — `Interner`, `Ty`, `ValueElem`, `Value<T>` `#[repr(C)]` + `IBSL` v1 layout solver, flat tagged unions
  diag.rs         — all-errors-at-once `IBXxxxx` diagnostics, spans, fix hints, zero-serde JSON envelopes
  check.rs        — pure-Rust sound Oxc AST checker, pragma scanner, struct/union/type resolver
  check_stmt.rs   — statement checker, canonical counted-`for` recognizer, exhaustive union narrowing
  check_expr.rs   — bidirectional expression checker, asm.js `| 0`/`>>> 0` idioms, `IBX1012`/`IBX1007` guards
  check_call.rs   — calls, `Math.*`, `i32`/`u32`/`f64`, `idiv`/`udiv`/`imod`/`umod`, `openSlab`, `ValueArray<T>`
  ir.rs           — compact flat `TypedIR` (`CountedFor`, `LoopCert`, `BufRef`, `SlabAtField`, `SwitchUnion`)
  certify.rs      — codegen-enforced `no-alloc`, `bounds-eliminated`, `no-indirect-call`, `disjoint-buffers`, `no-vm-boundary` verifier
  emit_c.rs       — fast single-buffer GNU C11 emitter (hoisted pre-loop guards, `restrict` versioned loops, `_Static_assert` checks)
  emit_c_rt.rs    — inline zero-GC `IBX_KERNEL_H` runtime (single-instr fast-path `f64->i32/u32`), C/Rust `--emit-h`, stdin Clang driver
  emit_js.rs      — fast zero-runtime ES module JS emitter (exact `i32`/`u32`, static `__ibxGet`, inline `IBSL` v1 `TypedArray` loads)
```

Wired directly into `crates/ibex-compiler-cli/src/ibx_cli.rs` & `main.rs` (`ibex3c`, auto-triggered on `*.ibx.ts`, `--ibx`, or `--ibx-prelude`):
- `ibex3c <file.ibx.ts> --certify [--certify-json] [--certify-strict] [--diagnostics-json]`
- `ibex3c <file.ibx.ts> --target native [--fast] [--ubsan] [--no-main] -o <bin>` (and `--emit-c <out.c>` / `--emit-h <out.h>` for direct Rust `cc` FFI)
- `ibex3c <file.ibx.ts> --target js [--runner] -o <out.mjs>`
- `ibex3c <file.ibx.ts> --target ibc [--runner] -o <out.ibc>` (`--target js -> ibex-compile`)
- `ibex3c --ibx-prelude` (prints ambient `ibex-ts.d.ts`)

### Phased Verification & Benchmarks
1. **Phase 1 (Core `crates/ibex-ts/` + CLI + Differential Parity):**
   - Implement checker, TypedIR, certifier, C11 emitter (with `bounds-eliminated` + `restrict` disjoint-buffer fast loops + `SlabView<T>` `IBSL` v1 zero-copy reader + Rust FFI header), and plain-JS emitter (`--target js` + `--target ibc`).
   - Verify **100% bit-identical differential parity** across `--target native` (including Clang ASan/UBSan), `--target js` (on Node & Bun), and `--target ibc` (on `ibex3`), plus zero-copy Rust ↔ Ibex TS `IBSL` v1 `TypedSlab` round-trip tests.
2. **Phase 2 (Compiler Speed, Agent Ergonomics Trial, & Cross-Engine Benchmarks):**
   - Optimize frontend compile latency (`< 2 ms` for 1k LOC) and native runtime throughput (`-O3 -ffp-contract=off`, NEON/AVX2 auto-vectorization, struct SRA, loop unrolling/disjoint-buffer versioning, fast standalone link).
   - Run a **blind agent ergonomics study** (fresh subagents given only a short Ibex TS guide + `ibex3c --ibx --certify --diagnostics-json`) across realistic kernels and measure first-try pass rate, turns to full `T0` certification, and diagnostic clarity.
   - Run a **reproducible head-to-head benchmark suite** comparing **Ibex TS (native)**, **Ibex TS (plain JS on Node & Bun)**, **`ibex3` (interpreter)**, **`ibex3-aot` (untyped)**, **Bun**, **Node (TS/JS)**, **`scriptc`** (if available on host), and **Rust (`rustc -O`)** on compute loops, recursive calls, structured `Value<T>`/`ValueArray<T>` kernels (`j1`-style), discriminated-union evaluators (tree/AST arena), `TypedArray` kernels (`j7`), and zero-copy `IBSL` v1 `TypedSlab` scans — recording runtime, cold boot, peak RSS, stripped binary size, and compiler wall time.
3. **Phase 3 (Follow-up Formal Proof Upgrade):**
   - Formalize TypedIR soundness and `bounds-eliminated` C11 lowering theorems in `formal/IbexFormal/` (Lean 4, extending `LLP 0002` / `LLP 0015`).

---

## 5. Measured v0.1 Results (Apple M5 Max arm64, 2026-12-06)

### 5.1 Compiler Throughput & Binary Footprint
- **Frontend throughput (`check + certify + emit C11 + emit JS`, release `ibex3c`):** `3.1–3.8 ms` CLI end-to-end on `150–867 LOC`, `6.0 ms` on `4,367 LOC` (**~1.5M LOC/s** in-process, `~0.66 ms` per 1,000 LOC).
- **Full native compile + link (`ibex3c --target native`):** `52–66 ms` (`--fast` `-O1`) and `52–86 ms` (`-O3 -ffp-contract=off -fno-fast-math`, piped directly to Clang stdin with zero temp `.c` files) — **2.0–2.4× faster** than `scriptc 0.5.0` (`118–153 ms`, pre-warmed runtime cache), **7–15× faster** than untyped `ibex3-aot` (`312–1,304 ms`), and **17–27× faster** than `rustc -C opt-level=3 -C lto=fat` (`1,396–1,473 ms`).
- **Native executable size (unstripped):** `32.9–33.6 KiB` (**3–11× smaller** than `scriptc` `94–363 KiB`, **12.6× smaller** than Rust `418 KiB`, **68× smaller** than `ibex3-aot` `2.24 MiB`).
- **Plain JS output size (`--target js`):** `0.2–3.8 KiB` (zero Wasm, zero runtime library).
- **Clang NEON auto-vectorization (strict `-ffp-contract=off -fno-fast-math`):** Verified via `-Rpass=loop-vectorize` on `saxpy` (`width=2, interleave=4`), `sumU8` (`width=16, interleave=4` = 64 bytes/iter), and `dotPoints` (`ValueArray<Point>`, `width=2, interleave=4`).

### 5.2 Cross-Engine Benchmark Suite (`bench/ibx-bench.mjs`, `bench/results-ibx-m5max.json`)
Warm execution time (`ms/run`, median of 3 samples, 100% checked deterministic answers across all 10 engines; `ibex-ts-native` vs `rustc 1.97.0 -C opt-level=3 -C lto=fat`, `scriptc 0.5.0 --optimization speed`, `ibex3-aot`, `Bun 1.4.2`, `Node v25.9.0`, and `ibex3`):

| Workload | `ibex-ts-native` | `rust-opt` | `scriptc` | `ibex3-aot` | `ibex-ts-bun` | `bun` | `ibex-ts-node` | `node` | `ibex-ts-ibc` | `ibex3` | `ibex-ts` / `rust` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `m-mandelbrot` (256²×200) | **5.08 ms** | 5.07 ms | 5.12 ms | 28.72 ms | 5.10 ms | 5.11 ms | 5.46 ms | 5.66 ms | 50.60 ms | 50.43 ms | **1.00×** |
| `m-fib36` (recursive) | **7.18 ms** | 21.54 ms | 23.02 ms | 451.67 ms | 52.03 ms | 54.53 ms | 80.90 ms | 80.34 ms | 694.00 ms | 466.48 ms | **0.33×** |
| `k-saxpy-1m` (1M `f64`×10) | **2.52 ms** | 2.55 ms | 2.50 ms | 90.22 ms | 4.03 ms | 3.90 ms | 6.32 ms | 7.80 ms | 113.70 ms | 126.49 ms | **0.99×** |
| `k-u8-16m` (16 MiB `u8`) | **0.19 ms** | 0.19 ms | 0.08 ms* | 144.31 ms | 4.72 ms | 4.43 ms | 7.05 ms | 10.40 ms | 162.34 ms | 161.43 ms | **0.99×** |
| `k-points-dot` (8k `Point`×50) | **0.23 ms** | 0.23 ms | 0.26 ms | 2.87 ms | 0.67 ms | 0.64 ms | 0.46 ms | 0.43 ms | 5.69 ms | 5.13 ms | **0.99×** |
| `k-union-ast` (64k union×20) | **0.78 ms** | 0.79 ms | 4.16 ms | 12.07 ms | 1.96 ms | 1.74 ms | 3.32 ms | 3.31 ms | 21.59 ms | 23.48 ms | **0.99×** |
| `k-slab-scan` (64k `IBSL`×10) | **0.22 ms** | 0.25 ms | 0.38 ms | 5.25 ms | 0.66 ms | 0.61 ms | 0.84 ms | 1.01 ms | 12.87 ms | 8.52 ms | **0.89×** |

*\*Note on `k-u8-16m`: `scriptc` had no memory barrier inside its JS warmup/run loop so LLVM hoisted part of the read-only loop across inner runs (note `scriptc` total wall time `17.4 ms` vs `ibex-ts-native` `7.0 ms` and `rust-opt` `6.8 ms`).*

Peak RSS on compute kernels (`m-mandelbrot`, `m-fib36`, `k-points-dot`): **`1.84–2.05 MiB`** for `ibex-ts-native` (vs `1.95–2.14 MiB` Rust, `1.91–2.48 MiB` `scriptc`, `19.1–22.3 MiB` Bun, `71.7–73.6 MiB` Node).

### 5.3 Empirical Blind AI Agent Ergonomics Trial (4 Tasks)
Four fresh subagents were given **only** a 64-line quick reference and the `ibex3c` binary (prohibited from reading `crates/ibex-ts/` or `llp/`):
- **Task A (2D N-Body Gravity + Energy):** **1 attempt** (first-try `T0` pass, byte-identical native/JS output).
- **Task D (Porting Messy Dynamic TS):** **1 edit** after receiving all 11 diagnostics in one shot (`T0` pass, byte-identical output).
- **Task B (`IBSL` v1 `SlabView` Order-Book Scanner + manual binary64 packer):** **2 attempts** (`T0` pass, byte-identical output; attempt 1 surfaced literal-hint leakage inside `u32(10 + imod(i, 7) * 5)`).
- **Task C (5-Variant Discriminated Union Flat-Pool Evaluator):** **6 attempts** (`T0` pass, bit-identical IEEE-754 `f64` output; attempts 1–5 surfaced `ValueArray<T>` rejecting bare tagged unions).

All five concrete friction points identified by the blind agents were fixed immediately in v0.1 (`crates/ibex-ts/` & `crates/ibex-compiler-cli/`):
1. `ValueArray<T>` now directly accepts discriminated unions (`ValueElem::Union(UnionId)`) as well as `Value<T>` structs (eliminating Task C's wrapper boilerplate).
2. Explicit `i32(...)`/`u32(...)`/`f64(...)` conversions no longer leak target type hints into compound inner expressions (fixing Task B's `u32(10 + imod(i, 7) * 5)`).
3. `--certify --diagnostics-json` now emits structured JSON symmetrically on both PASS and FAIL, and `ibex3c --help` documents all Ibex TS flags (flagged independently by 3 of 4 agents).
4. `check_and_certify` now runs structural certification on the partial `TypedIR` even when type errors are present so porting surfaces `IBX1xxx` + `IBX2xxx` in a single pass.
5. `IBX1003` on `f64` vs `u32` comparisons now suggests annotating the loop index as `i32`/`u32` rather than widening `.length` to `f64`.
