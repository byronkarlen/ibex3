---
name: ibex-ts-lifter
description: Write and lift hot TypeScript kernels into statically verified, zero-GC `.ibx.ts` (v0.18) modules using `ibex3c --ibx` (`--guide`, `--fix`, `--verify`, `--explain`, `--facts-at`, `--spec-lock`, `--falsify`) with bit-exact parity across C11, WebAssembly, JS, `.ibc`, SEAM v3, and Stock Node.
---

# ibex-ts-lifter

Use this skill when writing new `.ibx.ts` kernels or lifting compute-, codec-, protocol-, DSP-, or simulation-heavy TypeScript code into certified Ibex TS (`*.ibx.ts`) without breaking Stock-Node executability or weakening specifications.

## 1. Orient Fast with the Built-In Compiler Guide

Never guess prelude/stdlib signatures or read compiler internals when `ibex3c` can answer directly:

```sh
ibex3c --ibx --guide                 # compact v0.18 cheatsheet + @ibex/std/* index
ibex3c --ibx --guide std/<mod>       # exact signatures + requires(...) for one std module
ibex3c --ibx --guide idioms          # DBM/Farkas, StructView, jsonFmt, DFA recipes
ibex3c --ibx --ibx-prelude           # full @ibex/prelude .d.ts
```

## 2. Shape the Kernel Boundary & Data Layout

Lift pure compute loops, codecs, parsers, route/JSON handlers, SIMD/DSP pipelines, DFAs, and compact AoS/SoA state transitions. Keep I/O, networking, DOM, and dynamic heap object graphs in ordinary TypeScript.

1. **Caller-owned buffers:** Exported functions MUST be transitively `no-alloc`. Pass `In<TypedArray>`, `Out<TypedArray>`, or `InOut<TypedArray>`.
2. **Choose layout deliberately:**
   - **SoA (`TypedArray`s):** Fastest default; vectorizes with `f32x4` / `i32x4` / `u8x16`.
   - **Mutable AoS (`StructView<Row>`):** Keep the export param `In`/`InOut`/`Out<Uint8Array>`, declare `type Row = Value<{ readonly x: f64; ... }>` (use `f64` in TS for `"f32"` layout fields!), declare `const LAYOUT = [["x", "f32"], ...] as const`, add `requires(imod(buf.length, STRIDE) === 0)`, and open `const view = openStructView<Row>(buf, LAYOUT)` (C-ABI) or `openPackedStructView<Row>(buf, LAYOUT)` (packed).
   - **Read-only tables:** `SlabView<Row>` (`openSlab`) or sealed non-exported ROM tables (`i32Table`, `u8Table`, `comptimeI32Table(N, (out) => { ... })` — NEVER `export const`, or `IBX1154`).
   - **Small local scratch & arenas:** `FixedArray<T, N>` (<= 4 KB), constant `new TypedArray(N)` (<= 8 KB), or typed `open{U8,I32,U32,F64}Arena` + `arenaAlloc(a, n)` for variable-size disjoint zero-filled scratch.
   - **Buffer bundles & workflows:** `ViewBundle<T>` groups disjoint buffers (zero-cost SROA, depth <= 2); `export function*` compiles sans-I/O state machines to byte-backed `InOut<Uint8Array>` frames (`step-bounded` for `while (true)`); SEAM v3 exposes `install_leaf(vm)`, flat `Value<T>`, `i64`/`u64`, and `<fn>_utf8`.
   - **Enums & PODs:** Use `const Kind = { A: 0, B: 1 } as const; type Kind = (typeof Kind)[keyof typeof Kind];` (no TS `enum`). `Value<{ readonly ... }>` fields are strictly `readonly` (update via `{ ...r, field: v }`).
3. **Strict imports (`verbatimModuleSyntax`):** Mark pure types (`In`, `Out`, `InOut`, `StrSlice`, `BytesView`, `StructView`, `Value`, `Brand`, `Ranged`, `FixedArray`, `i32`, `u32`, `i53`, `i64`, `u64`, `f64`) with `type` in `import { ... } from "@ibex/prelude"`.

## 3. Exact vs Wrapping Arithmetic (Top Mistake Source)

Bare `+`, `-`, `*` on integers are **exact-or-trap** (overflow fails `no-trap`). Bare `/` and `%` on `i32`/`u32` are forbidden (`IBX1012`). No implicit `i32`/`u32`/`f64` mixing; use `===`/`!==` only.

| Operation | Zero-trap idiom |
|---|---|
| Wrapping `i32` `+` / `-` / `*` | `((a + b) | 0)`, `((a - b) | 0)`, `Math.imul(a, b)` |
| Wrapping `u32` `+` / `-` / `*` | `((a + b) >>> 0)`, `((a - b) >>> 0)`, `(Math.imul(a, b) >>> 0)` |
| Wrapping `i64` / `u64` | `i64AddWrap`/`SubWrap`/`MulWrap`, `u64AddWrap`/`SubWrap`/`MulWrap` |
| Integer division / remainder | `idiv`, `imod`, `udiv`, `umod`, `idiv53`, `imod53` |
| Checked vs wrapping cast | `i32(x)`/`u32(x)` (traps OOB) vs `(x) | 0` / `(x) >>> 0` / `i32Wrap` / `u32Wrap` |
| `Math.abs` on `i32` | Traps on `-2147483648`; use `(x < 0 ? ((0 - x) | 0) : x)` or `Math.abs(f64(x))` |

## 4. v0.14–v0.15 Primitives & Embedded `@ibex/std/*` Catalog

- **Closed-set byte dispatch:** `matchBytes(src, ["a", "b"] as const)` / `matchBytesRange(buf, start, end, KEYS)` returns `-1..K-1` (never traps; 1..4096 keys).
- **Formatting (`fmt` / `jsonFmt`):** Statement-level ONLY (`pos = jsonFmt(out, pos)\`...\`` or `return jsonFmt(...)`). `jsonFmt` enforces RFC 8259 syntax at compile time and auto-quotes/escapes `${strSlice}` (never put quotes around `${expr}`).
  - **Worst-case byte reservations** (for `maxOut` / capacity guards): static UTF-8 bytes + `i32`=11, `u32`=10, `i53`=17, `f64`=25, `boolean`=5, `StrSlice`/`Uint8Array` in `jsonFmt`=`2 + 6 * s.length` (in `fmt`=`s.length`).
- **Output sizing (`maxOut`):** Entry prefix only: `maxOut(out, 6 * src.length + 64);` (non-negative affine sum over lengths/scalar params; emits FFI `*_max_out` helpers).
- **`@ibex/std/*` modules** (query exact signatures + `requires(...)` via `ibex3c --ibx --guide std/<mod>`):
  - `result`: `Option<T>`, `Result<T, E>`, `Pair<A, B>`, `some`/`none`/`ok`/`err`/`unwrapOr`
  - `algo`: `binarySearchI32`, `insertionSortI32`, `filterIntoI32`, `filterIndices*`, `dedupSortedI32`
  - `bitset`: `bitsetTestBit`/`SetBit`/`ClearBit`, `popcnt32`, `bitsetPopcountWrap`
  - `text`: UTF-8 / ASCII / integer parsing helpers
  - `hash`: `fnv1a32`, `murmur3Mix32`, `flatMapI32*`, `hashMix*`, `stateHash*`
  - `json`: `JsonTokenKind`, `JsonToken`, `jsonNextToken`, `jsonSkipWs`, `jsonEscapedByteLen`, `writeJsonString`
  - `pool`: `ByteSpan`, `poolPushBytes`/`Slice`, `slotPoolInit`, `slotAlloc`, `slotFree`, `slotIsLive`
  - `map`: `halfSipHash13*`, `bsMapI32Find`/`Insert`/`Delete`, `bsMapI32FastFind`/`Insert`/`Delete` (trusted keys), `poolMapFind*`/`Insert`/`Delete`
  - `crypto`: zero-alloc hardware-accelerated `sha256`/`sha256Range`, `hmacSha256`, `ctBytesEqRange`, `hexEncode`/`Decode`, `base64*`
  - `dfa`: `dfaRunRange`, `dfaMatch`, `dfaInitDead`, `dfaSetByte`/`Range`/`Bytes` (pairs with sealed `comptimeI32Table`)

## 5. Certification, DBM Idioms & Proof-Guided Repair Loop

Put `certify(...)` first, then `requires(...)` / `maxOut(...)`, then `ensures(...)`. Never weaken `certify` or `ensures` to get green.
- Profiles: `certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact")`, `certify("realtime-audio")`, `certify("rollback-deterministic")`, `certify("trap-atomic")`, `certify("finite")`.
- Contracts mode: `--contracts=boundary` is the default (checks `requires` once at exported entry and elides proved checks across exports and internal/stdlib callees; pass `--contracts=erase` to disable entry checks and keep defensive checks).
- Counted loops: `for (let i: i32 = 0; i < n; i++)` (do NOT add `decreases(...)` to counted `for` loops).
- Verified `while`: `while (lo < hi) { invariant(0 <= lo && lo <= hi && hi <= n); decreases(hi - lo); const mid: i32 = lo + ((hi - lo) >> 1); ... }`.
- Overflow-safe multi-byte guard: `if (off < 0 || buf.length < W || off > buf.length - W) return -1;`.
- Struct-return fields (`slotAlloc`): guard `if (!res.ok || res.index < 0 || res.index >= arr.length) return -1;`.
- Positivity refinement: prefer `if (total <= 0) return 0;` over `if (total === 0)` so DBM refines `total > 0`.

```sh
ibex3c --ibx --fix kernel.ibx.ts                 # auto-fix mechanical IBX1xxx edits
ibex3c --ibx --verify --explain kernel.ibx.ts    # per-site causes + RepairPackets
ibex3c --ibx --facts-at kernel.ibx.ts:42 kernel.ibx.ts
ibex3c --ibx --falsify --spec-strength kernel.ibx.ts
```

Before shipping, test empty/1-elem buffers, edge floats (`NaN`/`-0.0`), `i32` wrap edges, and trap inputs across `--target native`, `--target js`, `--target wasm`, and Stock Node.
