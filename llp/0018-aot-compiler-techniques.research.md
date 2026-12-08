# LLP 0018: Cross-Compiler AOT Optimization Research — Bun AOT, `scriptc`, Static Hermes, Dart TFA, Perry, Porffor & LuaJIT

**Type:** Research
**Status:** Active (Implemented & verified 2026-12-06; all five RFCs `0018.000`–`0018.004` landed and benchmarked — see `llp/reviews/0018-aot-compiler-techniques.{neon,fable,astra,opus,grok}{,.pass2}.md`)
**Systems:** Compiler, AOT, Bytecode, VM, Runtime, Tooling
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-06
**Revised:** 2026-12-06 (Post Pass 2 weighted 5-seat blind panel `Neon > Fable > Astra > Opus > Grok`: caught two huge root-cause discoveries — (1) `j6-marked` executes `RegExp.prototype[Symbol.replace]` (`builtin_regexp_symbol_replace` in `regexp_es2024.rs:341`), NOT `string_replace_regexp` (`regexp_js.rs:901`), allocating & rooting a full JS Match Array per match; (2) `Math.abs`/`trunc`/`sin`/`cos`/`exp`/`fround` are missing from `dispatch_native.c::ibex_try_call_native_fast`, hurting BOTH interpreter and AOT on `exact3-spring`; tightened all Pass 2 soundness invariants across `0018.000`–`0018.004` — verified pristine `Math` bitmask + `RealmTemplate` sync + `IBEX_AOT_ABI_VERSION = 3` + `GetById`-PC guard order, sound `\s+(.+)$` backtracking + `+1` overlap resume, `memcpy`-based TypedArray loads/stores + no `fast_leaf` inside `restrict` + `uint32_t` IV + 0-trip/non-int `ABC` guard + `TypedArray.props == 0` + distinct `DISPATCH_BUDGET` OSR return, private `DISPATCH_STACK_OVERFLOW` + `RangeError.stack` depth + `profiler_attached` + module upvalue self-calls + no mid-recursion replay/Mul-wrap, deleted standalone `pack_sv_noalloc` barrier elision + pre-alloc numeric eval + `c != t1` + `MAX_STRING_LEN` + `-x c - -x none`.)
**Related:** LLP 0000, LLP 0001, LLP 0003, LLP 0004, LLP 0005.006, LLP 0006.005, LLP 0008, LLP 0017, LLP 0018.000, LLP 0018.001, LLP 0018.002, LLP 0018.003, LLP 0018.004

---

## 1. Context & Measured `ibex3` Baseline (Anchored on the Hermes Bar)

`ibex3` ships two ahead-of-time native compilation paths:

1. **`ibex-aot`** (`crates/ibex-aot/`, [LLP 0004](./0004-aot-native-compilation.rfc.md), [LLP 0005.006](./0005.006-selective-aot-and-code-verification.rfc.md), [LLP 0008](./0008-chamois-inspired-fast-paths.rfc.md)): full-ES2024 untyped `.ibc -> GNU C11 -> Clang -O3` compiler sharing `ibex-vm`'s generational copying GC, NaN-boxed register file, 4-entry `Pic4` inline caches, deterministic resumable fuel, and `IBS0` heap snapshots.
2. **`ibex-ts`** (`crates/ibex-ts/`, [LLP 0017](./0017-ibex-ts.rfc.md)–[LLP 0017.005](./0017.005-ibex-ts-formal-verification.research.md)): sound, zero-runtime statically verified kernel subset of TypeScript (`*.ibx.ts -> ISO C11 / plain JS / .ibc`), already running at **`0.91×` geomean of `rustc -C opt-level=3 -C lto=fat`** ([bench/results-v02-realworld.json](../bench/results-v02-realworld.json)).

### Where `ibex3-aot` Actually Misses the Binding Hermes Bar (Plus High-ROI General Gaps)

Per [rules/RULES.md](../rules/RULES.md) and [rules/NOT-DOING.md](../rules/NOT-DOING.md), the binding performance bar is **`≤ 1.0×` Hermes** while protecting mobile `__TEXT` size ([LLP 0005.006](./0005.006-selective-aot-and-code-verification.rfc.md)). While `ibex3` and `ibex3-aot` already sweep Hermes 21/21 on Phase-0 workloads ([results-7engine-zen5-pgo.json](../bench/results-7engine-zen5-pgo.json)), **three real workloads currently miss or sit on the Hermes bar**, alongside high-leverage compute/call/concat gaps:

| Workload | `ibex3-aot` | `ibex3` (Interp) | **Hermes HBC 99** | `AOT ÷ Hermes` | Bun / Node | Verified Root Cause in Code |
|---|---:|---:|---:|---:|---:|---|
| **`exact3-spring`** (M5 Max Gate 1) | `17.74 ms` | `15.60 ms` | `8.80 ms` | **`2.02×` (MISS)** | `0.90 / 1.15 ms` | Two causes: (1) `Math.abs`/`sin`/`cos`/`exp` (builtin IDs 90/99/100/102) are missing from `dispatch_native.c::ibex_try_call_native_fast`, costing slow Rust calls per iter in BOTH interpreter and AOT; (2) inner loop ([gate1-exact3-bench.mjs:442](../bench/gate1-exact3-bench.mjs#L442)) has `out.length` (`GetLength`), 6 `Math.*` calls/iter, and `if (...) break;` — rejected by single-block `loop_opt.rs`. |
| **`exact3-sumtree`** (M5 Max Gate 1) | `31.06 ms` | `36.17 ms` | `22.60 ms` | **`1.37×` (MISS)** | `2.29 / 2.26 ms` | `splitSum(sums, n, before, after)` takes **4 args**, is loaded via `GetGlobalById("splitSum")`, and calls `Math.min` (blocked by `fast_leaf` 3-arg cap + uninlined `Math.min`), forcing full `CallFrame` dispatch inside `while (n < base)` ([gate1-exact3-bench.mjs:183-222](../bench/gate1-exact3-bench.mjs#L183-L222)). |
| **`j6-marked`** (Zen 5 / M5 Ultra) | `1.30 / 1.34 ms` | `1.02 / 1.02 ms` | `1.33 ms` | **`0.98×` (RAZOR)** | `0.30 / 0.18 ms` | `String.prototype.replace` ([string_es2024.rs:568](../crates/ibex-vm/src/string_es2024.rs#L568)) dispatches `RegExp.prototype[Symbol.replace]` = `builtin_regexp_symbol_replace` ([regexp_es2024.rs:341](../crates/ibex-vm/src/regexp_es2024.rs#L341)) — NOT `string_replace_regexp`! It converts the UTF-16 input (`—` em-dash) to `Vec<u16>`, allocates & roots a full JS Match Array per match in `results: Vec<RootHandle>`, then loops again calling `get_prop_result` + `get_string_substitution`. |
| **`k-saxpy-1m`** (M5 Max) | `90.22 ms` | `126.49 ms` | — | — | `3.90 / 7.80 ms` | `for (let i = 0; i < x.length; i++)` ([ibx-bench.mjs:233](../bench/ibx-bench.mjs#L233)): `analyze_typed_numeric_loop` rejects `GetLength` ([loop_opt.rs:495](../crates/ibex-aot/src/loop_opt.rs#L495)), falling back to fully boxed generic C; even when matched, `TypedNumericLoop` switches on `_ttk`, checks bounds, and does `double ↔ int32` per iter. |
| **`m-mandelbrot`** (M5 Max) | `28.72 ms` | `50.43 ms` | — | — | `5.11 / 5.66 ms` | Inner FP loop has `if (zr*zr + zi*zi > 4) break;` — single-block `loop_opt.rs` rejects any internal branch/label. |
| **`m-fib36`** (M5 Max) | `451.67 ms` | `466.48 ms` | — | — | `54.53 / 80.34 ms` | `fib(n)` is `(fib(n-1) + fib(n-2)) | 0` (bitwise-closed `int32` self-recursion), pushing 48M 64 B `CallFrame`s + `fp->regs` spills + indirect `aot_fn` calls. |
| **`m-call0..3` / `m-call-method`** (M5 Ultra) | `3.52–4.91 ms` | `4.44–9.59 ms` | `8.00–9.33 ms` (Zen 5) | `0.33–0.36×` | `0.24–0.38 ms` | Loop containing `Call*`/`CallProp0` cannot hoist invariant closure/PIC checks or unbox `i`/`s`. |
| **`m-alloc-obj4` / `m-alloc-concat` / `j4-schema`** (M5 Ultra) | `10.7 / 11.8 / 2.09 ms` | `18.1 / 18.2 / 2.71 ms` | `24.3 / 30.0 / 9.33 ms` (Zen 5) | `0.22–0.33×` | `1.89–5.76 ms` | Unfused `NewObjectWithBuffer`+`PutOwnBySlot`, dead `(a+b).length` allocation, pairwise `path + "." + k` string concats. |

*Benchmark hygiene findings:* (1) [bench/run.mjs:258-265](../bench/run.mjs#L258-L265) labels `bun build --compile` (JSC+JIT) as `bun-aot`; (2) `bench/run.mjs:61` defaults `ibex3-aot` to non-PGO `libibex_aot_rt.a` even when `ibex3` interpreter is PGO-built, biasing runtime-bound workloads (`j3`, `j6`).

---

## 2. Prior-Art Compiler Survey & Transfer Matrix

### 2.1 Bun AOT (`bun compile` / `Source/JavaScriptCore/aot`)
- **Borrow:** (1) Verified pristine intrinsic immutability (`VM_FLAG_MATH_PRISTINE_LOCKED` + GC-rooted `vm->math_obj` → inline `Math.*` without watchpoints — **never** bypassing `proto_epoch` on untraced `Pic4` holders!), (2) write-barrier elision strictly inside GC-free upfront-reserved fast nursery allocation arms, (3) `--aot-explain` structured optimization diagnostics.
- **Skip:** Custom x64/arm64 `machine/` backend (Clang `-O3` already delivers superior NEON/AVX2 vectorization), conservative stack GC scanning (breaks `ibex3`'s precise compacting GC & `IBS0` snapshots), whole-program heavyweight lattice where local/SCC proofs suffice.

### 2.2 `scriptc` (Vercel Labs)
- **Borrow:** `SC61xx`-style actionable optimization blocker diagnostics (`--aot-explain-json`) and `clang -x c -` stdin piping (already proven in `ibex-ts`).
- **Skip:** `tsc` frontend (Oxc runs at ~1.5M LOC/s), ARC + cycle collector (`ibex-ts` beat `scriptc` `5.3×` on `k-union-ast`), uncatchable OOB traps on dynamic JS arrays, and **SCC-partitioned `.o` caches** (dense `.ibc` string/template/function IDs renumber on edit, killing cache reuse, and TU splitting breaks cross-function Clang inlining!).

### 2.3 Static Hermes (`shermes`), Dart AOT (TFA), Perry (`perryts`) & Porffor
- **Borrow:** Dart TFA's **dual entry points** strictly for pure `may_gc == false` numeric / bitwise-closed `int32` recursive & leaf functions (`ibex_aot_num_*` / `ibex_aot_i32_*`), Porffor's lazy `this` awareness, and Perry's clean `TOP` escape boundary.
- **Skip:** Gradual checked-cast TypeScript inside `ibex-aot` (5/5 panel consensus: keep `ibex-aot` `.ibc`-driven and let `ibex-ts` own the statically typed tier).

### 2.4 LuaJIT (Mike Pall)
- **Borrow:** The **semantic wins** of `NARROW` (proven signed `int32_t` / unsigned `uint32_t` induction variables & bitwise chains, preserving `-0.0`), `ABC` (preheader affine array bounds guards + deduplicated `restrict` disjointness checks), preheader invariant hoisting (`.length`, concrete TypedArray element kind, backing pointers, invariant `fast_leaf` callees), and `CAT` fused multi-operand string concatenation.
- **Skip:** Rebuilding LuaJIT's custom SSA `FOLD`/CSE/full-peeling middle-end in front of Clang `-O3` (Clang already does SSA, GVN, CSE, LICM, and SIMD once we unbox loops and hoist invariants into typed C locals!), general `SINK` with cold rematerialization snapshots (0% hit on cited escaping workloads; severe GC-rooting complexity), and `Shape::hook_mask` (Rust-only `Shape` table cannot prove prototype-chain absence from C).

---

## 3. Pass 1 Weighted 5-Seat Panel Convergence (`Neon > Fable > Astra > Opus > Grok`)

Verbatim reviews recorded in `llp/reviews/0018-aot-compiler-techniques.{neon,fable,astra,opus,grok}.md`:

| Fork / RFC | Neon (w1) | Fable (w2) | Astra (w3) | Opus (w4) | Grok (w5) | Settled Revision |
|---|---|---|---|---|---|---|
| **Fork A (`0018.005` TS?)** | **No** (92%) | **No** (85%) | **No** (95%) | **No** (85%) | **No** (88%) | **5/5 NO:** Keep `ibex-aot` `.ibc`-driven; `ibex-ts` owns typed tier. |
| **Fork B (`0018.000` Direct ABI)** | **Amended B1** (91%) | **Amended B1** (75%) | **Framed / Amended B1** (98%) | **Lazy-frame B2** (70%) | **B1 fuel** (80%) | **Amended B1 (4/5):** 4-way `VM_FLAG_FAST_DIRECT_OK` bit in `VmState::pad2` (unlimited fuel + no deadline + no `InterruptHandle` + no `ProfilerSink`), `may_gc==false`, non-allocating `DISPATCH_STACK_OVERFLOW` sentinel, `i32`+`f64` pure numeric recursion, 4-arg `fast_leaf`; **drop boxed direct ABI**. |
| **Fork C (`0018.003` RegExp)** | **C1 UTF-16+Latin-1** (95%) | **C1 only** (85%) | **C1 UTF-16+Latin-1** (98%) | **C1 placement** (75%) | **C1 only** (90%) | **5/5 C1 ONLY:** Unified UTF-16 + Latin-1 streaming `replace` + generalized prefix/negated-class fast scanner in `ibex-vm/src/regexp_fast.rs`. |
| **Fork D (`0018.002` `SINK`)** | **Cut SINK** (89%) | **Cut SINK** (80%) | **Cut SINK** (93%) | **Cut SINK** (85%) | **Cut SINK** (88%) | **5/5 CUT `SINK` & §2.5:** Keep upfront-reserved fused literal init, own-slot forwarding, `(a+b).length` peephole, 3-part fused concat. |
| **`0018.003` `proto_epoch` / `hook_mask`** | **Fix `proto_epoch`** | **Cut both** | **Cut both** | **Cut both** | **Cut both** | **Keep `proto_epoch` on all PICs (GC moves frozen holders!); cut `Shape::hook_mask`; keep locked `Math.*` via GC-updated `VmState::math_obj`.** |
| **`0018.001` Mechanism** | **Lean CFG unboxer** (85%) | **Lean CFG unboxer** (80%) | **Keep** (89%) | **Lean CFG unboxer** (80%) | **Extend `loop_opt`** (86%) | **Lean bytecode-CFG multi-block loop unboxer feeding Clang `-O3`** (no redundant custom `FOLD`/CSE/peel SSA IR). |
| **`0018.004` Partitions** | **Cut §2.1** (86%) | **Cut RFC / keep explain** (75%) | **Keep** (86%) | **Cut §2.1** (80%) | **Cut §2.1** (80%) | **Cut SCC `.o` partitions (4/5); keep stdin piping (`-x c - -x none`), `select.rs` reuse, `--aot-explain(-json)`, and `bench/run.mjs` fixes.** |

### Pass 2 Verification Summary (`llp/reviews/0018-aot-compiler-techniques.{neon,fable,astra,opus,grok}.pass2.md`)

All 5 blind seats confirmed the Pass 1 architectural direction (`0018.004` `READY` 5/5) and caught concrete pre-implementation soundness & root-cause fixes now folded directly into `0018.000`–`0018.004`:
1. **`0018.003`:** Added Step 0 (`Math.abs/trunc/sin/cos/exp/fround` in `dispatch_native.c::ibex_try_call_native_fast` for BOTH interpreter & AOT), hooked streaming fast RegExp directly at `builtin_regexp_symbol_replace` (`regexp_es2024.rs:341`), fixed `\s+(.+)$` backtracking + `+1` overlap resume + Latin-1→UTF-16 widening, replaced raw `locked_down` with verified pristine `Math` bitmask + `RealmTemplate` sync + `IBEX_AOT_ABI_VERSION = 3` + `GetById`-PC guard ordering.
2. **`0018.001`:** Replaced cast TypedArray pointer derefs with `memcpy` (strict-aliasing & unaligned safe), banned `fast_leaf`/cage calls inside `restrict` helpers, required `TypedArray.props == 0` for `GetLength`, guarded `ABC` for 0-trip/non-integer `lim` + `uint32_t` IV + `js_to_i32`/`f64_to_u64`, added preheader `GetGlobalById` resolution (`Math`, `splitSum`), enforced `!has_alloc` + `budget > 1u` on hoisted `fast_leaf`, separated `DISPATCH_BUDGET` OSR suspension from guard bailouts, and restricted exit flushes to `live_in_at_pc`.
3. **`0018.000`:** Kept `DISPATCH_STACK_OVERFLOW` strictly internal to `ibex_aot_fn_{id}` (checking overflow before `--budget`, guarding `callee_fregs.max(1)` & `fp+1 < frames_end`, preserving `RangeError.stack` depth), eliminated mid-recursion replay bailouts & `Mul` wrapping, made `Vm::profiler` private with `profiler_attached: bool` + `sync_state()` refresh, and admitted ES-module `num_upvalues == 1` own-closure/cell self-calls.
4. **`0018.002`:** Deleted unsound standalone `pack_sv_noalloc` barrier elision, moved intervening numeric-op `< FIRST_TAG_BITS` checks before nursery bump (fixing `m-alloc-obj4` safepoint hazard), added `c != t1` aliasing guard in 3-part concat, defined real `MAX_STRING_LEN` in `string.rs` with small-length OOM-preserving cap, and tightened §2.2 unique-key + kill-set forwarding rules.

---

## 4. Revised 5-RFC Implementation Order (Hermes-Bar First, Strict `__TEXT` Discipline)

All five RFCs stay within `rules/RULES.md` (`<= 1,500` lines/file, 5 blocking checks, zero new crates in `Cargo.lock`, `14 / 15` working-set docs in `llp/current/`):

1. **[LLP 0018.003](./0018.003-lockdown-devirt-proto-hooks-and-aot-regexp.rfc.md)** — Lockdown `Math.*` Devirtualization (`VmState::vm_fast_flags` + rooted `math_obj`) & Unified UTF-16/Latin-1 Streaming Fast RegExp (`regexp_fast.rs`) *(Directly fixes `j6-marked` and unblocks `exact3-spring` & `exact3-sumtree`!)*
2. **[LLP 0018.001](./0018.001-aot-ssa-loop-ir-narrow-abc-peeling.rfc.md)** — Lean Bytecode-CFG Multi-Block Loop Unboxer (`GetLength`, Concrete Kind + `ABC` + `restrict`, Proven `i32`/`u32` Narrowing, `Math.*` & `fast_leaf` Hoisting) *(Directly crushes `exact3-spring`, `exact3-sumtree`, `k-saxpy-1m`, `m-mandelbrot`, and `m-call*`!)*
3. **[LLP 0018.000](./0018.000-aot-interprocedural-summary-and-direct-calls.rfc.md)** — Pure Numeric & `int32` Zero-Frame Recursion (4-Way Safe Gate + Sentinel Overflow) & 4-Arg `Math`-Capable `fast_leaf` *(Directly unblocks `exact3-sumtree`'s `splitSum` and crushes `m-fib36`!)*
4. **[LLP 0018.002](./0018.002-aot-alloc-barrier-elision-sinking-and-concat.rfc.md)** — Upfront-Reserved Fused Literal Init, Own-Slot Forwarding, Dead `(a+b).length` Peephole & Fused 3-Part String Concat *(Sound allocation & string wins for `m-alloc-*` & `j4-schema` with zero GC/OSR risk!)*
5. **[LLP 0018.004](./0018.004-aot-parallel-partitions-and-explain.rfc.md)** — Single-TU Stdin Clang Piping, `--aot-explain` / `--aot-explain-json` Diagnostics & Benchmark Hygiene *(Observability + `bench/run.mjs` `bun-compile`/`bun-aot` + PGO runtime parity!)*

---

## 5. Measured Release Results (2026-12-06)

All five RFCs (`0018.000`–`0018.004`) plus a root-cause fix uncovered via `--aot-explain` + `--stats-detail` (tagging `globalThis` with `SHAPE_FLAG_GLOBAL` and `GLOBAL_DICT_PROPERTY_THRESHOLD = 256` in `crates/ibex-vm/src/{shape.rs, intrinsics.rs}` so `globalThis` with ~62 builtins stays in fast `Pic4`-cached shape mode while keeping `DICT_PROPERTY_THRESHOLD = 64` for regular objects) were implemented and measured in release mode (`target/release/{ibex3,ibex3c,libibex_aot_rt.a}`, non-PGO):

| Workload | Baseline `ibex3` | New `ibex3` | Baseline `ibex3-aot` | **New `ibex3-aot`** | **AOT Speedup** | Hermes / Rust / Bun Ref |
|---|---:|---:|---:|---:|---:|---|
| `k-u8-16m` | 161.43 ms | 160.21 ms | 144.31 ms | **0.21 ms** | **687×** | Rust `-O3` 0.19 ms, Bun 4.43 ms |
| `k-saxpy-1m` | 126.49 ms | 119.29 ms | 90.22 ms | **3.14 ms** | **28.7×** | Rust `-O3` 2.55 ms, Bun 3.90 ms |
| `exact3-spring` | 15.60 ms | **8.96 ms** | 17.74 ms | **0.68 ms** | **26.1×** | Hermes 8.80 ms, Rust `-O3` 0.58 ms |
| `m-fib36` | 466.48 ms | 435.93 ms | 451.67 ms | **38.17 ms** | **11.8×** | Bun 54.53 ms, Node 80.34 ms |
| `j6-marked` | 1.02 ms | **0.10 ms** | 1.34 ms | **0.14 ms** | **9.6×** | Hermes 1.33 ms |
| `exact3-pair-b` | 5.67 ms | **3.64 ms** | 3.55 ms | **0.69 ms** | **5.1×** | Hermes 5.20 ms |
| `m-mandelbrot` | 50.43 ms | 47.94 ms | 28.72 ms | **5.99 ms** | **4.8×** | Rust `-O3` 5.07 ms, Bun 5.11 ms |
| `exact3-sumtree` | 36.17 ms | **22.81 ms** | 31.06 ms | **8.59 ms** | **3.6×** | Hermes 22.60 ms |
| `k-slab-scan` | 8.52 ms | 8.26 ms | 5.25 ms | **1.52 ms** | **3.5×** | — |
| `m-alloc-concat` | 11.50 ms | 11.50 ms | ~10.0 ms | **4.91 ms** (3.7M RSS) | **~2.0×** | Zero nursery alloc on dead `(a+b).length` |
| `k-union-ast` | 23.48 ms | 24.65 ms | 12.07 ms | **8.66 ms** | **1.4×** | — |

**Verification:** `cargo test -p ibex-aot` (26/26, incl. UBSan + `IBEX_GC_STRESS=1` + `--step-fuel 1` + release `aot_security_parity`), `cargo test -p ibex-vm -p ibex-inspect -p ibex-compile -p ibex-bc` (100% pass), `tests/conformance.mjs` (62/62), `tests/test262-core.mjs` (107/107), `cargo clippy --all-targets -- -D warnings` (0 warnings), `node scripts/caps.mjs` (all 7 caps pass), `node scripts/issue.mjs check` (pass), and `./ref-check` (0 errors in all `0018*` docs and modified code).
