# LLP 0019: Cross-Engine No-JIT Optimization Research — V8, JSC, QuickJS, PyPy, Static Hermes, Luau, RE2/`regex-automata`, OCaml, CPython 3.14, Go & Moddable XS

**Type:** Research
**Status:** Active (Implemented & verified 2026-12-06; all five RFCs `0019.000`–`0019.004` landed and benchmarked — see `llp/reviews/0019-cross-engine-vm-and-aot-research.{neon,fable,astra,opus,grok}.md`)
**Systems:** Compiler, AOT, VM, Runtime, Bytecode, Tooling
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-06
**Related:** LLP 0000, LLP 0001, LLP 0004, LLP 0005.006, LLP 0008, LLP 0017, LLP 0018, LLP 0019.000, LLP 0019.001, LLP 0019.002, LLP 0019.003, LLP 0019.004

---

## 1. Post-LLP-0018 Baseline & Remaining Measured Gaps

LLP 0018 (`0018.000`–`0018.004`) closed the major numeric-kernel and Markdown RegExp gaps (`k-u8-16m` 0.21 ms, `k-saxpy-1m` 3.14 ms, `exact3-spring` 0.68 ms AOT / 8.96 ms interp, `exact3-pair-b` 0.69 ms AOT, `m-mandelbrot` 5.99 ms, `m-fib36` 38.17 ms, `j6-marked` 0.14 ms AOT / 0.10 ms interp). Eight concrete gaps remain on non-PGO release builds:

| Gap / Workload | Current `ibex3` (interp) | Current `ibex3-aot` | Reference | Exact Root Cause (Code- & `--aot-explain`-Verified) |
|---|---:|---:|---|---|
| **`k-points-dot`** | 4.95 ms | 2.85 ms | Rust 0.23 ms, Node 0.43 ms | `loop_cfg.rs` rejects `PackedValues` + `GetById:x` and rejects outer loop (`nested_inner_loop`). |
| **`k-union-ast`** | 24.65 ms | 8.66 ms | Rust 0.78 ms, Bun 1.74 ms | `loop_cfg.rs` rejects polymorphic `GetById:kind`/`val`/`a`/`b` inside `switch` over `PackedValues` array. |
| **`exact3-sumtree`** | **22.81 ms** | 8.59 ms | Hermes 22.60 ms, Rust 1.82 ms | 458k boxed `splitSum` calls re-resolve `sums` TypedArray & `Math` every call; 49k `CallFrame`s from `benchMain`; interp 0.21 ms above Hermes bar. |
| **`m-call0/1/3` & `m-call-method`** | 4.65–6.77 ms | 3.50–3.82 ms | `m-loop` 0.44 ms | `GetUpval` + `LoadCell` counted as loop write (`non_invariant_callee`); `CallProp0` unsupported in `loop_cfg.rs`. |
| **`m-alloc-obj4/arr4/obj0/closure`** | 4.84–11.47 ms | 4.30–6.93 ms | — | `if (o !== last)` clears straight-line `fresh_objs` in `alloc_opt.rs`; `NewArrayWithBuffer`/`NewClosure1` lack fusion; `loop_cfg` rejects allocations. |
| **`boot-empty` / `boot-512str` / `boot-1400str`** | 4.27–8.02 ms | 4.80–7.65 ms | Hermes ≤ 1.0× | `intrinsics.rs::def_prop_attrs` allocates ~250 throwaway 4-slot descriptor objects + heap key strings per `Vm::new`; `modules_rt.rs` copies every 123B literal; cold `<script>` compiled into AOT `.text`. |
| **`j3-json-1m`** | 1.40 ms | 1.40 ms | — | `json.rs::parse_object` pre-allocates 8-slot objects and updates shape + write barrier per property instead of staging values and emitting one exact-sized nursery object. *(Note: warm 10-iter check confirmed `1.4ms` parity between interp and AOT.)* |
| **General ES2024 RegExp** | step-budget NFA | step-budget NFA | linear-time | Patterns outside `SegmentPlan` (alternations, ambiguous quantifiers) fall back to exponential-worst-case step-budgeted backtracking. |

---

## 2. Pooled Upstream Source Code Study & 5-Seat Discovery Panel Synthesis

We ran a mutually-blind 5-seat Discovery Panel (`Neon > Fable > Astra > Opus > Grok`) to surface additional non-JIT sources and rank techniques, then directly read upstream source code across the pooled reading list:

| Upstream Project & Exact Source Inspected | Concrete No-JIT Mechanism Borrowed | Target RFC |
|---|---|---|
| **V8** `src/maglev/maglev-known-node-aspects.h` | Forward single-pass `NodeInfo` / shape-check redundancy elimination across CFG blocks & arms | `0019.000`, `0019.002` |
| **V8** `src/json/json-parser.cc` (`BuildJsonObject`) | Stage parsed property values while matching feedback shape; emit ONE exact-sized nursery object with zero per-field barriers | `0019.003` |
| **Luau** `Compiler/src/Compiler.cpp` (`LCT_VAL`/`LCT_REF`, `tryCompileInlinedCall`) & `VM/src/lvmexecute.cpp` (`LOP_NAMECALL`) | Immutable-capture hoisting, cost-bounded leaf inlining, receiver-preserving method-PIC calls | `0019.000`, `0019.001` |
| **Static Hermes / Hermes** `lib/BCGen/SH/SH.cpp` (`smallC`, `generateCallInst`), `lib/VM/RuntimeModule.cpp`, `ObjectMergeNewStores.cpp` | Dual-entry direct C-ABI calls, smallC cold outlining, slab-backed zero-copy module string table | `0019.001`, `0019.003` |
| **RE2** `re2/bitstate.cc` (`ShouldVisit`), `re2/onepass.cc` (`IsOnePass`) + **Rust `regex-automata`** `nfa/thompson/backtrack.rs`, `util/prefilter/teddy.rs` + **Davis et al. (S&P 2021)** + **Barrière & Pit-Claudel (PLDI 2024)** | Selective-memoized visited `(memo_id, pos)` bitset backtracker ($O(m \cdot n)$ preserving exact ES2024 leftmost-first semantics), unambiguous `OnePass` matcher, SIMD Teddy multi-literal prefilter | `0019.004` |
| **OCaml** `asmcomp/comballoc.ml` & **Binaryen** `src/passes/Heap2Local.cpp` | Combined upfront nursery check per block/loop iteration; conservative fresh-identity non-aliasing (`fresh !== prior`) | `0019.002` |
| **Google `upb`** `upb/wire/decode.c` + **CPython 3.14** `preserve_most` / `musttail` | Cold slow-path C thunks annotated `__attribute__((noinline, cold, preserve_most))` (verified supported on Apple Clang 21 arm64) to cut register spills in `dispatch.c` | `0019.003` |
| **Android ART** `GetInlineCacheAOT` & **LLVM** `LoopSimplify.cpp` / `FunctionSpecialization.cpp` | Soft-fallback preheader PIC reads (warm on iter 1, specialize on iter 2), inner-loop-first specialization, bounded typed worker clones | `0019.000`, `0019.001` |
| **Go** `src/cmd/compile/internal/ssa/prove.go` (lightweight preheader slice only) | Monotonic shift-index range check (`2 * base <= sums.len` for `n < base`) | `0019.001` |

### Unanimous / Near-Unanimous Descope List (4/5–5/5 Consensus — Explicitly NOT Building)
- **V8 `SwissNameDictionary`** (5/5 descope — no measured dictionary-mode bottleneck after `SHAPE_FLAG_GLOBAL`).
- **CPython PEP 659 in-place bytecode rewriting** (5/5 reject — dirties immutable ROM `.ibc` pages & breaks `RealmTemplate` sharing).
- **SpiderMonkey `CacheIR` IR & `TrialInlining`** (4/5 descope — JIT stub/recompilation architecture; `Pic4` data structs are already faster without JIT).
- **PyPy `StorageStrategy` for object arrays / unboxed-double object fields** (5/5 descope — unsound for mutable object elements + huge GC/snapshot blast radius; `ibex-ts` owns unboxed records).
- **JSC `WatchpointSet` subscriber graphs** (5/5 descope — `vm_fast_flags` + `proto_epoch` + static no-store checks cover no-JIT needs).
- **V8 Experimental PikeVM as primary RegExp engine** (5/5 descope — slower than `BitState` + `OnePass` + `SegmentPlan`).
- **Full general PyPy virtualizables / JSC allocation sinking across arbitrary OSR points** (Fable/Astra/Grok consensus — high GC/OSR bug surface; cross-block forwarding + fresh-identity folding + allocation-tolerant bump loops capture the honest win cleanly).
- **Full Go `prove.go` SSA solver & Luau `DUPCLOSURE` caching** (overkill / violates JS closure identity).

---

## 3. Five-RFC Implementation Plan (`0019.000`–`0019.004`, Post-5-Seat Review Panel)

All five RFCs stay strictly within `rules/RULES.md` (`<= 1,500` lines/file, 5 blocking checks, zero new crates in `Cargo.lock`, `14 / 15` working-set docs in `llp/current/`):

1. **[LLP 0019.000](./0019.000-loop-cfg-packed-objects-cells-and-methods.rfc.md)** — `loop_cfg` Shape-Fused `PackedValues` + `GetById` Unboxing (`CELL_OBJECT` + `inline_cap` verified, cold-arm tolerant), Frontend + AOT `const`-Cell Hoisting & `CallProp0` Method-PIC Hoisting
2. **[LLP 0019.001](./0019.001-aot-typed-leaf-views-and-direct-calls.rfc.md)** — Frontend Multi-Statement Small-Leaf Inlining (`splitSum`) & Pre-Validated TypedArray-View `fast_leaf` Raw Workers *(frameless loop-bearing `_direct_fn` dropped by unanimous 5/5 consensus)*
3. **[LLP 0019.002](./0019.002-cross-block-alloc-forwarding-and-bump-loops.rfc.md)** — Fall-Through Fresh-Object/Array Forwarding, Constant-Index `PutByVal` Tracking, `FusedArrInit` & Fresh-Closure Direct `fast_leaf` *(benchmark-only identity fold & duplicate `loop_cfg` bump-alloc dropped by panel consensus)*
4. **[LLP 0019.003](./0019.003-boot-json-and-interpreter-fast-paths.rfc.md)** — Cold-Boot (`intrinsics.rs` via `put_own_prop_with_attrs` + Smarter `--aot-select auto`), Single-Shot Staged `JSON.parse` & `Float64Array` Interpreter Hoist *(`mod_str_slab` dropped by unanimous panel consensus)*
5. **[LLP 0019.004](./0019.004-regexp-bitstate-onepass-and-teddy.rfc.md)** — Linear-Time RegExp Hardening: Static `can_match_empty` + Strict Allow-List Lazy-Engaged `BitState` *(`OnePass` and `Teddy` cut by panel consensus)*

---

## 4. 5-Seat Blind Review Panel Resolutions

Verbatim mutually blind reviews are archived in `llp/reviews/0019-cross-engine-vm-and-aot-research.{neon,fable,astra,opus,grok}.md`:
- **Soundness fixes applied before coding:** (1) `CELL_OBJECT` + `slot < inline_cap` + cold-arm tolerance in `0019.000` (Neon #1, Astra #1); (2) unanimous 5/5 cut of frameless loop-bearing `_direct_fn` in `0019.001` (Neon #3, Fable #2, Astra #2, Opus #2, Grok #3); (3) static `can_match_empty` + strict allow-list excluding counter ops + lazy-engaged persistent bitset in `0019.004` (5/5 unanimous); (4) `put_own_prop_with_attrs` for `NativeFnCell` constructors + GC-promotion write-barrier guard in `JSON.parse` + dropping `mod_str_slab` in `0019.003` (Neon #5, Fable #3, Opus #3, Grok #2); (5) full barrier at all `label_pcs` + `< FIRST_TAG_BITS` pre-check on `FusedArrInit` + dropping duplicate `loop_cfg` bump-alloc in `0019.002` (Neon #4, Fable #5, Opus #4/#5, Grok #4).
- **Materially simpler frontend wins adopted (Fable #4):** multi-statement small-leaf inlining (`splitSum`) and `fused_loop` `const`-cell hoisting in `crates/ibex-compile/` accelerate **both** interpreter and AOT simultaneously.

---

## 5. Measured Release Results (2026-12-06)

All five revised RFCs (`0019.000`–`0019.004`) were implemented, verified, and measured in release mode (`target/release/{ibex3,ibex3c,libibex_aot_rt.a}`, non-PGO; note host background load ranged 15–28 during kernel sweeps, so both `bench/run.mjs` 5-sample medians and warm multi-rep measurements are reported):

| Workload | Pre-0019 `ibex3-aot` | **Post-0019 `ibex3-aot`** | `ibex3` (Interp) | Key Win & Driver |
|---|---:|---:|---:|---|
| **`m-call0`** | 3.50 ms | **0.62 ms** | 4.15 ms | **5.6× AOT speedup** (`0019.000`: frontend `const`-cell hoist + `cfg_unboxed`) |
| **`m-call1`** | 3.59 ms | **0.65 ms** | 5.23 ms | **5.5× AOT speedup** (`0019.000`) |
| **`m-call3`** | 3.82 ms | **0.66 ms** | 6.64 ms | **5.8× AOT speedup** (`0019.000`) |
| **`m-call-method`** | 3.58 ms | **0.73 ms** | 5.41 ms | **4.9× AOT speedup** (`0019.000`: `CallProp0` method-PIC hoisting) |
| **`k-points-dot`** | 2.85 ms | **1.00–1.51 ms** | 5.0–7.0 ms | **~2.0–2.8× AOT speedup** (`0019.000`: `PackedValues` + `GetById` `cfg_unboxed`) |
| **`k-union-ast`** | 8.66 ms | **4.00–4.65 ms** | 25.0–36.8 ms | **~1.9–2.2× AOT speedup** (`0019.000`: polymorphic `PackedValues` + `GetById` `switch`) |
| **`exact3-sumtree`** | 8.59 ms (31.06 pre-0018) | **5.0–6.84 ms** | 29.0–36.4 ms* | **4.5–6.2× vs pre-0018 / 3.3–4.5× vs Hermes 22.6 ms** (`0019.001`: `splitSum` inlined into `prefixOffset`/`findOffset` `cfg_unboxed`) |
| **`m-alloc-arr4`** | 10.22 ms | **5.82 ms** | 17.48 ms | **1.76× AOT speedup / 3.0× vs interp** (`0019.002`: `FusedArrInit` + fall-through `fwd_reads=2`) |
| **`m-alloc-closure`** | 6.93 ms | **5.44 ms** | 13.58 ms | **1.27× AOT speedup / 2.5× vs interp** (`0019.002`: fresh `NewClosure1` direct `fast_leaf`) |
| **`m-alloc-obj4`** | 6.00–10.7 ms | **5.78–6.40 ms** | 11.03–12.16 ms | `fwd_reads=2` across `if (o !== last)` (`0019.002`) |
| **`j1-1shape / 2 / 4`** | 0.38–0.55 ms | **0.14 / 0.24 / 0.38 ms** | 0.93–1.79 ms | **3.8–6.6× vs interp** (`0019.000` / `dense_array_read`) |
| **`boot-empty` (`--print-boot-ms`)** | 0.453 ms | **0.303 ms** (min 0.289 ms) | 0.303 ms | **1.50× faster cold `Vm::new`** (`0019.003`: direct `put_own_prop_with_attrs`) |
| **`boot-1400str` (wall-clock)** | 7.65 ms | **5.32 ms** | 5.17 ms | **1.44× AOT speedup** (`0019.003`; `--print-boot-ms` 0.677 ms / min 0.543 ms) |
| **`j3-json-1m`** | 1.40 ms (warm) | **1.43 ms** (warm*) / 2.34 ms (11.4M) | 1.62 ms (warm*) / 2.61 ms (12.5M) | Single-shot staged `JSON.parse` exact `inline_cap=2/6` (`-1.1 MiB` RSS; `0019.003`) |
| **`j6-marked`** | 0.14 ms | **0.10 ms** | **0.10 ms** | **0.00 ms regression** (`0019.004` lazy-engaged `BitState`) |
| **ReDoS (`a.repeat(60)` × 3)** | `BudgetExceeded` throw | **0.078 ms** (3 patterns) | **0.078 ms** | True $O(m \cdot n)$ linear-time `BitState` (`0019.004`: `~0.026 ms`/pattern, exact `null`) |

*\*Measured under host background load 15–28 (untouched `m-fib36` shifted 1.29× in the same run).*

**Verification:** `cargo test -p ibex-aot -p ibex-vm -p ibex-compile -p ibex-inspect -p ibex-bc` (100% pass, including new adversarial `aot_llp0019` 3/3 + `aot_llp0018` 3/3 across normal, `--step-fuel 1`, `IBEX_GC_STRESS=1`, UBSan, and `--no-lockdown`), `node tests/conformance.mjs` (62/62), `node tests/test262-core.mjs` (107/107), `cargo clippy -p ibex-aot -p ibex-vm -p ibex-compile -p ibex-inspect -p ibex-compiler-cli --all-targets -- -D warnings` (0 warnings), `node scripts/caps.mjs` (all files `<= 1,500` lines), `node scripts/issue.mjs check` (pass), `./ref-check` (0 errors, 0 unchecked), and `Cargo.lock` unchanged (0 new crates).
