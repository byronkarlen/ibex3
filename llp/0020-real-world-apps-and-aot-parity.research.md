# LLP 0020: Real-World JS/TS Application Performance & Selective AOT Parity

**Type:** Research
**Status:** Active (Implemented & verified across interpreter, AOT, UBSan, `IBEX_GC_STRESS=1`, `--step-fuel 1`, `--no-lockdown`, `IBS0` snapshots, Lean 4 verifier, Conformance 62/62, Test262-core 107/107, and all 10 real-world apps; verbatim panel reviews in `llp/reviews/0020-real-world-apps-and-aot-parity.{neon,fable,astra,opus,grok}.md`)
**Systems:** VM, Compiler, AOT, Bytecode, Runtime, Tooling
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-06
**Related:** LLP 0000, LLP 0001, LLP 0004, LLP 0005.006, LLP 0008, LLP 0018, LLP 0019, LLP 0020.000, LLP 0020.001, LLP 0020.002, LLP 0020.003, LLP 0020.004

---

## 1. Real-World App Baseline (`bench/real-apps.mjs`, 10/10 Passing)

While `LLP 0018` and `LLP 0019` closed numeric-kernel, call-loop, allocation, cold-boot, and ReDoS gaps (`k-u8-16m` 0.21 ms, `exact3-spring` 0.68 ms, `exact3-sumtree` 5–6 ms, `m-call0..3` 0.62–0.73 ms, `boot-empty` 0.30 ms, `j6-marked` 0.10 ms), profiling all 10 messy real-world JS/TS applications in [bench/real-apps.mjs](../bench/real-apps.mjs) (`--samples 2 --aot`, `--aot-select auto --aot-text-budget-kb 128`) reveals a 1.7×–4.2× gap to Node (V8 JIT) and broken AOT packing on large bundles:

| Real-World App | `ibex3` (Interp) | `ibex3-aot` (`auto/128K`) | Node (V8) | AOT Compiled | Verified `--stats-detail` Hotspots |
|---|---:|---:|---:|---:|---|
| `react-tsx-native` | 29.0 ms | 26.0 ms | 17.0 ms | partial | `ObjectKeys` 31k, `str+other` 12k, `gval` 5.6k, `RegExpCtor` 4.1k, `.children` `slow_put` 2.9k |
| `react-dom-ssr` (React 19) | 76.0 ms | 58.0 ms | 22.0 ms | partial | `str+str` 85.6k + `str+other` 12.5k, `ForInKeys` 21k, `RegExpExec` 18k, `TagArgumentsObj` 14k, `pic_full` 12.6k, `gval` 14k |
| `edge-api-hono` | 9.0 ms | 10.0 ms | 4.0 ms | partial | `ObjectDefineProp` 8k, `Promise`/`BoundCallback` 7.9k, `.toFixed` 1.2k, `slow_put` 3.8k on `new Context()` |
| `graphql-engine` | 65.0 ms | 78.0 ms | 22.0 ms | **0 / 1351** | `gval` 104k, `slow_get` 72k (`pic_cold` 43k, `pic_full` 8.2k), `ArrayMap` 23k, `construct(native)` 18.4k |
| `search-etl-minisearch` | 112.0 ms | 115.0 ms | 33.0 ms | 32.7 KiB | `gval` 90k, `ObjectAssign` 22k, `ObjectKeys` 20k |
| `css-linter-postcss` | 40.0 ms | 35.0 ms | 13.0 ms | partial | `gval` 64k, `pval` 20k, `RegExpTest` 15k, `str+str` 11k, `ArraySlice` 7.9k, `CallSuper` 4.8k |
| `prettier-format-js` | 185.0 ms | 256.0 ms | 44.0 ms | **0 / 2854** | `slow_get` 197k (`pic_full` 105k: `.type` 68k, `.length` 23k, `.node` 16k), `gval` 48k, `ObjectDefineProp` 37k, `get_len` 19k |
| `async-sse-pipeline` | 25.0 ms | 33.0 ms | 10.0 ms | **1 / 40 (85 KiB!)** | `PromiseResolve` 26k, `PromiseThen` 24k, `BoundCallback` 18k, `construct(native)` 18k, `ArrayShift` 4.9k |
| `protocols-msgpack-xml-csv` | 151.0 ms | 113.0 ms | 42.0 ms | partial | `get_len` 83k, `gval` 22k, `pval` 17k, `ObjectKeys` 20k, `StringReplace` 13k, `ArrayPush` 12.5k, `FunctionApply` 9k |
| `spatial-delaunay-rbush` | 60.0 ms | 54.0 ms | 22.0 ms | **2 / 133 (116 KiB!)** | `update` (50 KiB) & `_init` (50 KiB) ate entire 128 KiB cap; `orient2d`/`inCircle`/`quicksort`/`_legalize`/`RBush.search` left interpreted |

*Note on zero-function AOT parity:* An isolated back-to-back check on `prettier-format-js` (`ibex3` 161–164 ms vs 0-fn `.aot` 154–174 ms) confirmed no systematic runtime mismatch — the 185 vs 256 ms delta in the 2-sample sweep was host load jitter, while the actual bug is that Prettier and GraphQL compiled **0 functions (52 B `.text`)** and `bench/real-apps.mjs:1096` silently drops failing/mismatching AOT runs!

---

## 2. 5-Seat Discovery Panel Findings & Upstream Source Map (`Neon > Fable > Astra > Opus > Grok`)

All 5 blind seats inspected the live codebase and surfaced five severe latent bugs beyond the initial profile:
1. **Stale full-PIC trap + minor-GC cache wipe (`vm.rs:767,852`, `dispatch_obj.inc.c:61-128`, `slow.rs:539-543`, Opus G1/G2 + Fable #3):** Every minor GC bumps `proto_epoch`, invalidating prototype PICs even though old-gen prototypes did not move — and when a full `Pic4` has a stale prototype entry (`e->shape_id == sh`), `dispatch_obj.inc.c` never probes `mega_get`, and `slow.rs:539` never refreshes the stale slot in-place, locking that call site onto the Rust slow path permanently!
2. **8-byte pointer-alignment hash collapse (`dispatch_obj.inc.c:326,409`, `slow.rs:717,787`, Astra):** `((sh * 2654435761u) ^ (kptr * 40503u)) & 255u` preserves the 3 zero alignment bits of `kptr`, leaving only **32 of 256 buckets reachable** per shape — while raw-pointer comparison misses every content-equal sliced/dynamic string!
3. **Cold PICs skip `mega_get` + dict shapes never cache (`dispatch_obj.inc.c:66`, `object.rs:584,600`, Fable #2 + Grok):** `mega_get` is only consulted when `entries[3].shape_id != 0`, starving GraphQL's 43k `pic_cold` sites even when another site resolved the same `(shape, atom)`; dictionary shapes are never cached even with a mutation generation.
4. **AOT 50×–60× bloat + strict-prefix `break` (`emit.rs:260`, `select.rs:310,955`, all 5 seats):** `compact_ics` stays off for loop-bearing functions `<= 2048 B` (`parseSse` = 1,441 B bc → 85.18 KiB `.text`), `auto_select_manifest` caps candidates at 48 / 16 KiB bc, and `select.rs:955` hits `break` on candidate #1 (`> 128 KiB`), compiling **0 functions** on Prettier & GraphQL and only 2 giant functions on Delaunay!
5. **Lowering/builtin debt (`class.rs:119`, `es2024_wave2.rs:1010,1381`, `arguments.rs:19`, `resumable.rs:1322`, all 5 seats):** `define_class_prop` allocates a 4-slot descriptor `ObjectCell` + 4 `PutById`s + `ObjectDefineProp(262)` per class field on every `new` (45k calls); `builtin_for_in_keys` ignores `ShapeEnumCache` (21k calls); `cache_obj_len_shape` has 4 never-evicting slots (102k `get_len`); `arguments` unconditionally allocates + tags an arguments object (14k calls); `async`/`await` uses Babel-style JS closure shims + `BoundCallback` resolver pairs + throwaway child promises + `queue.shift()`.

| Upstream Mechanism Inspected | Concrete No-JIT Borrowing for `ibex3` | Target RFC |
|---|---|---|
| **JSC** `MegamorphicCache.h` + **V8** `stub-cache.{h,cc}` + **SpiderMonkey** `Caches.h` / `DictionaryShape` | 2-way associative global `mega_get`/`mega_put`, per-entry `proto_epoch`, content-hashed `by_val` using existing `StringCell.hash`, `dict_epoch` for dictionary shapes | `0020.000` |
| **Static Hermes** `lib/BCGen/SH/SH.cpp` (`smallC` OOL helpers) + **V8 Sparkplug** + **LLVM** `minsize` + **Android ART** skip-and-pack | Shared runtime-linked compact IC/op helpers in `libibex_aot_rt.a`, two-tier emission (`-O3` unboxed loops/leaves vs compact OOL general code), density-ranked skip-oversized knapsack packing | `0020.001` |
| **QuickJS** `OP_define_field` / **V8** `DefineNamedOwnIC` + **JSC** `ObjectAllocationProfile` + **Hermes** `GetArgumentsLength`/`GetArgumentsPropByVal` | IC-backed `DefineOwnById` (zero descriptor alloc), static constructor inline-cap sizing, `ForInKeys` on `ShapeEnumCache`, non-escaping `arguments` scalarization | `0020.002` |
| **Hermes** `BufferedStringPrimitive` + **CPython** `unicode_concatenate` + **V8** `SmiToString` | Lift existing O(1) `StringExternalCell` tail-append into C via `VmState::ept_used_lens` + stack `int32` decimal append | `0020.003` |
| **V8** `builtins-async-function-gen.cc` ("Faster async functions and promises") + **QuickJS** `JSAsyncFunctionData` | Internal `AsyncStart`/`AsyncAwait` builtins with `child = NULL` direct resume reactions (zero `BoundCallback` / throwaway child promise) + head-indexed `AsyncGenerator` queue + packed `Array.map` | `0020.004` |

### Unanimous 5/5 Descopes (Explicitly NOT Building)
- **ConsString / Rope strings** (5/5 reject — breaks flat `str_raw_view`, SIMD/RegExp C paths, `--step-fuel 1` honest accounting, and `IBS0`; lifting `StringExternalCell` tail-append to C captures the win cleanly).
- **Raising `--aot-text-budget-kb` above 128 KiB** or **widening per-site `Pic4` beyond 4 entries** (5/5 reject — breaks mobile size discipline; fix density + packing + global 2-way caches instead).
- **Caching raw `HeapPtr32` across GC without invalidation or persisting caches into `IBS0`** (5/5 reject — unsound under copying GC & snapshot relocation).
- **Synchronous `await` elision** or **un-metered native callback loops** (5/5 reject — violates ES2024 microtask tick order & `--step-fuel 1`).
- **In-place `.ibc` quickening** or **lowering class fields to plain `PutById`** (5/5 reject — dirties shared ROM / breaks prototype setter non-invocation semantics of `DefineOwnProperty`).

---

## 3. Five-RFC Plan (`0020.000`–`0020.004`)

All 5 RFCs respect `rules/RULES.md` (`<= 1,500` lines/file via clean feature splits, 0 new Cargo crates, 5 blocking checks, `14 / 15` working-set docs in `llp/current/`):

1. **[LLP 0020.000](./0020.000-unified-gc-resilient-property-and-length-caches.rfc.md)** — Stale-PIC In-Place Refresh, `has_nursery_proto_pic` Minor-GC Survival, 2-Way `MegaGet`/`MegaPut` + Epoch-Guarded `PIC_ADD_INLINE`/`PIC_ADD_OVERFLOW`, Exact-FNV1a Content-Hashed 2-Way `ByVal`, Evicting `obj_len_cache`, `SYNTH_SHAPE_NUMBER`, and Prototype-Clean Array `idx == len` Append *(`dict_epoch` deferred until post-Wave-3 counters)*
2. **[LLP 0020.001](./0020.001-compact-two-tier-aot-and-density-packing.rfc.md)** — Two-Tier AOT via Existing `emit.rs` Compact Switches (`frame_backed` + `use_ool_helpers` + `compact_ics` + `minsize`), Single Shared `dispatch_ic.c`, Estimated-Size Pre-Filtered Density Packing (`break -> continue`) & Loud AOT Parity Verification *(separate `emit_compact.rs` & duplicate `dispatch_aot_helpers.c` cut)*
3. **[LLP 0020.002](./0020.002-class-fields-constructor-slack-forin-and-arguments.rfc.md)** — IC-Backed `DefineOwnById` Class Fields (`PROP_DEFAULT`-only own hit), Static Constructor Inline-Cap Sizing, `ForInKeys` via `ShapeEnumCache` & `LoadArgCount` / Untagged Numeric-Index `arguments` *(unsound `GetFrameArg` cut 5/5)*
4. **[LLP 0020.003](./0020.003-zero-ffi-c-string-append-and-int-concat.rfc.md)** — Zero-FFI C `StringExternalCell` Unique-Tip Tail-Append (Single-Source `ext_used_lens` + `T1b` `ept_resolve_owned_string_mut` + `tb_a == tb_b` + `MAX_STRING_LEN`) & UBSan-Safe `str + int32` Formatting
5. **[LLP 0020.004](./0020.004-native-async-await-and-packed-array-map.rfc.md)** — Non-Reentrant Leaf-Builtin `async`/`await` Trampoline (`is_promise_ctor_clean`), Head-Indexed `AsyncGenerator` Queue & Hole-Safe Packed `Array.prototype.map`

---

## 4. 5-Seat Blind Review Panel Resolutions (`Neon > Fable > Astra > Opus > Grok`)

Verbatim mutually blind reviews are archived under `llp/reviews/0020-real-world-apps-and-aot-parity.{neon,fable,astra,opus,grok}.md`. All 5 seats converged on the exact same direction and caught concrete soundness bugs folded directly into `0020.000`–`0020.004`:
1. **`0020.002` §2.4 (5/5 unanimous):** Cut `GetFrameArg` (locals start at `num_params` in `lower.rs:139`, clobbering surplus args); ship `LoadArgCount` for `.length`-only functions + untag `NewRestArray` for provably numeric-indexed non-escaping `arguments`.
2. **`0020.004` §2.1 (5/5 unanimous):** Deleted re-entrant `AsyncRun`/`BoundCallback` sketch (`--step-fuel 1` cannot pause inside `nested_rust_depth`); committed strictly to the non-reentrant leaf-builtin JS trampoline gated on `props == null && proto == promise_proto && is_promise_ctor_clean(vm)` (ES2024 `v.constructor === %Promise%`, NOT `is_promise_then_clean`); preserved `SmallValue::EMPTY` holes + GC-root reloads in `Array.prototype.map`.
3. **`0020.003` (Astra #1, Neon #5, Grok #2, Opus #96):** Replaced `ExternalPayload.used_len` completely with lockstep `Heap::ext_used_lens` (initialized to `data.len()` on `IBS0` restore), validated both pointer and watermark from ONE `ept_resolve_owned_string_mut` GC-only EPT lookup (`T1b` arbitrary-cage-bytes safe), restricted C tail-append to `tb_a == tb_b` + `MAX_STRING_LEN`, and added UBSan range/unsigned-magnitude guards for `str + int32`.
4. **`0020.000` (all 5 seats):** Replaced old-gen-only proto caching with `has_nursery_proto_pic` (zero cold window on `< 4 MiB` apps), guarded `slow.rs` `by_val` publication with `gc_reloc_epoch`, cleared `by_val_*` across all 3 GC entry points (`alloc_gc`/`alloc_external_gc`/`alloc_str`), stamped `proto_epoch` on all `PutById`/`mega_put`/`by_val_put` add entries, packed `inline_cap` in `PIC_ADD_OVERFLOW` and slow-pathed `ov_off == 0`, kept `StringCell.hash` as exact `fnv1a_bytes` with `str_off >= TEMPLATE_END`, gated `idx == len` array append on `is_array_proto_clean`, fixed `ClosureCell` `.length` spec-length/module checks, and deferred `dict_epoch`.
5. **`0020.001` (Neon #4, Fable #5, Astra #5, Opus #4):** Reused `emit.rs`'s existing `frame_backed` + `use_ool_helpers` + `compact_ics` + `__attribute__((minsize))` (no 3rd emitter, no duplicate `dispatch_aot_helpers.c`), pre-filtered `select.rs` candidates by estimated `.text` before Clang measurement, reported runtime-helper `.text` honestly, and kept `fuel_budget_left` + `cage` reload explicit on compact helpers.

---

## 5. Measured Results & Verification (`Status: Active`)

### 5.1 Real-World Apps (`node bench/real-apps.mjs --samples 3 --aot`, 10/10 Passing Loud Parity)

| Real-World App | Baseline Interp | **Active Interp** | Baseline AOT | **Active AOT** | AOT Compiled (`128 KiB` cap) | Key Slow-Path Reductions |
|---|---:|---:|---:|---:|---:|---|
| `react-tsx-native` | 29.0 ms | **18.0–25.0 ms** | 26.0 ms | **19.0–22.0 ms** | packed | `str+other` 12.1k → **0**, `gval` 5.6k → **402**, `get_len` → **0** |
| `react-dom-ssr` (React 19) | 76.0 ms | **41.0–43.0 ms (-45%)** | 58.0 ms | **39.0–49.0 ms** | **36 / 775** | `str+str` 85.6k → **8.3k**, `str+other` 12.5k → **0**, `pic_full` 12.6k → **108**, `TagArgumentsObj` 14k → **0**, `gval` 14k → **493** |
| `edge-api-hono` | 9.0 ms | **5.0–6.0 ms (-39%)** | 10.0 ms | **5.0 ms (-50%)** | packed | `ObjectDefineProp` 8k → **85**, `BoundCallback` 7.9k → **360**, `slow_put` 3.8k → **1.18k** |
| `graphql-engine` | 65.0 ms | **57.0–58.0 ms (-12%)** | 78.0 ms | **58.0–61.0 ms (-22%)** | **0 → 15 / 1351** | `gval` 104k → **68.7k**, `get_len` → **0** |
| `search-etl-minisearch` | 112.0 ms | **108.0–132.0 ms** | 115.0 ms | **100.0–110.0 ms** | packed | `get_len` → **0** |
| `css-linter-postcss` | 40.0 ms | **32.0–36.0 ms (-15%)** | 35.0 ms | **32.0 ms** | packed | `str+str` 11k → **60**, `str+other` 3.8k → **0** |
| `prettier-format-js` | 185.0 ms | **155.0–159.0 ms (-15%)** | 256.0 ms | **158.0–160.0 ms (-38%)** | **0 → 21 / 2854** | `slow_get` 197k → **85.7k**, `pic_full` 105k → **20.3k**, `ObjectDefineProp` 37k → **701**, `get_len` 19k → **6** |
| `async-sse-pipeline` | 25.0 ms | **10.0–11.0 ms (-58%)** | 33.0 ms | **11.0–12.0 ms (-65%)** | **1 → 12 / 40** (`parseSse` 85→27 KiB) | `PromiseThen` 24k → **0**, `BoundCallback` 18k → **0**, `construct(native)` 18k → **0**, `ArrayShift` 4.9k → **0** |
| `protocols-msgpack-xml-csv` | 151.0 ms | **70.0 ms (-54%)** | 113.0 ms | **71.0 ms (-37%)** | packed | `gval` 22k → **6.2k**, `pval` 17k → **2.9k** |
| `spatial-delaunay-rbush` | 60.0 ms | **39.0 ms (-35%)** | 54.0 ms | **42.0–45.0 ms (-19%)** | **2 → 13 / 133** | Packed hot loops (`render`, `estimate`, `_build`, `quickselect`, `_legalize`, `find`, `findItem`) under 128 KiB |

### 5.2 Verification & Zero-Regression Gates
- **Canonical kernels (`node bench/run.mjs --samples 3`):** zero regression (`j7-u8-16m` 1.37 ms vs Node 6.70 ms, `j1-1shape`/`j1-2shape` 0.14 ms, `j3-json-1m` 1.40 ms, `j6-marked` 0.10 ms, `m-loop` 0.30 ms, `m-call0..3` 0.62–0.70 ms, `ibex3` binary 2.15 MiB).
- **Adversarial & Workspace Verification:** [aot_llp0020.rs](../crates/ibex-aot/tests/aot_llp0020.rs) (5/5 passing with UBSan, `IBEX_GC_STRESS=1`, `--step-fuel 1`, `--no-lockdown`, and `IBS0` snapshot round-trip), full `cargo test` across `ibex-heap`, `ibex-bc`, `ibex-compile` (75/75), `ibex-vm` (incl. `lean_differential` 4/4 + `llp0015_hardening` 9/9 + `llp0015_fuzz` 4/4), `ibex-inspect` (7/7), `ibex-aot` (34/34), strict `cargo clippy --all-targets -- -D warnings` (0 warnings), `tests/conformance.mjs` (62/62), `tests/test262-core.mjs` (107/107), Lean 4 `lake build` + Verus spec sync, `./ref-check`, `node scripts/caps.mjs`, and `node scripts/issue.mjs check`.
