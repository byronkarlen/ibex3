# LLP 0021: Real-World Builtins, Symbol/Dict Keyed Access & PGO AOT Parity

**Type:** Research
**Status:** Active (Implemented & verified across interpreter, auto AOT, `.folded` PGO AOT, UBSan, `IBEX_GC_STRESS=1`, `--step-fuel 1`, `--no-lockdown`, `RealmTemplate` reset, Conformance 62/62, Test262-core 107/107, `aot_llp0021` 4/4, `aot_llp0020` 5/5, `llp0015_hardening` 10/10, and all 10 real-world apps; verbatim panel reviews in `llp/reviews/0021-real-world-builtins-keyed-access-and-pgo-aot.{neon,fable,astra,opus,grok}.md`)
**Systems:** VM, Runtime, Compiler, AOT, Tooling
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-06
**Related:** LLP 0000, LLP 0001, LLP 0004, LLP 0015, LLP 0018, LLP 0019, LLP 0020, LLP 0021.000, LLP 0021.001, LLP 0021.002, LLP 0021.003

---

## 1. Post-Wave-3 Diagnostic Profile (`bench/real-apps.mjs`, 10/10 Passing)

Wave 3 (`LLP 0020`) cut real-world app runtimes by 15%–65% and fixed 128 KiB AOT packing across all 10 apps. Building `ibex3 --features inspect` and running `--stats-detail` (with new `gval_cats`/`pval_cats`/`glen_cats` histograms) plus deterministic `--fuel-profile` across the 7 heaviest apps exposed **four exact root causes** explaining the remaining `1.5×–4.2×` gap to Node (V8 JIT) and why selective PGO AOT regressed on large bundles:

| Real-World App | Post-Wave-3 Interp | Auto AOT (`128K`) | Baseline PGO AOT | Node (V8) | Verified Post-Wave-3 Hotspots (`--stats-detail` + `--fuel-profile`) |
|---|---:|---:|---:|---:|---|
| `search-etl-minisearch` | 108–132 ms | 100–110 ms | — | 26–29 ms | `gval=88k` (**`obj[sym]=67.0k`, `arr[other]=19.8k`** = 98.5%!), `ObjectAssign=21.7k`, `ObjectKeys=19.9k`, `RegExp.exec` |
| `graphql-engine` | 57–58 ms | 58–61 ms | — | 19–22 ms | `gval=68.7k` (**`obj[str]=61.4k`** proto/absent misses), `ArrayMap=22.7k`, top 8 fuel fns = 72% |
| `css-linter-postcss` | 32–36 ms | 32 ms | — | 9 ms | `gval=55k` (**`obj[sym]=27.0k`, `obj[num]=10.4k`, `dict[num]=8.7k`**), `pval=20k` (**`obj[sym]=9.6k`, `obj[num]=5.6k`, `dict[num]=4.7k`**), `RegExp.test`, `ArraySlice=7.9k` |
| `prettier-format-js` | 155–159 ms | 158–160 ms | **207 ms** (vs 170 interp) | 37–44 ms | `top_slow_get_id: .length=23.4k`, `gval=36.5k` (**`arr[other]=19.1k`, `dict[str]=9.6k`**), `RegExpTest=22.6k`, `ReflectGet=12.5k`, `ReflectApply=4.6k`, `ArrayAppendIterable=4.0k` |
| `protocols-msgpack-xml-csv` | 70 ms | 71 ms | — | 17–21 ms | **`glen_cats: obj_shape=82.8k`** (prototype `get length()` getter!), `ObjectKeys=20.1k`, `StringReplace=13.1k`, `FunctionApply=9.0k`, `ArrayAppendIterable=9.0k`, `ArrayJoin=5.3k` |
| `react-dom-ssr` | 41–43 ms | 39–49 ms | **69 ms** (vs 58 interp) | 16–22 ms | `slow_get` on functions (`.defaultProps=3.7k`, `.name=3.3k`, `.$$typeof=3.3k`, `.displayName=3.3k`), `RegExpExec=17.8k`, `FunctionCall=5.7k`, `ArrayJoin=3.5k`, `ObjectRest=1.9k` |
| `spatial-delaunay-rbush` | 39–55 ms | 42–61 ms | 55 ms | 13–14 ms | `ArraySlice=1.4k`, top 8 fuel fns (`_build`, `_step`, `_link`, `toBBox`, `search`, `intersects`) |
| `react-tsx-native` | 18–25 ms | 19–22 ms | — | 11–12 ms | `ObjectKeys=31.2k`, `ArrayJoin=3.7k`, `ObjectAssign=2.0k`, `ObjectRest=2.0k`, `ArrayReduce=864` |

---

## 2. Four-RFC Settled Plan (`0021.000`–`0021.003`)

All 4 RFCs respect `rules/RULES.md` (`<= 1,500` lines/file via clean module splits, 0 new Cargo crates, 5 blocking checks, `14 / 15` working-set docs in `llp/current/`):

1. **[LLP 0021.000](./0021.000-symbol-int-proto-byval-and-length-closure-caches.rfc.md)** — Symbol/Int `ByVal` & `Array[Symbol.iterator]` (`fast_array_valid_epoch`), `ByVal` Proto & Own-Only `dict_epoch` Caching, Safe `OP_GET_LENGTH` Getter Dispatch, Compiler `get_key` `.length` Lowering & `fn.props`/`mega_get` Function Lookups
2. **[LLP 0021.001](./0021.001-zero-ffi-c-object-array-reflect-and-regexp-builtins.rfc.md)** — Zero-FFI GC-Immune `ShapeKeysCache` (`atom_id` + `vm->atom_cells`), Lockdown-Safe C `Object.assign`, Fuel-Exact C `Array.{slice,join}`, `Reflect.get`, Plain-Object `Object.prototype.toString`, and Fuel-Exact Expanded C `RegExp.{test,exec}`
3. **[LLP 0021.002](./0021.002-object-rest-spread-super-and-packed-array-iterators.rfc.md)** — `RealmTemplate`-Safe `ObjectRest` Cache, `fast_array`-Guarded Bulk `ArrayAppendIterable` (`remember_container`), and Rooted Hole-Safe Packed `Array.prototype.{filter,reduce,some,find}` *(`CallSuper` stack-buffer cut 3/5)*
4. **[LLP 0021.003](./0021.003-pgo-hybrid-compact-loop-aot-and-fast-c-interp-seam.rfc.md)** — Fix `.folded` Native-Frame Parser Bug + Edge-Weighted Call-Graph PGO, Direct C AOT↔Interpreter Seam, AOT `ibex_try_fn_call_fast` Parity, and PGO Top-Function `Tier::Full` Promotion *(Hybrid Compact-Loop 3rd tier cut 3/5)*

---

## 3. 5-Seat Blind Panel Resolutions (`Neon > Fable > Astra > Opus > Grok · pass 1`)

Verbatim mutually blind reviews are archived under `llp/reviews/0021-real-world-builtins-keyed-access-and-pgo-aot.{neon,fable,astra,opus,grok}.md`. Every high-signal catch is folded directly into `0021.000`–`0021.003`:
1. **Deterministic Fuel Parity (5/5 unanimous — Neon #1, Fable #1, Astra #2, Opus #1, Grok #1):** Never mutate stale `vm->fuel_budget_left` inside `ibex_try_call_native_fast` and never diverge C vs Rust fuel costs! Pass live `uint32_t *budget_io` (or flush/reload) and charge the exact same cost (`1` step for `RegExpFastEntry` `kind ∈ {1..5}`, `0` for `join` with `len < 1024`, `0` for `ArrayAppendIterable`), bailing to Rust when `*budget_io <= 1`.
2. **Global No-Prototype-Put-Cache + `--no-lockdown` Invalidation Completeness (5/5 — Neon #2, Fable, Astra #5, Opus #2, Grok):** Enforce `!vm.shapes.is_proto(sh)` on **every** put cache (`PutById`, `mega_put`, `by_val_put`, `sym_val_put`); bump `proto_epoch` in `descriptor.rs:839-862` on any write to a `SHAPE_FLAG_IS_PROTO` object; gate `Array[Symbol.iterator]` & `ArrayAppendIterable` on `fast_array_valid_epoch` (rooting `array_values_fn` in `Intrinsics`); restrict `dict_epoch` caching strictly to own data slots (never `PIC_ABSENT`/`PIC_PROTO_*`) and update `ibex_rt_by_val_has_own`.
3. **`OP_GET_LENGTH` OOB Bug, Compiler `.length` Fix & Safe Function Lookups (5/5 — Neon #3, Fable #5, Astra #1, Opus #5, Grok #5):** Parameterize `ibex_try_push_getter_frame` on `call_len` with a dedicated `OP_GET_LENGTH` slow fallback (never jumping to 6-byte `L_call_getter_slow`) and bump `IBEX_AOT_ABI_VERSION = 5`; fix Prettier's 23.4k `.length` misses in 5 lines inside `ibex-compile` (`get_key(Key::Id)` → `GetLength`); keep `PIC_FN_NAME` gated on `CELL_CLOSURE` + `fn_id < vm->num_funcs` (`T1b`) + `!FLAG_FN_NAME_DELETED` + pre-normalized names, and add `mega_get` + `fn.props != 0` absent/proto lookups for React SSR.
4. **GC-Immune `ShapeKeysCache`, Lockdown-Safe `Object.assign` & Cut Redundant Work (5/5 — Neon #4, Fable #3/#4, Astra #4, Opus #5/Q1, Grok #2/#4):** Store pure `atom_id` arrays in `ShapeKeysCache` backed by GC-traced `vm->atom_cells` (zero heap pointers, zero GC thrash); check `Object.prototype` non-writable keys + per-instance `src_icap`/`tgt_icap` + nursery target in C `Object.assign`; drop redundant interpreter `Function.prototype.call` and `CallSuper` stack-buffer proposals; call `remember_container` on old-gen bulk `PackedValues` copies; clear `object_rest_cache` in `reset_from_template`.
5. **PGO AOT Root Causes & Simpler Architecture (4/5 — Neon #5, Fable #2, Astra, Opus #3/#4):** Fix `select.rs:375-378` `.folded` native-frame bug (profiler emits bare native names without `[native]`, discarding entire stacks!) and add edge-weighted callee propagation; wire `ibex_try_fn_call_fast` (`.call`/`.apply`) into AOT to close the exact interpreter-vs-AOT parity gap; keep `ibex_aot_dispatch_interpreted_c` (preserving `cfm->code == NULL` verification and unconditional `entry_fp` restore); drop the hybrid compact-loop 3rd tier in favor of promoting top PGO hot functions directly to `Tier::Full`!

---

## 4. Measured Results & Verification (`bench/real-apps.mjs --samples 3 --aot --pgo`, 10/10 Passing)

All 10 real-world applications pass with loud byte-exact output parity against Node across interpreter, `--aot` (`auto`, 128 KiB cap), and `--pgo` (`.folded` fuel profile, 128 KiB cap), with zero regressions on canonical `bench/run.mjs` (`boot-empty` 4.15 ms / 4.0 MiB RSS, `j7-u8-16m` 1.29 ms vs Node 7.34 ms & Bun 5.15 ms, `j6-marked` 0.10 ms, `m-loop` 0.31 ms):

| Real-World App | Pre-Wave-4 Interp | **Wave 4 Interp** | **Wave 4 Auto AOT** | Pre-Wave-4 PGO | **Wave 4 PGO AOT** | Node (V8) | Verified FFI / Slow-Path Elimination (`--stats-detail`) |
|---|---:|---:|---:|---:|---:|---:|---|
| `react-tsx-native` | 18–25 ms | **19.0 ms** | **18.0 ms** | — | **17.0 ms** | 11.0 ms | `Object.keys` `31.2k → 42` (-99.9%), `Array.join` `3.7k → 0` |
| `react-dom-ssr` | 41–43 ms | **40.0 ms** | **39.0 ms** | 69 ms | **39–42 ms** (-40%) | 16.0 ms | `RegExp.exec` `17.8k → <173` (-99%), `.name` `3.3k → 0`, `slow_call` -51%, `slow_get` -64% |
| `edge-api-hono` | 10 ms | **7.0 ms** (-30%) | **5.0 ms** (1.0× Node!) | — | **6.0 ms** | 5.0 ms | `slow_get` -69% (`.next`/`.return` `900 → 0`) |
| `graphql-engine` | 57–58 ms | **58.0 ms** | **63.0 ms** | — | **60.0 ms** | 20.0 ms | `.next` `4.7k → 0` |
| `search-etl-minisearch` | 108–132 ms | **97–103 ms** | **97–103 ms** | — | **100.0 ms** | 28.0 ms | `gval` `88k → 1.3k` (-98.5%), `obj[sym]` `67k → 3`, `Object.keys` `19.9k → 0`, `slow_get` 383 |
| `css-linter-postcss` | 32–36 ms | **29.0 ms** (-15%) | **30.0 ms** | — | **31.0 ms** | 10.0 ms | `gval` `55k → 1.76k` (-96.8%), `pval` `20k → 1.7k` (-91.5%), `Array.slice` `7.9k → 0` |
| `prettier-format-js` | 155–159 ms | **148–153 ms** | **151–153 ms** | 207 ms | **155–156 ms** (-25%) | 38.0 ms | `.length` `23.4k → 0`, `Reflect.get` `12.5k → 1.3k` (-89%), `dict[str]` `9.6k → 452` (-95%), GC `6 → 5` |
| `async-sse-pipeline` | 11 ms | **11.0 ms** | **11.0 ms** | — | **12.0 ms** | 3.0 ms | Parity preserved |
| `protocols-msgpack-xml-csv` | 70 ms | **63–65 ms** (-10%) | **64.0 ms** | — | **66–67 ms** | 23.0 ms | `get_len` `82.8k → 359` (-99.6%), `Object.keys` `20.1k → 0`, `Array.join` `5.3k → 0` |
| `spatial-delaunay-rbush` | 39–55 ms | **39–40 ms** | **40–41 ms** | 55 ms | **40–41 ms** (-26%) | 24.0 ms | `Array.slice` `1.4k → 407`, `.next`/`.return` `424 → 0` |

**Verification matrix:**
- `crates/ibex-aot/tests/aot_llp0021.rs`: 4/4 passed (UBSan, `IBEX_GC_STRESS=1`, `--step-fuel 1`, `--no-lockdown`, bit-exact bounded-fuel RegExp parity, `RealmTemplate` reset, mixed AOT/interp direct C seam, `.folded` parser, PGO 128 KiB text budget).
- `cargo test` across `ibex-value`, `ibex-heap`, `ibex-bc`, `ibex-compile`, `ibex-vm`, `ibex-aot`, `ibex-aot-rt`, `ibex-inspect`, `ibex-cli`: 100% pass (`aot_llp0020` 5/5, `aot_llp0019` 3/3, `aot_llp0018` 3/3, `aot_integration` 16/16, `llp0015_hardening` 10/10, `realm_template_differential` 5/5, `s0b_compliance` 7/7, `snapshot_regression` 7/7).
- `cargo clippy --all-targets -- -D warnings` across all 9 crates: 0 warnings.
- `node tests/conformance.mjs`: 62/62 passed; `node tests/test262-core.mjs`: 107/107 active passed.
- `./ref-check`, `node scripts/caps.mjs` (all source files `<= 1,500` lines), `node scripts/issue.mjs check`, and 0 changes to `Cargo.lock`.
