# LLP 0023: Bounded ASCII DFA RegExp, Zero-FFI `instanceof` & Truthiness, Offline PGO AOT Feedback, and Build-Time PGO Tuning

**Type:** Research
**Status:** Active
**Systems:** VM, RegExp, AOT, Inspect, CLI, Build
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-08
**Related:** LLP 0000, LLP 0001, LLP 0004, LLP 0005.004, LLP 0005.006, LLP 0015, LLP 0021.003

---

## 1. Zero-FFI `inline_truthy` and Shape-Keyed `InstanceOfCache`

### 1.1 Zero-FFI `inline_truthy` (`crates/ibex-vm/src/dispatch_abi.h`)
In `ibex3`'s NaN-boxing layout, all `PTAG_OBJECT` values (`>= PTAG_OBJECT`) are truthy, and among pointer tags below `PTAG_OBJECT` only `PTAG_STRING` (empty vs non-empty length check) and `PTAG_BIGINT` (`0n` vs non-zero) can be falsy. `inline_truthy` now returns `1u` directly for `v >= PTAG_OBJECT` and for any non-BigInt pointer tag, calling `ibex_slow_to_bool` strictly for `PTAG_BIGINT`.

### 1.2 16-Entry Shape-Keyed `InstanceOfCache`
Added a 16-entry `InstanceOfEntry` table (`VmState::instanceof_cache`, `sizeof(InstanceOfEntry) == 16`, bumping `IBEX_AOT_ABI_VERSION` from `2` to `3`) shared by both the C interpreter (`OP_INSTANCE_OF` in `dispatch_call.inc.c`) and AOT (`DecodedOp::InstanceOf` in `crates/ibex-aot/src/emit.rs`), implemented in `ibex_rt_instanceof_fast` (`crates/ibex-vm/src/dispatch_fast_w21.c`) and populated on fallback in `es2024_instanceof` (`crates/ibex-vm/src/object_es2024.rs`).

Soundness invariants enforced by `ibex_rt_instanceof_fast`:
- Accepts `CELL_CLOSURE` or non-`BoundCallback` (`bid != 160u`) `CELL_NATIVE_FN` whose `proto == vm->function_proto` and whose own-properties shape and `proto_epoch` match the cached entry (so any `Symbol.hasInstance` override or prototype mutation invalidates immediately).
- Checks `(lhs & PTAG_MASK) != PTAG_OBJECT` **before** reading `rhs.prototype`, preserving ES2024 evaluation order (`null instanceof C` returns `false` without invoking a `.prototype` getter).
- Reads live `rhs.prototype` from `props_off + 16 + proto_slot * 4` on every hit (so dynamic `C.prototype = newProto` reassignments stay sound without invalidating the shape entry).
- Walks up to 8 prototype hops in C and bails to `ibex_slow_instanceof` on deeper chains or any `CELL_PROXY` along the chain.
- Cleared via `caches_dirty & 2048` in `reset_from_template` and `clear_ephemeral_caches`.

---

## 2. Bounded ASCII DFA RegExp and 1-Pass Latin-1 `Symbol.split`

### 2.1 Bounded Subset-Construction ASCII DFA (`crates/ibex-vm/src/regexp_dfa.rs`)
Added a bounded lazy-safe ahead-of-time ASCII DFA compiler (`AsciiDfa`) attached to `CompiledRegExp` (`crates/ibex-vm/src/regexp.rs`) for capture-free, backreference-free, lookaround-free ASCII patterns without word boundaries:
- Hard caps: `<= 64` NFA bytecode instructions, `<= 128` DFA states, `<= 32` byte equivalence classes (128-byte class table + flat `u8` transition table). Patterns exceeding any cap compile with `dfa: None` and use the existing NFA engine.
- Memory accounting: `AsciiDfa::tracked_bytes()` is charged to `RegExpCache::tracked_bytes` under the `T2` auxiliary budget (`LLP 0015`).
- Simplified single-atom `extra == 1` (`Ast::Repeat` on consuming atoms with no captures, e.g. `/\r\n?/g`) to omit redundant `MarkProgress`/`CheckProgress` ops so CRLF line-splitting patterns compile directly to DFA.
- Wired into `exec_at_budgeted_with_scratch`, `test_at_budgeted_with_scratch`, and `exec_all_flat_budgeted_with_scratch` (`crates/ibex-vm/src/regexp_exec.rs`), gating `try_dfa_exec_all_latin1` on `step_budget >= hay.len().max(1)` so small fuel budgets abort deterministically.

### 2.2 1-Pass Latin-1 `Symbol.split` (`try_fast_split_latin1`)
Generalized `try_fast_split_latin1` to accelerate both `FastMatcher` and exact-end non-anchored `AsciiDfa` patterns in `string_split_regexp` (`regexp_js.rs`) and `builtin_regexp_symbol_split` (`regexp_es2024.rs`, guarded by `is_plain_fast_regexp_for_split`). Checks `vm.available_fuel()` before scanning, bails to the general ES2024 loop on zero-width matches (`ms == me`) or non-Latin-1 inputs, and charges deterministic runtime fuel.

---

## 3. AOT `CallBuiltin` Parity and Anonymous Profile Selector Fix

- **AOT `CallBuiltin` parity (`crates/ibex-aot/src/emit.rs`):** Closed remaining fast-path gaps between `dispatch_call.inc.c` and AOT emission:
  - `402` (`PrivateBrandGet`, `argc == 2`) -> `ibex_try_private_brand_get`
  - `407` (`ObjectRest`, `argc` in `2..=4`) -> `ibex_try_object_rest_fast`
  - `503` (`SetGeneratorProto`, `argc == 1`) -> `ibex_try_set_generator_proto_fast`
  - `572` (`AwaitPromiseThen`, `argc == 3`) -> `ibex_try_await_promise_pending_fast`
  - `250` (`Reflect.get`) and `574` (`Object.assign` spread) added to the `ibex_try_call_builtin_extra` arm.
- **`<anonymous>` `.cpuprofile` matching & fast large-profile planning (`crates/ibex-aot/src/select.rs`, `crates/ibex-aot/src/lib.rs`):**
  - Fixed `is_anonymous_raw_name` to recognize `raw_name == "<anonymous>"` alongside `"<arrow>"` and empty names so anonymous functions in `.cpuprofile` manifests match by line number.
  - Added weight-ordered candidate pre-capping (when `cand_count > 48` under a `__TEXT` budget), parallel snake-balanced sharded per-function size measurement (`measure_candidate_fn_sizes_parallel` when `cand_count > 24`), and bounded overshoot shedding (`ceil(len/2)` per step) while preserving exact single-object final budget verification—cutting `--aot-select <cpuprofile> --aot-text-budget-kb 128` compile time on `react-dom-ssr` (519-frame profile) from ~150 s to `21.9 s` (`edge-api-hono`: `21.3 s`, `prettier-format-js`: `40.0 s`).

---

## 4. Offline PGO Shape and Callee Feedback

Implemented a zero-JIT offline profile-guided AOT feedback pipeline:
- **Export (`ibex3 --pgo-feedback <out.pgo>`, `--features inspect`):**
  - `Vm::write_pgo_ic_feedback` (`crates/ibex-vm/src/inspect_hooks.rs`) exports the module's `fnv1a64` content hash, verified function IDs, and site-level IC cardinality/kind codes (`1..=8`, never raw allocation-dependent `shape_id`s; synthetic shapes `>= 0x4000_0000` classify as `8`).
  - `Profiler` (`crates/ibex-inspect/src/profiler.rs`) adds `ProfilerConfig::record_calls` and bounded `call_targets` (`DEFAULT_MAX_CALL_TARGETS = 65_536`), recording same-module monomorphic `(caller_fn_id, call_end_pc) -> (callee_fn_id, hits)` edges via `write_pgo_call_feedback` even when CPU/fuel profiling are disabled.
- **Consume (`ibex3c --aot --aot-feedback <in.pgo>`):**
  - `crates/ibex-aot/src/pgo_feedback.rs` parses `.pgo` files and verifies `fnv1a64` hash match (ignoring mismatched feedback safely with a warning).
  - `crates/ibex-aot/src/emit_ic.rs` specializes `GetById` probes (`MonoOwnInline`, `DiOwnInline`, `PolyOwnInline`, `MonoProtoInline`, bounds-checked `MonoOwnOverflow`, `MonoAbsent`) and `PutById` (`MonoAddInline`), while outlining strictly `Cold` (unvisited) sites into compact helpers and excluding them from CSE. Runtime divergence falls through to `_cold_pic_get_extra` / `_cold_pic_put_poly` / slow paths with full dynamic validation.
  - `crates/ibex-aot/src/emit_call.rs` and `crates/ibex-aot/src/emit.rs` feed PGO monomorphic callees into guarded direct/fast-leaf AOT dispatch (`_cfid == TARGET && _cfm->aot_fn == {prefix}_fn_TARGET`), and `crates/ibex-aot/src/lib.rs` ranks `dispatch_leaves` by PGO callee hits when capped.

---

## 5. Build-Time PGO Upgrades and Rejected Experiments

### 5.1 Kept Build-Time PGO Upgrades (`bench/pgo-train.mjs`, `scripts/build-pgo.sh`)
- Added `--real-apps` / `--real-apps-dir <dir>` training support to `bench/pgo-train.mjs` and auto-detection in `scripts/build-pgo.sh` (controlled by `IBEX_PGO_REAL_APPS` / `IBEX_PGO_REAL_APPS_DIR`, Bash 3.2 `set -u` safe when empty).
- Added Rust LLVM PGO inliner tuning flags in `scripts/build-pgo.sh` step 3:
  `-Cllvm-args=-hot-callsite-threshold=1200 -Cllvm-args=-inline-cold-callsite-threshold=0`.

### 5.2 Empirically Rejected on `origin/main` (Not Shipped)
- **C Unity Build (`OUT_DIR/dispatch_unity.c` across 7 C dispatch files):** On `origin/main` (which now splits C fast paths across 7 files totaling ~8,500 lines), unifying all 7 files into one TU regressed 10-app totals both with PGO (`371 ms` unity vs `367 ms` split, `+1.1%`) and without PGO (`391 ms` unity vs `386 ms` split, `+1.3%`) due to over-inlining into `ibex_dispatch_c`. Reverted `crates/ibex-vm/build.rs` to separate C TUs.
- **Outlining `NonObjOrOther` ICs in non-compact hot functions:** Previously measured to regress synthetic-cell hot loops (`search-etl-minisearch`); only strictly `Cold` sites are outlined.

---

## 6. Empirical Benchmarks and Verification

### 6.1 PGO Build Ablation (10 Real-World Apps, 5-Sample Interleaved Median, Apple Silicon ARM64)
| Variant | 10-App Total | vs `origin/main` `StdInt` |
|---|---:|---:|
| `origin/main` `StdInt` (`030cf34`) | `433 ms` | baseline |
| New PGO (`IBEX_PGO_REAL_APPS=0`, tuned inliner) | `429 ms` | `-0.9%` |
| New PGO (`--real-apps`, default LLVM inliner) | `416 ms` | `-3.9%` |
| New PGO (`--real-apps` + `-hot-callsite-threshold=1200 -inline-cold-callsite-threshold=0`) | `408 ms` | **`-5.8%`** |

Cool-state 5-sample interleaved interpreter comparison: `origin/main` `StdInt` `393 ms` → new `StdInt` `386 ms` (`-1.8%`) → new `PgoInt` `367 ms` (**`-6.6%`**), binary size `2.78 MiB` stripped (`+3.48%` over `2.69 MiB` non-PGO).

### 6.2 End-to-End 5-Mode 10-App Interleaved A/B (5-Sample Median, Selective AOT `128 KiB` Cap)
All 5 modes verified identical checksum output on all 10 real-world apps (`aot_std` = `--aot-select auto --aot-text-budget-kb 128` + standard `libibex_aot_rt.a`; `aot_pgo` = adds `--aot-feedback <app.pgo>` + PGO `libibex_aot_rt.a`):

| Application | `main_std` | `new_std` | `new_pgo` | `aot_std` | `aot_pgo` | `aot_pgo` vs `main_std` | `aot_pgo` vs `aot_std` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `react-tsx-native` | 11 ms | 11 ms | 12 ms | 11 ms | 10 ms | -9.1% | -9.1% |
| `react-dom-ssr` | 33 ms | 33 ms | 31 ms | 34 ms | 32 ms | -3.0% | -5.9% |
| `edge-api-hono` | 7 ms | 7 ms | 7 ms | 7 ms | 6 ms | -14.3% | -14.3% |
| `graphql-engine` | 48 ms | 44 ms | 43 ms | 44 ms | 42 ms | -12.5% | -4.5% |
| `search-etl-minisearch` | 105 ms | 107 ms | 102 ms | 104 ms | 103 ms | -1.9% | -1.0% |
| `css-linter-postcss` | 27 ms | 28 ms | 26 ms | 26 ms | 25 ms | -7.4% | -3.8% |
| `prettier-format-js` | 108 ms | 107 ms | 102 ms | 109 ms | 101 ms | -6.5% | -7.3% |
| `async-sse-pipeline` | 11 ms | 10 ms | 10 ms | 10 ms | 10 ms | -9.1% | 0.0% |
| `protocols-msgpack-xml-csv` | 89 ms | 86 ms | 86 ms | 81 ms | 72 ms | -19.1% | -11.1% |
| `spatial-delaunay-rbush` | 48 ms | 48 ms | 46 ms | 47 ms | 45 ms | -6.3% | -4.3% |
| **TOTAL** | **487 ms** | **481 ms** | **465 ms** | **473 ms** | **446 ms** | **-8.4%** | **-5.7%** |

Repeat idle-CPU verification run showed identical scaling (`main_std 533 ms` → `new_pgo 507 ms (-4.9%)` → `aot_std 523 ms` → `aot_pgo 495 ms (-7.1% vs main_std, -5.4% vs aot_std)`).

### 6.3 Verification Checks
- `cargo test` across `ibex-value`, `ibex-bc`, `ibex-heap`, `ibex-compile`, `ibex-vm` (73/73 lib + all integration suites + `lean_differential` 4/4), `ibex-aot` (including `aot_llp0023` UBSan + `IBEX_GC_STRESS=1` + `--no-lockdown` + bounded/stepped fuel), `ibex-inspect` (9/9), `ibex-cli` (default & `--features inspect`), and `ibex-compiler-cli`.
- `cargo clippy --no-deps --all-targets -- -D warnings` on all 7 touched crates (0 warnings).
- `node tests/conformance.mjs`: 73/73 passed (both standard and PGO `ibex3`).
- `node tests/test262-core.mjs`: 107/107 active passed.
- `node bench/run.mjs`: 21/21 canonical workloads passed (`j6-marked`: `0.23 ms` on PGO `ibex3` and `ibex3-aot`).
- `./ref-check`, `node scripts/caps.mjs`, `node scripts/issue.mjs check`: all passed (`Cargo.lock` untouched).
