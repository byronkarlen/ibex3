# LLP 0022: Bounded DFA RegExp, Expanded Leaf Inlining, Offline PGO Feedback & Build-Time PGO

**Type:** Research
**Status:** Active (Implemented & verified across interpreter, PGO-built interpreter, auto AOT, `.folded` + `.pgo` PGO AOT, UBSan, `IBEX_GC_STRESS=1`, `--step-fuel 1`, `--no-lockdown`, `RealmTemplate` reset, Conformance 62/62, Test262-core 107/107, `aot_llp0022` 4/4, full workspace `cargo test` across all 10 crates, strict `cargo clippy --no-deps --all-targets -- -D warnings`, and all 10 real-world apps)
**Systems:** VM, Runtime, Compiler, AOT, Inspect, Tooling
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-07
**Related:** LLP 0000, LLP 0001, LLP 0004, LLP 0015, LLP 0018, LLP 0019, LLP 0020, LLP 0021

---

## 1. Scope & Non-Negotiable Invariants

Wave 5 (`LLP 0022`) systematically implemented, A/B-benchmarked, and verified zero-ISA-change, low-downside performance levers across the interpreter, compiler, AOT backend, and build pipeline — keeping only levers with empirical wins and reverting regressions.

All changes preserve every core invariant:
- **Zero `.ibc` bytecode ISA changes** (Lean 4 / Verus proofs intact), **zero JIT**, **zero new Cargo crates** (`Cargo.lock` untouched).
- **32-bit pointer-compressed cage**, generational copying GC, `IBS0` relocatable snapshots, deterministic resumable fuel (`--fuel` / `--step-fuel`), CapSec lockdown + `--no-lockdown`, and `T1b` containment (`LLP 0015`).
- **`IBEX_AOT_ABI_VERSION = 6`**, `VmState = 624 B` (adding `instanceof_cache: *const InstanceOfEntry`).
- All source files remain strictly `<= 1,500` lines (`node scripts/caps.mjs`).

---

## 2. Kept Levers (Pillars 1, 2, 4, 5, 6 & Zero-FFI Parity Fixes)

### Pillar 1 — Bounded ASCII DFA RegExp, Fast C/Rust RegExp Kinds & 1-Pass Latin-1 `Symbol.split`
- **Bounded ASCII DFA** (`crates/ibex-vm/src/regexp_dfa.rs`, `regexp.rs`, `regexp_exec.rs`, `regexp_bitstate.rs`): Compiles eligible captureless ASCII patterns (up to 64 NFA nodes / 64 DFA states) into a flat `[u8; 128]` transition table with first-byte bitmask skipping, deterministic step-budget accounting, and exact fallback for non-ASCII / lookaround / backrefs.
- **Expanded zero-FFI C RegExp fast paths** (`crates/ibex-vm/src/regexp_fast.rs`, `dispatch_native.c`): Added `/g`, `/y`, `/u`, `[class]+`, and `[class]|c1(?=c2)` fast-path kinds (`kinds 1..=7`) with exact `lastIndex` and fuel parity.
- **1-pass Latin-1 `RegExp.prototype[Symbol.split]`** (`crates/ibex-vm/src/regexp_es2024.rs`): Scans Latin-1 inputs in one pass using `RegExpFastPlan` / `AsciiDfa`, eliminating repeated `exec()` allocations on hot tokenizers (`search-etl-minisearch`, `css-linter-postcss`).

### Pillar 2 — Dictionary Absent Caching, Multi-Arg `Object.assign` & Zero-FFI `ForInKeys`
- **`PIC_DICT_ABSENT` + `dict_absent_epoch`** (`crates/ibex-vm/src/abi.rs`, `dispatch_abi.h`, `ic_cache.rs`, `object.rs`, `descriptor.rs`, `dispatch_ic.c`): Caches absent lookups on dictionary-mode objects across `Pic4`, `mega_get`, `by_val_get`, `by_val_has_own`, and `sym_val_get`, invalidated on dictionary property addition or prototype mutation.
- **2-shape multi-arg non-empty `Object.assign` transition cache** (`crates/ibex-vm/src/object_fast.rs`, `dispatch_native.c`, `ic_cache.rs`, `realm_template.rs`): Extends the zero-FFI C `Object.assign` fast path beyond empty targets to pre-populated targets with cached shape transitions (cleared on `RealmTemplate` reset).
- **Zero-FFI C `ForInKeys` (`bid = 568`)** (`crates/ibex-vm/src/dispatch_call.inc.c`, `dispatch_native.c`, `crates/ibex-aot/src/emit_ic.rs`): Reuses GC-immune `ShapeKeysCache` directly in C when `obj_proto_enum_clean_epoch == proto_epoch`.

### Pillar 4 — Expanded Safe Static Leaf Inlining & Zero-FFI C `InstanceOfCache`
- **Compile-time safe static leaf inlining** (`crates/ibex-compile/src/facts.rs`, `expr.rs`):
  - Decoupled `ConditionalExpression` (`? :`), `LogicalExpression` (`&&`, `||`, `??`), and `can_inline_leaf_stmts` from `!facts.dynamic_globals` (gating only `Math.*` / `Array.isArray` on `allow_math`).
  - Added unmutated `var`/`let`/`const` locals, `Unit::Arrow` bodies, safe global constants (`undefined`/`Infinity`/`NaN`), standard constructor `instanceof` (`Promise`, `Array`, `Error`, ...), `ChainExpression` (`?.`), hoisted nested `FunctionDeclaration`s, and TDZ-safe `const`/`let` arrows/function expressions (`facts.inline_after`, same-function post-declaration sites). Raised leaf budgets `24→36` / `40→48`.
  - Result: `spatial-delaunay-rbush` dropped `-23%` (`intersects`/`contains` inlined); `isPromise` (previously 11.4% of fuel) and `isObjectLike` disappeared from `graphql-engine.folded`.
- **Shape-keyed zero-FFI C `InstanceOfCache`** (`crates/ibex-vm/src/abi.rs`, `dispatch_abi.h`, `vm.rs`, `ic_cache.rs`, `dispatch_ic.c`, `object_es2024.rs`, `crates/ibex-aot-rt/src/lib.rs`, `crates/ibex-aot/src/emit.rs`):
  - 16-entry `InstanceOfEntry` cache (`rhs_props_shape`, `proto_epoch`, `proto_slot`, `flags`) populated when `Symbol.hasInstance` is default `FunctionHasInstance`, checking `(lhs & PTAG_MASK) != PTAG_OBJECT` before reading `rhs.prototype` live from `proto_slot` (preserving ES2024 `OrdinaryHasInstance` order, dynamic `Ctor.prototype` reassignment, and Proxy bailouts).

### Pillar 5 — Offline PGO Shape-Cardinality & Callee Feedback + AOT/VM Fast-Path Parity
- **Feedback export & consumption** (`crates/ibex-vm/src/inspect_hooks.rs`, `crates/ibex-inspect/src/profiler.rs`, `crates/ibex-cli/src/main.rs`, `crates/ibex-aot/src/pgo_feedback.rs`, `emit_ic.rs`, `emit.rs`, `lib.rs`, `select.rs`, `pgo.rs`, `crates/ibex-compiler-cli/src/main.rs`, `bench/real-apps.mjs`):
  - `ibex3 --pgo-feedback <out.pgo>` exports `# ibex-pgo-feedback v1`, `# hash=<fnv1a64>`, verified `fn` IDs, site-level `IcFeedbackKind` (`MonoOwnInline`, `DiOwnInline`, `MonoProtoInline`, `MonoOwnOverflow`, `MonoAbsent`, `Cold`, etc. — never raw runtime `shape_id`s), and monomorphic JS→JS `(caller_fn, call_end_pc) -> (callee_fn, hits)` edges.
  - `ibex3c --aot --aot-feedback <in.pgo>` validates the `.ibc` content hash, shrinks `GetById` probes to 1–2 entries, outlines `Cold` (0-hit) sites via shared `_compact_get_by_id_miss`, prioritizes hot callees in `dispatch_leaves`, and emits guarded direct fast-leaf / AOT calls with exact fallback.
  - Fixed pre-existing `<anonymous>` PGO selection bug in `select.rs` (`is_anonymous_raw_name`) and `pgo.rs` (skip `"(runtime)"` and line-less anonymous call-edge bonuses).
- **Zero-FFI VM & AOT parity fixes discovered during PGO profiling**:
  - `inline_truthy` (`crates/ibex-vm/src/dispatch_abi.h`): Made all objects, symbols, and host caps zero-FFI (`if (v >= PTAG_OBJECT) return 1u;`, only `PTAG_BIGINT` calls `ibex_slow_to_bool`), eliminating a major hidden FFI bottleneck across both interpreter and AOT.
  - AOT `CallBuiltin` parity (`crates/ibex-aot/src/emit_ic.rs`, `crates/ibex-aot-rt/src/lib.rs`): Added missing interpreter fast paths for `IterStep` (`576`), `ForInKeys` (`568`), `PrivateBrandGet` (`402`), and `CheckObjectCoercible` (`581`).
  - AOT `GetByVal` string indexing & `PIC_DICT_*` parity (`crates/ibex-aot/src/emit_ic.rs`, `crates/ibex-vm/src/dispatch_ic.c`): Added ASCII `str[i]` (`vm->ascii_chars`) fast path to `_compact_get_by_val` and `PIC_OWN_INLINE` / `PIC_DICT_INLINE` / `PIC_DICT_OVERFLOW` / `PIC_DICT_ABSENT` to AOT PIC helpers + `ibex_rt_mega_get`, cutting `search-etl-minisearch` PGO AOT from `167 ms` to `106–109 ms` (`-36%`) and `prettier-format-js` PGO AOT from `275 ms` to `155–172 ms`.

### Pillar 6 — Build-Time C+Rust LLVM PGO, Unity C Dispatch, Tuned Inlining & PGO `libibex_aot_rt.a`
- **`crates/ibex-vm/build.rs`**: Enabled single-TU C unity compilation (`OUT_DIR/dispatch_unity.c` including `dispatch_ic.c`, `dispatch_coll.c`, `dispatch_native.c`, and `dispatch.c` in order; opt-out via `IBEX_C_UNITY=0`), allowing Clang to inline hot C helpers across the 4 VM files (`-3.05%` on top of PGO across all 10 real apps).
- **`scripts/build-pgo.sh`, `bench/pgo-train.mjs` & `crates/ibex-aot/src/lib.rs`**:
  - Two-pass Clang frontend PGO (`dispatch_unity.c`) + Rust PGO (`-Cprofile-generate` / `-Cprofile-use` + `lto = "fat"`) trained across canonical/TS + all 10 real-world apps (`--real-apps`, configurable via `IBEX_PGO_REAL_APPS_DIR`, 38 runs total).
  - Tuned post-profile Rust LLVM inline thresholds (`-Cllvm-args=-hot-callsite-threshold=1200 -Cllvm-args=-inline-cold-callsite-threshold=0`): trimmed `target/pgo-release/ibex3` by `-132 KiB` (`3.18 → 3.05 MiB` stripped), kept warmed `boot-empty` at parity with `StdInt` (`3.46 ms` vs `3.43 ms`), and improved 10-app throughput another `-1.30%`.
  - Step 3 builds both `target/pgo-release/ibex3` (`3.05 MiB`) and `target/pgo-release/libibex_aot_rt.a` (`9.47 MiB`), and `find_aot_rt_lib()` automatically selects the fresher of `target/pgo-release/libibex_aot_rt.a` and `target/release/libibex_aot_rt.a` (respecting `IBEX_AOT_RT_LIB` and preserving `target/debug/libibex_aot_rt.a` for debug tests). Linking PGO `libibex_aot_rt.a` swung `PgoAOT` from `+3.3%` behind `StdInt` to **`-11.8%` to `-12.7%` ahead of `StdInt` (10/10 apps faster or tied)**, even beating `PgoInt` on `spatial-delaunay-rbush` (`-18%`) and matching/beating it on `react-tsx-native`, `react-dom-ssr`, `graphql-engine`, and `prettier-format-js`.

---

## 3. Empirically Rejected Experiments (Do Not Repeat)

| Experiment | Measured Result | Root Cause | Disposition |
|---|---|---|---|
| **Pillar 3:** `[[clang::musttail]]` + `__attribute__((preserve_none))` handler dispatch in `dispatch.c` | **+4.2% to +5.1% slower** on Apple Silicon ARM64 | Increased register shuffling across helper calls and lost shared loop invariants vs Clang's computed-goto (`cgoto`) dispatch | **Reverted cleanly** |
| **Step 5 sub-experiment:** `Tier::ScalarCompact` (`frame_backed=true`/`compact_ics=true`/`use_ool_helpers=true` on `can_promote_full`, outlining `NonObjOrOther` + `TypedArray` + `_pic_get_synth_cell`) | **Regressed 10-app PGO AOT to `596–780 ms`** (`search-etl-minisearch` `+54.6%`) | `Map`/`Array`/`String` synthetic method lookups (`NonObjOrOther`) and `TypedArray` indexing (`d3-delaunay`) hit nested `noinline` calls on every hot loop iteration | **Reverted cleanly**; kept `Cold`-only outlining & true `Tier::Full` |
| **Pillar 6 sub-experiment:** Clang IR-level PGO (`-fprofile-generate`/`-fprofile-use`) vs frontend PGO on `dispatch_unity.c` | **+1.0% slower** than frontend PGO (`481 ms` vs `476 ms`; tied `491 ms` separate) | Frontend PGO interacts better with computed-goto indirect branches and `__builtin_expect` hints | **Kept frontend PGO** + default C unity build |
| **Pillar 6 sub-experiment:** Explicit Rust `-pgso` / `-pgso-cold-code-only` / `-hot-cold-split` / `-force-pgso` / `-Copt-level=2,s` | **+1.4% to +14.0% slower** on 10-app total (and `-Copt-level` change discarded CFG-mismatched profiles) | LLVM already enables optimal PGSO defaults under `-Cprofile-use`; post-PGO `-hot-callsite-threshold=1200 -inline-cold-callsite-threshold=0` strictly dominated | **Kept threshold tuning only** |

---

## 4. Measured Results & Verification

### Real-World 10-App Suite (Isolated `/tmp/ibex3-wave5-work`, 3-Sample Interleaved Median, 128 KiB AOT Cap)

| Real-World App | Wave 4 Interp | **Wave 5 `StdInt`** | **Wave 5 `PgoInt`** | **`PgoInt / StdInt`** | **Wave 5 `PgoAOT`** | Compiled (`__TEXT`) |
|---|---:|---:|---:|---:|---:|---|
| `react-tsx-native` | 19 ms | 23 ms | **16 ms** | **-30.4%** | **19 ms** (-17.4%) | 9/58 (103.7K) |
| `react-dom-ssr` | 40 ms | 42 ms | **35 ms** | **-16.7%** | 42 ms (+0.0%) | 6/775 (91.6K) |
| `edge-api-hono` | 7 ms | 5 ms | **5 ms** | +0.0% | **5 ms** (+0.0%) | 16/277 (116.7K) |
| `graphql-engine` | 58 ms | 60 ms | **52 ms** | **-13.3%** | 62 ms (+3.3%) | 16/1351 (102.8K) |
| `search-etl-minisearch` | 100 ms | 93 ms | **77 ms** | **-17.2%** | 109 ms (+17.2%) | 14/132 (113.8K) |
| `css-linter-postcss` | 29 ms | 31 ms | **27 ms** | **-12.9%** | 32 ms (+3.2%) | 11/402 (104.8K) |
| `prettier-format-js` | 150 ms | 167 ms | **128 ms** | **-23.4%** | 172 ms (+3.0%) | 13/2854 (95.3K) |
| `async-sse-pipeline` | 11 ms | 11 ms | **10 ms** | **-9.1%** | 12 ms (+9.1%) | 11/40 (122.7K) |
| `protocols-msgpack-xml-csv` | 64 ms | 73 ms | **67 ms** | **-8.2%** | 75 ms (+2.7%) | 13/471 (84.3K) |
| `spatial-delaunay-rbush` | 40 ms | 42 ms | **40 ms** | **-4.8%** | **37 ms** (-11.9%) | 14/133 (110.9K) |
| **10-App Total** | **~518–567 ms** | **547 ms** | **457 ms** | **-16.5%** | **565 ms** (+3.3%) | all `<= 128 KiB` |

*(Quiet-CPU A/B before final `inline_truthy` rebuild also measured `519 ms StdInt → 444 ms PgoInt (-14.5%)` with 10/10 apps faster. With default C unity + tuned PGO inline thresholds + PGO `libibex_aot_rt.a`, interleaved 5-sample A/B measured `Std 541 ms → PgoInt 456 ms (-15.7%)` at `3.05 MiB` / `3.46 ms` warmed `boot-empty`, and 10-app `PgoAOT` linked against `target/pgo-release/libibex_aot_rt.a` improved to **`-11.8%` to `-12.7%` vs `StdInt` (10/10 apps faster or tied)**.)*

### Canonical `bench/run.mjs` (`--engines ibex3 --samples 3`)
- `boot-empty`: `4.26 ms` / `4.0 MiB` RSS (`StdInt`); `j1-1shape`: `0.89 ms`; `j6-marked`: `0.10 ms`.
- `PgoInt` wins on canonical workloads: `j3-json-1m` `1.73 → 1.30 ms` (`-24.9%`), `j4-schema` `4.49 → 3.30 ms` (`-26.5%`), `m-alloc-obj0` `7.22 → 5.57 ms` (`-22.9%`), `m-alloc-concat` `17.05 → 14.59 ms` (`-14.4%`).

### Verification Matrix
- `crates/ibex-aot/tests/aot_llp0022.rs`: 4/4 passed (UBSan, `IBEX_GC_STRESS=1`, `--no-lockdown`, bounded fuel & `--step-fuel 1`, `RealmTemplate` reset, PGO feedback deopt & hash mismatch, 128 KiB budget).
- `cargo test` across `ibex-value`, `ibex-heap`, `ibex-bc`, `ibex-compile`, `ibex-vm`, `ibex-aot`, `ibex-aot-rt`, `ibex-inspect`, `ibex-cli` (default + `--features inspect`), and `ibex-compiler-cli`: 100% pass.
- `cargo clippy --no-deps --all-targets -- -D warnings` across all 10 targets: 0 warnings.
- `node tests/conformance.mjs`: 62/62 passed; `node tests/test262-core.mjs`: 107/107 active passed.
- `node scripts/caps.mjs`, `node scripts/issue.mjs check`, `./ref-check`, and `git diff --stat Cargo.lock` (empty): all passed.
