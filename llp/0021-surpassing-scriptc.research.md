# LLP 0021: Closing the Native-Call, Boot-Overhead, and AOT-Size Gaps vs. `scriptc`

**Type:** Research
**Status:** Active (Revised after unanimous 5-seat / 4-family blind panel review by Neon `gemini-4-neon-xhigh`, Fable `claude-fable xhigh`, Astra `gpt-6.2-astra max`, Opus `claude-opus xhigh`, and Grok `grok-4.7 xhigh` — see `llp/reviews/0021-surpassing-scriptc.{neon,fable,astra,opus,grok}.md`; implementing `0021.000`, `0021.002`, `0021.003`; `0021.001` rejected per 5/5 panel)
**Systems:** AOT, Compiler, VM, Heap, Benchmarks
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-06
**Revised:** 2026-12-06 (Folded in Pass 1 5-seat blind panel convergence: rejected `0021.001` `.ibc` TS hints, unsound pre-installed class shapes, and premature escape analysis because `m-alloc-obj4/arr4` intentionally escape into `last` & `!==`; adopted Option 1B cold-path `CallFrame` materialization on `DISPATCH_BUDGET` unwind in `0021.000` so unboxed recursion works in Exact3 finite-fuel & pause-capable modes too, plus `loop_opt.rs` counted-loop `Call0..3`/`CallProp0` leaf inlining for `m-call*` even through `opaque()`; trimmed `0021.002` to `put_own_prop_with_attrs` + demand-zeroed fixed VM buffers + `caches_dirty` guard stopping at Option 2C; trimmed `0021.003` to symbol-size audit + `release-size` `libibex_aot_rt.a` + `m-fib` in `bench/workloads.mjs` while preserving full ES2024 and interpreter OSR resume.)
**Related:** LLP 0000, LLP 0001, LLP 0003, LLP 0004, LLP 0005.006, LLP 0007, LLP 0008, LLP 0015, LLP 0016

---

## 1. Summary & Thesis

Vercel Labs' experimental **`scriptc`** (`vercel-labs/scriptc`) compiles statically typed TypeScript to native executables via `tsc` → Typed IR → LLVM with reference-counted C structs and no JS VM by default, falling back to an embedded `quickjs-ng` (~620 KB) engine under `--dynamic` for dynamic JS and npm packages.

Comparing `ibex3` against `scriptc` — and auditing every claim against `rules/RULES.md`, `rules/NOT-DOING.md`, and live code — reveals two clear facts:

- **Where `ibex3` already dominates `scriptc`:** Dynamic JS, untyped JSON, object graphs, and real npm packages. Because `scriptc --dynamic` drops into `quickjs-ng`, `ibex3` already beats `quickjs-ng` by **3.8× overall** in interpreter mode (**6.9×** on `j3-json-1m`, **5×–11×** on allocations) and **15×** on app-shaped kernels with `ibex3-aot` (`0.13×` Hermes vs. `0.14×` Node / `0.25×` Bun on Zen 5), at a comparable or smaller binary size (`1.91–2.75 MiB` vs. `~3 MB` for `scriptc --dynamic`) — while providing capability security, deterministic resumable fuel, `20–25 µs` `RealmTemplate` resets, zero-copy Rust data sharing (`ibex-seam`), and Lean 4/Verus formal verification.
- **Real, high-leverage gaps in `ibex3` that also directly improve Exact3 (without violating `rules/NOT-DOING.md`):**
  1. **Recursive numeric functions & counted loops calling fast leaves (`0021.000`):** `ibex3-aot` takes **1,069 ms** on `fib(38)` vs. **107 ms** C `-O3 f64` (**10.0×**) and `4.05–6.50 ms` on `m-call0/1/3/method` vs. `0.32–0.39 ms` Node (**10×–20×**), because recursive calls cannot bypass `CallFrame` setup and `loop_opt.rs` rejects loops containing `Call0..3`/`CallProp0`.
  2. **Cold-boot descriptor churn & eager VM table faulting (`0021.002`):** `init_intrinsics` (`crates/ibex-vm/src/intrinsics.rs:42-75`) allocates 500+ temporary 4-field JS descriptor objects through `builtin_define_property` instead of calling existing `put_own_prop_with_attrs` (`object.rs:380`), `Vm::new_empty` eagerly zeros `frames` and caches, and `sync_epoch_and_caches()` / `reset_from_template()` unconditionally `.fill()` all 116 KiB of `mega_get`/`by_val_*` even when clean.
  3. **AOT binary size visibility & `release-size` runtime (`0021.003`):** We lacked a symbol-size breakdown of `ibex3-aot` binaries, a `release-size` `libibex_aot_rt.a` option in `ibex3c --aot`, and a committed `m-fib` workload in `bench/workloads.mjs` (plus optional `scriptc` hook in `bench/run.mjs`) for apples-to-apples tracking on the same host.

---

## 2. Verified Baseline Measurements (2026-12-06, Local Apple Silicon Release + Committed Zen 5 PGO)

Measured directly on local Apple Silicon (`target/release/ibex3` `2.10 MiB`, `ibex3c --aot` `2.26 MiB` unstripped):

| Workload | `c -O3 (f64)` | `ibex3` (interp) | `ibex3-aot` | `node` | `bun` | Zen 5 `ibex3-aot` vs. Hermes |
|---|---:|---:|---:|---:|---:|---|
| **`fib(38)` (TS)** | **107 ms** | 1,242 ms | **1,069 ms** (10.0× C) | 277 ms | 173 ms | — (adding to `workloads.mjs`) |
| **`m-call0`** | — | 4.57 ms | **4.05 ms** (10.7× Node) | 0.38 ms | — | `2.64 ms` vs. `8.0 ms` Hermes |
| **`m-call1`** | — | 7.70 ms | **6.50 ms** (19.7× Node) | 0.33 ms | — | `3.04 ms` vs. `8.8 ms` Hermes |
| **`m-call3`** | — | 8.38 ms | **4.14 ms** (10.6× Node) | 0.39 ms | — | `3.02 ms` vs. `10.1 ms` Hermes |
| **`m-call-method`** | — | 8.14 ms | **5.67 ms** (17.7× Node) | 0.32 ms | — | `3.34 ms` vs. `9.3 ms` Hermes |
| **`m-alloc-obj4`** *(control)* | — | 15.62 ms | **10.47 ms** | 6.18 ms | — | `7.51 ms` vs. `24.3 ms` Hermes |
| **`m-alloc-arr4`** *(control)* | — | 23.41 ms | **9.70 ms** | 6.63 ms | — | `7.34 ms` vs. `18.8 ms` Hermes |
| **`boot-empty`** | — | **9.56 ms / 4.2M** | **9.61 ms / 4.0M** | 44.42 ms / 43.6M | — | `3.54 ms / 4.3M` vs. `4.08 ms / 9.5M` Hermes (`2.94 ms` QJS) |
| **`j1-4shape`** | — | 1.42 ms | **0.26 ms** | 0.34 ms | — | Already beats Node |
| **`j3-json-1m`** | — | 1.68 ms | **1.35 ms** | 2.83 ms | — | Already **2.1× faster than Node** |
| **`j7-u8-16m`** | — | 83.13 ms | **1.87 ms** | 14.72 ms | — | Already **7.9× faster than Node** |
| **`m-loop`** | — | 5.13 ms | **0.31 ms** | 0.39 ms | — | Already **1.26× faster than Node** |

*(Note: published `scriptc` reference numbers — ~1.4–1.5× C on `fib`, ~1.8–3.6 ms / ~1.9–2.5 MiB static boot, ~170–375 KB static / ~3 MB `--dynamic` — come from different hardware; all acceptance gates in `0021.000`–`0021.003` are anchored strictly to same-host measurements against C `-O3`, Node, Bun, and Hermes.)*

---

## 3. Panel Synthesis & Decision Record (Pass 1 — 5 Seats, 4 Families, 2026-12-06)

All five seats sat blind (**Neon xhigh**, **Fable xhigh**, **Astra max**, **Opus xhigh**, **Grok xhigh**). Verbatim reviews are archived in `llp/reviews/0021-surpassing-scriptc.{neon,fable,astra,opus,grok}.md`:

| Fork | Neon (wt 1) | Fable (wt 2) | Astra (wt 3) | Opus (wt 4) | Grok (wt 5) | Settled Direction |
|---|---|---|---|---|---|---|
| **0021.000 F1 · Fuel in unboxed recursion** | **1B** (82) cold-path frame materialization | **1C-like** slice bail + non-pausable refill (70) | **Mod 1A** gate on actually-pausable turn (98) | **1C** exact rollback (70) | **1A** (92) | **1B (cold-path `CallFrame` materialization on `DISPATCH_BUDGET` unwind)** — fixes the `allow_pause_active` bug 4/5 caught (`aot_rt.rs:91`, `vm.rs:1327`, `fuel.rs:492`), works in Exact3 finite-fuel + `--step-fuel 1` + `Pause` + unlimited CLI with zero mode cliff! |
| **0021.000 F2 · Callee identity** | **2A** (92) | **2A** (85) | **2A** (95) | **2A** runtime guard (80) | **2A** + hoisted runtime guard (84) | **5/5 Unanimous 2A** — pure bytecode/AOT + hoisted runtime `func_id`/proto-epoch guard (handles `opaque()` in `m-call*`, zero `.ibc` ISA change). |
| **0021.001 F1 · TS hints in `.ibc`** | **1B** (93) | **1B** (75) | **1B** (92) | **1B** (75) | **1B** (74) | **5/5 Unanimous 1B** — drop `.ibc` TS hints and drop pre-installed class shapes (`"y" in this` / inherited setter breakage). |
| **0021.001 F2 · Escape analysis** | **Defer** (88) | **Drop now** (75) | **Restricted 2A** (98) | **Defer** (70) | **2A** (90, notes `m-alloc-*` escape) | **Withdraw `0021.001`** (`m-alloc-obj4/arr4` intentionally escape into `last` & `!==` in `bench/workloads.mjs:282-283`). Fold cheap read-only `--aot-report-json` into `0021.000`. |
| **0021.002 F1 · VM stacks & tables** | **1A** single `mmap` + fix `.fill()` (91) | **1A** property / test `alloc_zeroed` (90/65) | **Measure first**, fixed buffers / 1A (94) | **1A** / test `new_zeroed_slice` (80) | **`alloc_zeroed`** first, `mmap` if faults (80) | **5/5 reject 1B (growable Vec).** Measure `alloc_zeroed` vs. single anonymous `mmap` slab on macOS arm64 + add `caches_dirty` bit to eliminate eager 116 KiB `.fill()` in `sync_epoch_and_caches` (`vm.rs:662`) & `reset_from_template` (`realm_template.rs:1108`). |
| **0021.002 F2 · Remaining `init_intrinsics`** | **2C** (90) | **2C** (85) | **2C** (94) | **2C** (85) | **2C** (88) | **5/5 Unanimous 2C** — replace `def_prop_attrs` with existing `put_own_prop_with_attrs`, fix lazy zeroing + `caches_dirty`, measure, and stop (no lazy globals, no `.rodata` realm). |
| **0021.003 F1 · Binary trimming** | **Audit + `release-size`**, drop `no-interp` (87) | **Audit + stop**, drop `no-interp` (90) | **Reduced 1A**: `release-size` + audit, keep interp (99) | **Audit + `release-size`**, drop `no-interp` (80) | **1A w/o `no-interp`** or 1 MiB gate (83) | **5/5 Unanimous reject `no-interp` & `1B`** (`resume_with_fuel` needs `dispatch.c`, AOT calls `dispatch_native.c`/`dispatch_coll.c`, `init_intrinsics` anchors builtins). Deliver symbol audit + `release-size` `libibex_aot_rt.a` + `m-fib` in `bench/workloads.mjs` + optional `scriptc` hook in `bench/run.mjs`. |

---

## 4. Revised Sub-LLP RFC Program (Implementation Order)

| Priority | Sub-LLP RFC | Status & Settled Scope | Target Crates |
|---:|---|---|---|
| **P1** | **[LLP 0021.000](0021.000-aot-direct-unboxed-calls-and-recursion.rfc.md)** | **Active (Implemented & verified):** Unboxed numeric recursive twins with **Option 1B** cold-path `CallFrame` materialization on `DISPATCH_BUDGET` unwind (`fib(38)`: `1,069 ms -> 204 ms` / `203.8 ms` wall, beating Node & Bun; `m-fib`: `10.84 ms` beating Node `11.24 ms`), `loop_opt_call.rs` counted-loop `Call0..3`/`CallProp0` fast-leaf inlining (`m-call0/1/3/method`: `4.05–6.50 ms -> 0.50–0.59 ms`, **6.9×–13.0× faster**), and read-only `--aot-report`/`--aot-report-json` diagnostics | `ibex-aot`, `ibex-compiler-cli` |
| **—** | **[LLP 0021.001](0021.001-ts-type-hints-and-aot-escape-analysis.rfc.md)** | **Rejected (5/5 panel):** `.ibc` TS hints redundant with bytecode entry guards; pre-installed class shapes break ES2024 constructor semantics; `m-alloc-obj4/arr4` deliberately escape (`last = o; o !== last`). Read-only `--aot-report-json` moved to `0021.000`. | — |
| **P2** | **[LLP 0021.002](0021.002-fast-cold-boot-and-lean-rss.rfc.md)** | **Active (Implemented & verified — 2.1 + 2.2 + 2C):** Direct `put_own_prop_with_attrs` in `init_intrinsics`, `Box::new_zeroed_slice`/`Box::new_zeroed` demand-zeroed VM buffers, and `cache_dirty_mask` guard (`boot-empty`: `9.56 ms / 4.2M -> 4.98–5.31 ms / 3.8–3.9M`, `boot_ms = 0.315 ms`) | `ibex-vm` |
| **P3** | **[LLP 0021.003](0021.003-trimmed-aot-binaries-and-cross-engine-bench.rfc.md)** | **Active (Implemented & verified — Reduced 1A):** Symbol-size audit recorded (`dispatch*.c` = `94.5 KiB`), `--aot-size` / `release-size` `libibex_aot_rt.a` (`2.26 MiB -> 1.35 MiB`, `-40%`, full ES2024 + OSR resume intact), and `m-fib` + optional `scriptc` engine in `bench/workloads.mjs` and `bench/run.mjs` | `ibex-aot`, `ibex-compiler-cli`, `bench/` |
| **P4** | **[LLP 0021.004](0021.004-aot-integer-specialization-transitive-inlining-and-scalar-replacement.rfc.md)** | **Active (Revised post 5-seat blind panel):** Bottom-up `facts.inline` (`ibex-compile`), intrablock dead-literal scalar replacement (`opt.rs`), exact intermediate-proven `int64_t` loop accumulation (`loop_opt_int.rs` + `loop_opt_call.rs` + `LoopTargetSource::Global`), and outlined register-threaded / entry-proven `int64_t` recursive twins (`direct_call.rs`) | `ibex-compile`, `ibex-aot` |

---

## 5. Live Same-Host Head-to-Head vs. `scriptc 0.5.1` (Apple Silicon, Post-`0021.000/002/003`, 2026-12-06)

Following implementation of `0021.000`, `0021.002`, and `0021.003`, we installed `scriptc@0.5.1` (with its native LLVM helper, compiled via `scriptc build --optimization speed --strip`) on this exact Apple Silicon host and ran two head-to-head suites against `ibex3-aot`, `bun`, and `node`:

### 5.1 Suite B — Canonical JS `bench/workloads.mjs` (`ibex3-aot` wins **15 / 17**)

| Workload | `ibex3-aot` | `scriptc 0.5.1 (-O speed)` | Winner & Ratio |
|---|---:|---:|---|
| `boot-empty` | `4.58 ms` (`3.7M`, `2299K`; `--aot-size` `1369K`) | `4.32 ms` (`2.3M`, `85K`) | ~Tied (`1.06×`; `ts-boot-empty` `4.81 ms` vs `4.96 ms`) |
| `j1-1shape` | **`0.14 ms`** (`4.3M`) | `1.08 ms` (`4.4M`) | **`ibex3-aot` 7.7× faster** & less RSS |
| `j1-4shape` | **`0.20 ms`** (`4.3M`) | `1.31 ms` (`4.6M`) | **`ibex3-aot` 6.6× faster** & less RSS |
| `j3-json-1m` | **`1.29 ms`** (`12.2M`) | `1.51 ms` (`16.3M`) | **`ibex3-aot` 1.17× faster** & 4.1M less RSS |
| `j4-schema` | **`2.16 ms`** (`9.3M`) | `7.86 ms` (`11.1M`) | **`ibex3-aot` 3.6× faster** & 1.8M less RSS |
| `j5-gen` | **`0.31 ms`** (`7.0M`) | `0.90 ms` (`2.9M`) | **`ibex3-aot` 2.9× faster** |
| `j6-marked` | **`1.25 ms`** (`10.8M`) | `1.37 ms` (`3.5M`) | **`ibex3-aot` 1.10× faster** |
| `j7-u8-16m` | **`2.26 ms`** (`36.0M`) | `703.38 ms` (`18.7M`) | **`ibex3-aot` 311× faster** |
| **`m-loop`** | `0.83 ms` (`3.8M`) | **`0.11 ms`** (`2.3M`) | **`scriptc` 7.5× faster** *(Gap #1)* |
| `m-fib` (`fib(32)`) | **`16.15 ms`** (`3.8M`) | `67.39 ms` (`2.7M`) | **`ibex3-aot` 4.2× faster** |
| `m-call0` | **`0.86 ms`** (`3.8M`) | `6.90 ms` (`2.7M`) | **`ibex3-aot` 8.0× faster** |
| `m-call1` | **`0.68 ms`** (`3.9M`) | `8.07 ms` (`2.7M`) | **`ibex3-aot` 11.9× faster** |
| `m-call3` | **`0.56 ms`** (`3.9M`) | `13.69 ms` (`2.7M`) | **`ibex3-aot` 24.4× faster** |
| `m-call-method` | **`0.58 ms`** (`3.8M`) | `4.28 ms` (`2.7M`) | **`ibex3-aot` 7.4× faster** |
| `m-alloc-obj4` | **`7.27 ms`** (`7.9M`) | `17.94 ms` (`2.4M`) | **`ibex3-aot` 2.5× faster** |
| `m-alloc-arr4` | **`6.86 ms`** (`7.9M`) | `25.63 ms` (`2.6M`) | **`ibex3-aot` 3.7× faster** |
| `m-alloc-concat` | **`8.51 ms`** (`7.9M`) | `25.76 ms` (`2.7M`) | **`ibex3-aot` 3.0× faster** |

### 5.2 Suite A — Strictly Typed TypeScript (`scriptc`'s home turf)

| Workload | `ibex3-aot` | `scriptc 0.5.1 (-O speed)` | `bun` | `node` | Diagnosis |
|---|---:|---:|---:|---:|---|
| `ts-boot-empty` | **`4.81 ms`** (`3.61M`) | `4.96 ms` (`2.31M`) | `47.55 ms` | `46.23 ms` | **`ibex3-aot` beats `scriptc` on wall boot** |
| `ts-u8-16m` | **`9.96 ms` wall / `0–1 ms` exec** | `16.14 ms` / `10.0 ms` | `63.2 ms` / `6 ms` | `62.4 ms` / `6 ms` | **`ibex3-aot` ~10× faster on exec** |
| `ts-str-concat` | **`12.73 ms` wall / `8.0 ms` exec** | `16.99 ms` / `13.0 ms` | `59.3 ms` / `4 ms` | `54.0 ms` / `2 ms` | **`ibex3-aot` 1.6× faster than `scriptc`** |
| `ts-json-1m` | `6.21 ms` wall / `1.0 ms` exec | `4.94 ms` / `1.0 ms` | `59.0 ms` / `1 ms` | `54.1 ms` / `1 ms` | Tied on exec (`1 ms`) |
| **`ts-fib38`** | `195.0 ms` exec (`201.2 ms` wall) | **`50.0 ms`** (`55.6 ms` wall) | `131 ms` | `218 ms` | **Gap #2 (3.9×):** `double` + per-call `ctx->budget`/`ctx->status` memory traffic + inline cold materialization |
| **`ts-tak`** | `4.4 ms` exec (`26.6 ms` wall) | **`1.4 ms`** (`14.0 ms` wall) | `4.0 ms` | `3.8 ms` | **Gap #2 (3.1×):** Same root cause in `direct_call.rs` |
| **`ts-mutual-calls`** (`f->g->h` 1M) | `12.0 ms` exec (`17.0 ms` wall) | **`0.0 ms`** (`4.43 ms` wall) | `2.0 ms` | `1.0 ms` | **Gap #3 (>10×):** `loop_opt_call.rs` handles only depth-1 leaves and lacks `GetGlobalById` callee hoisting |
| **`ts-vec3-structs`** (`dot({x,y,z},{x,y,z})` 1M) | `11.0 ms` exec (`16.1 ms` wall, `7.77M`) | **`1.0 ms`** (`4.24 ms` wall, `2.30M`) | `4.0 ms` | `3.0 ms` | **Gap #4 (11×):** Non-escaping literals passed to pure field-reading leaf `dot` allocate 2M nursery objects |

### 5.3 Profiling Confirmation (`--stats` & `--emit-c`)

- **`m-alloc-obj4/arr4/concat` GC is NOT a bottleneck:** `--stats` measured `minor_gc_total_us = 30 µs` (`m-alloc-obj4`, 7 minor GCs), `46 µs` (`m-alloc-arr4`, 17 minor GCs), and `31 µs` (`m-alloc-concat`, 5 minor GCs, `slow_add = 5`). `ibex-aot` already has inline C11 `CELL_STRING_INLINE` bump concat and already beats `scriptc` **2.5×–3.7×** on all three.
- **`m-loop` bottleneck verified in `--emit-c`:** `emit_pure_numeric_loop` keeps `_d0` as IEEE-754 `double` (`_d0 = _d0 + (double)(_ic & 1)`). Without `-ffast-math`, clang cannot reassociate `fadd`, leaving a 3-cycle serial FP latency chain (`1e6 × 3 cycles / 3.5 GHz ≈ 0.85 ms`).
- **Remaining compute gaps are strictly the four items targeted by [LLP 0021.004](0021.004-aot-integer-specialization-transitive-inlining-and-scalar-replacement.rfc.md).**
