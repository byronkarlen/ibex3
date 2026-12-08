# Panel Review (Pass 1): LLP 0018 & 0018.000–0018.004 — Neon

- **Documents:** `llp/0018-aot-compiler-techniques.research.md`, `llp/0018.000`–`0018.004` (Pass 1 Draft)
- **Reviewer:** Seat 1 (Weight 1) — Neon (`gemini-4-neon-xhigh`, fresh blind read-only `research` subagent `2c1f0722-e77c-45e9-8ade-2dcaa37e05d5`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

# Panel Review: LLP 0018 & Sub-RFCs (`0018.000`–`0018.004`)

Reviewed against `rules/RULES.md`, `rules/NOT-DOING.md`, `crates/ibex-aot/src/`, `crates/ibex-vm/src/`, `crates/ibex-compile/src/`, `bench/workloads.mjs`, and `bench/results-*.json`.

---

## Fundamental Issues (Most Serious First)

### 1. Use-After-GC-Evacuation Memory Corruption in `0018.003` §2.1 (`proto_epoch` Bypass Under Lockdown)
- **The issue:** `0018.003` §2.1(2) proposes skipping `proto_epoch` checks on `PIC_PROTO_INLINE` / `PIC_ABSENT` (including `SYNTH_SHAPE_STRING`/`ARRAY`/`TYPED_ARRAY`/`REGEXP`) whenever `vm->intrinsics_locked != 0`, assuming `proto_epoch` only guards prototype mutation. In `ibex-vm`, `proto_epoch` is also the **sole GC-relocation invalidation guard** for raw untraced `HeapPtr32` holder offsets stored in `PicEntry.aux_u32`:
  - Built-in prototypes live in the moving heap (`intrinsics.rs`, relocated via `VmRoots::visit_roots` at `crates/ibex-vm/src/vm_config.rs:353`), whereas `ics_storage` (`Pic4`) is **never traced by GC** (`vm_config.rs:329-390`).
  - Every minor/major GC calls `self.shapes.bump_proto_epoch()` explicitly to invalidate moved holder pointers (`crates/ibex-vm/src/vm.rs:857-860`, plus lines 775, 909, 921, 967, 979, 991, 1063).
  - `PIC_PROTO_INLINE` dereferences `cage + e->aux_u32 + 16 + slot * 4` (`crates/ibex-vm/src/dispatch_abi.h:914-919, 1101-1105`). Skipping `proto_epoch` reads dangling/poisoned (`0xDE`) memory after any GC that evacuates `String.prototype`/`Array.prototype`/etc.
  - Furthermore, `PIC_ABSENT` cannot skip `proto_epoch` under lockdown either because lockdown freezes built-ins, **not** user prototypes (`class` / `Object.create`). *(Note also: §2.1(1) references `vm->math_obj`, which does not exist in `VmState` in `abi.rs`/`dispatch_abi.h`.)*
- **Why it is fundamental:** It violates the moving-GC safety invariant of the inline-cache subsystem, causing memory corruption under `IBEX_GC_STRESS=1` and compacting major GC.
- **What to do instead:** Keep `proto_epoch` validation on all `PIC_PROTO_*`/`PIC_ABSENT` entries (GC-free loop hoisting in `0018.001` already lifts the single `proto_epoch` check to the loop preheader). For locked intrinsic devirtualization (`Math.*`, `Array.isArray`, etc.), add `math_obj` (or check existing GC-updated `VmState` roots like `array_proto`/`string_proto`) and guard on `vm->intrinsics_locked != 0` + live root identity, never by bypassing `proto_epoch`.

### 2. Unspilled-Root GC Corruption and Broken `InterruptHandle::Pause` / `ProfilerSink` in `0018.000` §2.2–§2.3
- **The issue:** `0018.000`'s zero-frame direct/recursive ABIs (`ibex_aot_direct_*`, `ibex_aot_num_*`) and Option B1 gate violate three live VM contracts:
  1. **Unrooted GC safepoints:** `0018.000:73` calls `ibex_slow_stack_overflow(vm)` directly inside zero-frame `ibex_aot_num_{id}`, and `0018.000:55` permits `may_gc` ("or explicit-root safe") inside `ibex_aot_direct_{id}` with no `CallFrame` push and no caller `fp->regs` spill. In `crates/ibex-vm/src/aot_rt.rs:318-324`, `ibex_slow_stack_overflow` calls `vm.make_range_error(...)` — which allocates on the GC heap and walks `vm->fp` for a stack trace — and `vm_config.rs:333-347` **only** roots active `CallFrame`s and `reg_stack` (there is no C-stack or explicit-root ABI in AOT). Any GC inside a zero-frame call or its overflow handler scans stale/unspilled `fp->regs`.
  2. **Broken `InterruptHandle::Pause` and `ProfilerSink` under Option B1:** `0018.000:81` gates zero-frame recursion on `vm->fuel_remaining_u64 == UINT64_MAX && vm->deadline_active == 0` (citing `dispatch_native.c:882`). `vm->deadline_active` does not exist in `VmState` (`abi.rs`), and `dispatch_native.c:882` is a bounded `<= 4096`-byte leaf that never calls `ibex_slow_budget`. In contrast, recursive `ibex_aot_num_*` **does** call `ibex_slow_budget` (`crates/ibex-vm/src/slow.rs:74-84`), which even under unlimited fuel and no deadline fires **`InterruptHandle::Pause`** (`crates/ibex-vm/src/interrupt.rs:183-195`, returning `DISPATCH_BUDGET` expecting intact resumable `CallFrame`s + `paused_regs` for `resume_with_fuel`) and **`Vm::profiler`** (`crates/ibex-vm/src/inspect_hooks.rs:209-285`, walking `vm->fp` and `vm->cur_ip`). Returning `DISPATCH_BUDGET` with zero frames pushed corrupts resumable pause/resume and blinds `.cpuprofile` attribution.
- **Why it is fundamental:** Breaks precise GC rooting (`LLP 0005.001`), cooperative pause/resume (`LLP 0014.001`), and profiler/selective-AOT stack capture (`LLP 0005.004`, `LLP 0005.006`).
- **What to do instead:**
  - Strictly require `may_gc == false` on all zero-frame direct entries, and never call `ibex_slow_stack_overflow` inside a zero-frame callee — return a non-allocating `DISPATCH_STACK_OVERFLOW` sentinel so the outermost `CallFrame`-backed caller spills live roots, sets `vm->fp`/`vm->cur_ip`, and raises `RangeError`.
  - Pack a single precomputed `fast_direct_allowed` bit into `VmState::pad2` (alongside `intrinsics_locked`, zero ABI growth) that is `1` iff `fuel_remaining_u64 == u64::MAX && deadline.is_none() && interrupt_handle.is_none() && profiler.is_none()`, falling back to frame-backed AOT whenever any of those four is active.

### 3. Generational Write-Barrier Soundness Bug in `0018.002` §2.1–§2.2 (`fresh_nursery` Across `pack_sv` / Multi-Slot `PutOwnBySlot`)
- **The issue:** `0018.002` §2.1–§2.2 tracks `fresh_nursery` on `NewObject*`/`NewClosure*`/`NewCell` and statically omits `check_write_barrier` on subsequent `PutOwnBySlot`, `SetClosureUpval`, `StoreCell`, and `PutById`. In `crates/ibex-aot/src/emit.rs:677-685` (`SetClosureUpval`) and `716-728` (`StoreCell`), `ctx.pack_sv` runs **before** the store. If `val` is a non-SMI double (e.g. `3.14`) when the nursery is full or `IBEX_GC_STRESS=1`, `ibex_slow_box_double` triggers a **minor GC that promotes the `fresh_nursery` container to old-gen**, reloads its new old-gen pointer, and returns a **newly nursery-allocated `BoxedDouble`**. Storing that nursery `BoxedDouble` into the now-old-gen container with `check_write_barrier` statically elided creates an **unremembered old-gen → nursery edge**. The exact same bug occurs across chained `PutOwnBySlot(o, 0, v0); PutOwnBySlot(o, 1, v1)`: if slot 0 falls back to `ibex_slow_put_own_slot` and triggers minor GC, `o` is promoted to old-gen before slot 1's fast path executes without a barrier.
- **Why it is fundamental:** Violates the generational GC remembered-set invariant, producing silent dangling pointers and `0xDE` poison crashes on the next minor GC.
- **What to do instead:** Either invalidate `fresh_nursery` across **every** conditional GC safepoint (including `pack_sv` slow branches and `PutOwnBySlot` slow fallbacks, keeping barrier elision strictly inside `pack_sv_noalloc` / single-branch fast paths), OR — much cleaner and faster for object literals — fuse `NewObjectWithBuffer` + its `k` immediate `PutOwnBySlot`s under a single upfront nursery reservation `alloc_bytes + k * 16` (the exact pattern `NewCell` already uses at `emit.rs:695`), guaranteeing zero GC safepoints between allocation and all `k` stores.

### 4. Two Headline Optimizations Miss the Actual Workloads in `bench/workloads.mjs` (`0018.003` Latin-1 RegExp & `0018.002` `SINK`)
- **The issue:** Two load-bearing workload premises fail when checked directly against `bench/workloads.mjs`:
  1. **`j6-marked` is UTF-16, not Latin-1 (`0018.003` §2.3):** `bench/workloads.mjs:200` constructs `MD` with `DOC_LINES.push("## Section " + i + " — Overview");`. The em-dash `—` (U+2014) makes `MD` and every intermediate `html` string across all 5 `.replace()` calls **2-byte UTF-16 (`FLAG_TWO_BYTE`, `RegExpInput::Utf16`)**. `0018.003:57` specifies *"SIMD-prefiltered specialized Latin-1 flat matchers"* — which would have a **0% hit rate** on `j6-marked`.
  2. **Intraprocedural `SINK` hits zero target allocations (`0018.002` §2.3):** Every allocation cited to motivate LuaJIT-style `SINK` + cold rematerialization snapshots escapes or exposes identity in `bench/workloads.mjs`:
     - `m-alloc-obj0/obj4/arr4/closure` (`workloads.mjs:281-284`): observed by `!== last` and stored into loop-carried `last = o` (**0 sunk** under strict `SINK`).
     - `j4-schema` (`workloads.mjs:104-135`): `{ ok: true, value: v }` escapes via `Ret` across polymorphic `shape[k](...)` calls (**0 sunk** intraprocedurally).
     - `j5-gen` (`workloads.mjs:171-186`): `{ tag, delta, idx }` and `{ value, done }` both escape via `Ret` across `gen.next()` (**0 sunk** intraprocedurally).
     - `m-alloc-concat` (`workloads.mjs:285`): `(p[i&3] + p[(i+1)&3]).length` is a 2-instruction `Add`+`GetLength` peephole needing zero escape analysis or cold rematerialization.
- **Why it is fundamental:** `0018.003`'s RegExp fast path would miss its primary acceptance target (`j6-marked`) completely, and `0018.002`'s highest-risk machinery (`SINK` + OSR/throw rematerialization) delivers 0% speedup on the motivating suite.
- **What to do instead:**
  - In `0018.003`: build `regexp_fast.rs` encoding-polymorphic over **both `Latin1(&[u8])` and `Utf16(&[u8])`** from day one, reusing `crates/ibex-vm/src/simd.rs`'s existing `find_u16_le_bytes_simd` and `find_u16_line_term_le_bytes_simd`, with single-pass streaming `replace` for both encodings.
  - In `0018.002`: **cut `SINK` (cold rematerialization) and §2.5**; keep the 2-instruction `(a + b).length` peephole, fused upfront-reserved `NewObjectWithBuffer`+`PutOwnBySlot`, intra-block fresh-object/array slot forwarding, and 3-part fused string concat (`j4-schema`'s `path + "." + k`).

### 5. Wrong Build-Latency Diagnosis & Broken `.o` Cache-Reuse Premise in `0018.004` §2.1 (Plus Over-Scoped IR in `0018.001`)
- **The issue:**
  1. **`0018.004` §2.1 misdiagnoses `312–1,712 ms` and its `.o` cache will thrash on 1-function edits:** The `312–1,712 ms` build times cited in `0018` / `0018.004` come from `bench/results-ibx-m5max.json` and `bench/results-gate1-exact3.json` on **tiny 1–5 function kernels** (`m-fib36`: `1.4 KiB` `.ibc` = `312 ms`; `k-slab-scan`: `4.6 KiB` = `1,304 ms`; `exact3-pair-b`: `4.7 KiB` = `1,712 ms`) — which `0018.004`'s own `<= 8 fns / <= 4 KiB` threshold skips or barely splits. The actual floor is re-parsing the 1,376-line `dispatch_abi.h` + verbose inline C per function, plus linking the ~2 MiB `libibex_aot_rt.a` staticlib every run (~250–300 ms). Worse, `emit.rs` hardcodes **module-global dense indices** (`vm->mod_strings[{sid}]`, `{atom}u`, `vm->obj_tmpls[{tid}]`, `vm->funcs[{fn_id}]`, `{prefix}_fn_{fn_id}`) in every function: editing 1 function in a bundle (adding/removing a string, property key, template, or closure) renumbers subsequent IDs across the whole `.ibc`, greedy size bin-packing shifts partition boundaries, and `0018.000` interprocedural summaries propagate across partitions — destroying the claimed `>= 75%` cache reuse.
  2. **`0018.001` over-builds a LuaJIT SSA middle-end in front of Clang `-O3` (with `NARROW`/`restrict` gaps):** Reimplementing SSA construction + `FOLD` + hash-consed CSE + full loop peeling (~2,500–3,000 lines across 3 modules) duplicates passes Clang `-O3` already performs once loops are unboxed and free of `VmState*` slow calls, while introducing difficult deopt-snapshot reconstruction across reordered/peeled multi-block CFGs. In addition, §2.1(2) conflates unsigned `UShr`/`Uint32Array` (`u32`) with signed `int32_t` narrowing and omits `-0.0` produced by `Mul`/`Neg` (`-1 * 0 === -0.0`, which `__builtin_mul_overflow` does not catch), and §2.1(3) risks C11 `restrict` UB if same-buffer read+write arrays (`y[i] = a * x[i] + y[i]`) are bound to distinct `restrict` pointers.
- **Why it is fundamental:** Both spend substantial compiler/build-system complexity in the wrong layer — `0018.004` §2.1 cannot meet its own incremental cache acceptance bar on `.ibc` bundles, and `0018.001` risks a large, fragile SSA+deopt stack where a lean bytecode-CFG unboxer feeding Clang `-O3` suffices.
- **What to do instead:**
  - In `0018.004`: **cut §2.1 (partition `.o` cache)**; first profile `clang -c` vs `ld` (`libibex_aot_rt.a`), precompile `dispatch_abi.h` (`.pch`) / tighten cold-function `compact_ics`, and consider dev-mode dynamic `libibex_aot_rt` linking. Keep §2.2 (`--aot-explain` / `--aot-explain-json`) and §2.3 (`bench/run.mjs` `bun-aot` fix).
  - In `0018.001`: split `loop_opt.rs` (currently 1,438/1,500 lines) into a **lean bytecode-CFG natural-loop unboxer** (no custom `FOLD`/CSE/full-peeling SSA optimizer — let Clang `-O3` handle GVN/CSE/LICM/SIMD!), strictly focused on: (1) multi-block natural loops with `if`/`else`/`break`, (2) `f64` + distinct signed `i32` / unsigned `u32` narrowing with `-0.0` observability checks, (3) concrete preheader TypedArray kind dispatch + deduplicated `restrict` disjointness guards, (4) simple affine `ABC` preheader guards, and (5) preheader hoisting of invariant globals/upvals/`fast_leaf` callees.

---

## Directional Verdicts & Priority Order

*(Context from `bench/results-gate1-exact3.json`: `ibex3-aot` already beats Hermes 21/21 on Phase-0 workloads, but currently **trails Hermes by 1.37×–2.02×** on `exact3-sumtree` and `exact3-spring` — driven by `Math.min`/`Math.max`, helper calls, and multi-block TypedArray loops — and trails Bun 7× on `j6-marked`. Priority order reflects closing the Hermes Gate-1 gaps first.)*

1. **Sub-RFC Verdicts & Implementation Priority Order:**
   - **Priority 1 — `0018.003` (Lockdown Devirt, Hook Flags & Fast RegExp): `REVISE` (88% confidence).**
     Remove the unsound `proto_epoch` bypass; make `regexp_fast.rs` support **UTF-16 + Latin-1** streaming `replace` (fixes `j6-marked` in both interpreter & AOT); inline locked `Math.*` via GC-updated `VmState` root check (immediately unblocks `exact3-spring` & `exact3-sumtree`); narrow `Shape::hook_mask` to uncached Rust-side sites (`promise.rs` `then`, `coerce.rs` `ToPrimitive`) gated on `proto == object_proto`.
   - **Priority 2 — `0018.001` (Loop Unboxer: Multi-Block, `NARROW`, `ABC`, Hoisting): `REVISE` (85% confidence).**
     Split `loop_opt.rs` into a lean bytecode-CFG unboxer feeding Clang `-O3` (drop redundant `FOLD`/CSE/peeling SSA IR); fix `i32`/`u32` signedness, `-0.0` on `Mul`/`Neg`, and deduplicated `restrict` aliasing.
   - **Priority 3 — `0018.000` (Interprocedural Summary & Direct Calls): `REVISE` (84% confidence).**
     Enforce `may_gc == false` on zero-frame direct entries, return `DISPATCH_STACK_OVERFLOW` sentinel to frame-backed callers, and use the 4-way `fast_direct_allowed` gate (unlimited fuel + no deadline + no interrupt handle + no profiler).
   - **Priority 4 — `0018.002` (Alloc Opt & Fused Concat): `REVISE` (82% confidence).**
     Cut `SINK` (cold rematerialization) and §2.5; fix barrier elision via upfront-reserved fused `NewObjectWithBuffer`+`PutOwnBySlot`; keep fresh-object/array slot forwarding, `(a + b).length` peephole, and 3-part fused string concat.
   - **Priority 5 (with §2.2/§2.3 landable early) — `0018.004` (Partitions, `--aot-explain`, `bun-aot`): `REVISE` (86% confidence).**
     **CUT §2.1** (SCC-partitioned `.o` cache — broken by `.ibc` ID renumbering and doesn't fix small-kernel link/header latency); **KEEP §2.2** (`--aot-explain` / `--aot-explain-json`) and **§2.3** (`bench/run.mjs` `bun-aot` arm fix), which can land cleanly alongside Priority 1–2 as observability tooling.

2. **Fork A (`0018.005` Gradual TS Hints in `ibex-aot` vs `.ibc`-Driven + `ibex-ts`):**
   - **Verdict:** **Do NOT add `0018.005`; keep `ibex-aot` purely `.ibc`-driven and let `ibex-ts` (`LLP 0017`) own the typed tier. (92% confidence)**
   - **Rationale:** `ibex-ts` is already built and at `0.91×` of `rustc -O3 -C lto=fat`. A third gradual-TS-in-`.ibc` pipeline adds `.ibc` schema/verifier apparatus (`rules/RULES.md`), exhausts the `15/15` `llp/current/` budget, and delivers less than speculative unboxing + `ibex-ts` for compute kernels.

3. **Fork B (`0018.000` Zero-Frame Direct/Recursive Calls vs Finite Fuel/OSR):**
   - **Verdict:** **Amended Option B1 — single `VmState` bitmask gating zero-frame multi-call/recursive entries on `unlimited fuel && no deadline && no InterruptHandle && no ProfilerSink` (reject Option B2). (91% confidence)**
   - **Rationale:** Option B2 synthetic `CallFrame` reconstruction adds major OSR/GC fragility for no normal-mode win; unamended B1 misses `InterruptHandle::Pause` and `ProfilerSink` (both triggered via `ibex_slow_budget` under unlimited fuel). One precomputed `VmState::pad2` bit gives zero-overhead fast calls in normal mode and 100% exact parity under fuel, deadlines, interrupts, and profiling.

4. **Fork C (`0018.003` RegExp Speedup Placement):**
   - **Verdict:** **Option C1 ONLY (`crates/ibex-vm/src/regexp_fast.rs` + streaming `replace` in `regexp_js.rs`), explicitly supporting BOTH UTF-16 and Latin-1 — skip Option C2. (95% confidence)**
   - **Rationale:** Accelerates both `.ibc` interpreter and `ibex-aot` with zero per-module `__TEXT` bloat, zero C/Rust RegExp duplication, and exact `charge_runtime_fuel` accounting. `j6-marked` has only 5 `.replace()` calls per run, so AOT call-dispatch overhead is negligible once the UTF-16 matcher/streaming replace lands.

5. **Fork D (`0018.002` Speculative `SINK` vs Identity-Tag Tracking vs Cutting `SINK`):**
   - **Verdict:** **CUT `SINK` in favor of simpler wins. (89% confidence)**
   - **Rationale:** Strict unobserved-identity intraprocedural `SINK` hits zero target allocations (`m-alloc-*` observe identity/escape to `last`; `j4-schema` and `j5-gen` return allocations across calls), while identity-tag tracking is fragile microbenchmark gaming. Cutting `SINK` avoids OSR/throw/GC rematerialization risk while capturing the actual wins via fused upfront-reserved literal init, fresh-object/array forwarding, `(a + b).length` peephole, and 3-part string concat.
