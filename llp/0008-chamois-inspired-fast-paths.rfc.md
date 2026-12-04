# LLP 0008: Chamois-Inspired Fast Paths — Direct-Nursery Rust JSON & Sound AOT Loop/Emitter Optimizations

**Type:** RFC
**Status:** Active (Parts 1 & 2 implemented, reviewed by Fable + Astra, verified on Linux x86-64 and Apple M5 Pro; Part 3 deferred per unanimous 4-family panel)
**Systems:** VM, JSON, AOT, Runtime
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-04
**Related:** LLP 0000, LLP 0001, LLP 0004, LLP 0005.006, LLP 0006, LLP 0006.001, LLP 0007
**Revised:** 2026-12-04 (Post-panel revision incorporating unanimous 4-family blind review in `llp/reviews/0008-chamois-inspired-fast-paths.{neon,fable,astra,grok}.md`, updated after two-model code review by Fable + Astra: locked Option 1A Rust-native JSON with prototype-validated `toJSON` hoist, `SHAPE_FLAG_DICT` safety, per-parse key prediction, and `StringInline` out-of-line stack buffer; rejected Option 2A `AllocLoopOpt` rollback model in favor of sound read-only `DenseArrayReadLoop` specialization in `loop_opt.rs` + constant-size `copy_slots_fast` in `NewObjectWithBuffer` (and rejected C11 `__restrict` due to slow-call aliasing UB); deferred Part 3 `PIC_FAST_ACCESSOR` per Option 3A.)

## Summary

A head-to-head benchmark of `ibex3` against `tsapeta/chamois` on the same Apple M5 Pro showed `ibex3` leading decisively in bytecode interpreter throughput (`1.4×–2.8×` faster on 15/16 shared workloads), ES2024+TypeScript completeness, cross-platform reach, and multi-language data seams — while exposing two concrete, sound performance opportunities in `ibex3` and one architectural road-not-taken:

1. **Part 1 (Accepted — Option 1A): Rust-Native Fast `JSON.parse` & `JSON.stringify`** (`j3-json-1m`: `3.19 ms` on M5 Pro, `6.00 ms` on Linux split as `2.40 ms` parse + `3.60 ms` stringify). All bottlenecks are purely algorithmic/allocation friction inside `crates/ibex-vm/src/json.rs` and `builtins.rs` — zero C11 `json.c` rewrite needed.
2. **Part 2 (Accepted — Revised Option 2B + General Emitter Fixes; Option 2A `AllocLoopOpt` Rejected):**
   - Read-only counted-loop specialization in `crates/ibex-aot/src/loop_opt.rs` for `GetByVal` (dense arrays) + `GetById` (4-entry PIC) + arithmetic (fixing `j1-*` where `ibex-compile` already AST-inlines `dot` and hoists `ITEMS`, leaving only generic `emit_ic.rs` reload overhead).
   - General, zero-rollback AOT emitter cleanup in `crates/ibex-vm/src/dispatch_abi.h`, `crates/ibex-aot/src/emit.rs`, and `fast_leaf.rs`: inline constant-size slot copy (`copy_slots_fast`) in `NewObjectWithBuffer` instead of runtime-length libc `memcpy` — benefiting **all** allocating AOT code with zero rollback or GC-relocation hazards. (Function-wide `__restrict` was evaluated and intentionally rejected during code review because slow calls mutate heap/frame/PIC state through `vm`, violating C11 §6.7.3.1p4.)
3. **Part 3 (Deferred — Option 3A): Fast C-ABI Host Property Accessors (`PIC_FAST_ACCESSOR`):** Unanimously deferred (`4/4` seats). `CellKind::HostObject` does not exist in `ibex-heap`, `LLP 0007` already covers cross-language data via coarse native-memory primitives, and raw C callbacks in `Pic4` add re-entrancy and handle-revocation hazards for zero measured workload.

---

## Panel Decision Record (Pass 1 — Unanimous 4/4)

Reviews recorded verbatim in `llp/reviews/0008-chamois-inspired-fast-paths.{neon,fable,astra,grok}.md`:

| Decision | Neon | Fable | Astra | Grok 4.7 | Settled Direction |
|---|---|---|---|---|---|
| **Part 1 (JSON)** | **1A** (92%) | **1A** (92%) | **1A** (97%) | **1A** (80%) | **Option 1A** (Rust-native, single GC rooting path) |
| **Part 2 (AOT)** | **2B** (88%) | **Emitter + 2B scope** (85%) | **2B** (95%) | **2B + emitter** (86%) | **Reject 2A (`AllocLoopOpt`)**; do **read-only `loop_opt.rs`** + **general `emit.rs` cleanups** |
| **Part 3 (Accessors)** | **3A** (95%) | **3A** (90%) | **3A** (98%) | **3A** (90%) | **Option 3A (Defer)** — do not add `PIC_FAST_ACCESSOR` |

Key verified source corrections surfaced by the panel and folded into this revision:
- **Linux `j3-json-1m` split (measured):** `parse = 2.40 ms` (40%), `stringify = 3.60 ms` (60%). Stringify dominates because `json.rs:1189` clones a `Vec<u8>` per property (~32,768 mallocs), `json.rs:1008` calls `apply_to_json` → `get_prop_result("toJSON")` on every object and array, and `json.rs:736` rescans the full output buffer for ASCII.
- **Exact `j1-*` bytecode (verified via `--emit-c`):** `ibex-compile` already AST-inlines `dot` and hoists `ITEMS` and `ITEMS.length`. The inner loop `L_pc_33` is a straight-line read-only counted loop (`GetByVal` + 3× `GetById` + arithmetic + `IncAndJLessN`) that misses `loop_opt.rs` solely because `loop_opt.rs` rejects `GetByVal` and `GetById`.
- **Exact `m-alloc-*` AOT bottleneck (verified in `emit.rs:587`):** `NewObjectWithBuffer` issues a runtime-length `memcpy(_p + 16, _te->slots, (size_t)_ic * 4u)` per object and reloads `vm->nursery_ptr`/`vm->nursery_end` through un-`restrict`ed `vm` on every allocation.
- **Why `AllocLoopOpt` (Option 2A) was rejected:** Iteration-entry `nursery_ptr` rollback cannot undo stores into pre-existing or escaped objects (such as `PutGlobalById` / `PutOwnBySlot` with write barriers), preheader-hoisted pointers go stale if a fallback iteration triggers compacting GC before re-entering `L_pc_<loopTop>`, and `!vm->gc_stress` guards mask fast-loop bugs from `IBEX_GC_STRESS=1`.

---

## Part 1: Direct-Nursery Rust JSON (`crates/ibex-vm/src/json.rs` + `json_stringify.rs`)

### 1.1 Module Split (1,500-Line Cap)

Split `crates/ibex-vm/src/json.rs` (currently 1,400 lines) cleanly at its natural parser/serializer boundary:
- `crates/ibex-vm/src/json.rs`: `JSON.parse`, `JsonParser`, reviver, and JSON tests.
- `crates/ibex-vm/src/json_stringify.rs`: `JSON.stringify` fast path (`stringify_val_fast`), flat-arena `ShapeKeyArena`, and pretty/replacer path.

### 1.2 Targeted Rust-Native Optimizations

1. **Zero-clone flat-arena stringify key cache (`json_stringify.rs`):**
   - Replace `Vec<Option<Vec<(Vec<u8>, u16, u8)>>>` with a per-call flat `key_bytes: Vec<u8>` arena + `entries: Vec<KeyEntry { off: u32, len: u16, slot: u16, attrs: u8 }>` indexed by `shape_id -> Option<ShapeSpan { start: u32, count: u16, flags: u8 }>`.
   - Write the borrowed `&arena.key_bytes[off..off+len]` directly into `out` **before** recursing into `stringify_val_fast` — **zero `Vec::clone()` heap allocations** (eliminating ~32,768 mallocs/frees per 1 MB stringify).
   - **Soundness:** Never cache `SHAPE_FLAG_DICT` or `SHAPE_FLAG_HAS_ACCESSOR` shapes (those fall back to live own-key enumeration & accessor reads on every object).
2. **Prototype-validated `toJSON` fast-skip (`json_stringify.rs`):**
   - At `JSON.stringify` fast-path entry, compute once whether `Object.prototype` has `"toJSON"` (`obj_proto_has_to_json`) and whether `Array.prototype` has `"toJSON"` (`arr_proto_has_to_json`), plus record `vm.state.proto_epoch`.
   - For any `CellKind::Object` with `obj.proto == object_proto && !obj_proto_has_to_json` whose cached non-dict shape has no own `"toJSON"` property (checked once when building the shape's cache entry, re-verified if `proto_epoch` changes during any nested user callback!), skip `apply_to_json` completely.
   - Similarly, for any `CellKind::Array` with `arr.proto == array_proto && !arr_proto_has_to_json` and `arr.shape == empty_shape_id` (no own properties on the array), skip `apply_to_json` completely.
   - Any object with an intermediate/custom prototype, own `toJSON`, dictionary shape, or accessor always executes full ES2024 `apply_to_json`.
3. **Incremental ASCII tracking in `JSON.stringify` (`json_stringify.rs`):**
   - Track `all_ascii: bool` while emitting strings (if all strings written to `out` are 1-byte ASCII, `out` is guaranteed 100% ASCII). Skip the full-buffer `is_all_ascii(&buf)` rescan at final string construction when `all_ascii == true`.
4. **Single-pass SIMD `scan_json_string_ascii(bytes)` (`crates/ibex-vm/src/json.rs`):**
   - Add a fused NEON / SSE2 / scalar scanner returning `(special_offset: usize, all_ascii: bool)` in **one** pass over string bytes (`JSON.parse` previously scanned every string twice: `find_json_special` then `is_ascii_simd`).
5. **Per-parse shape key-prediction in `JsonParser` (`json.rs`):**
   - Add a small struct-local 256-entry direct-mapped predictor (`[KeyPredEntry; 256]`) owned strictly by `JsonParser` (zero VM-global invalidation surface, zero GC interaction!).
   - Before running `parse_key_atom` + `skip_ws` + `':'` + `trans_cache`, compare `&bytes[pos..pos + raw_len]` against `&bytes[raw_start..raw_start + raw_len]` (which includes both quotes and the trailing `':'` when compact). On hit, advance `pos += raw_len` and jump straight to `parse_value` + inline slot store!
   - Fix UTF-8 key soundness: return `SyntaxError` on invalid UTF-8 keys instead of `.unwrap_or("")`.
6. **Exact-capacity GC-rooted `parse_array` (`json.rs`):**
   - Stage parsed elements in `vm.handles` (bounded by `max_heap_bytes`), allocate exact-capacity `PackedDoubles` or `SmallValueArray` storage in one shot, and publish `sva.len` and `ac.header.extra` after every packed slot so GC stress during `pack_small_value` always traces all initialized prefix elements.
7. **Out-of-line `StringInline` parse stack buffer (`builtins.rs`):**
   - For `StringInline` 1-byte ASCII inputs (`<= 4 KiB`), copy bytes into an out-of-line `#[inline(never)]` `MaybeUninit<[u8; 4096]>` helper (`parse_inline_ascii_json`) instead of heap-allocating a fresh `String` on every `JSON.parse` call.

### 1.3 Part 1 Acceptance Criteria
- `j3-json-1m` improves substantially on both Linux x86-64 and Apple M5 Pro (targeting `<= 1.6 ms` on M5 Pro, `>= 2×` faster than `3.19 ms`), with zero regressions on small/nested/escaped/Unicode JSON.
- 100% pass on `json-roundtrip`, `audit-json-surrogates-cycles`, all `ibex-vm` JSON tests, Test262-core, and `IBEX_GC_STRESS=1` (including tests for inherited `toJSON` on intermediate prototypes, `SHAPE_FLAG_DICT`, getters mutating sibling keys during `JSON.stringify`, and invalid UTF-8 keys).

---

## Part 2: Sound AOT Read-Only Loop Specialization & General Emitter Cleanups (`crates/ibex-aot/`)

### 2.1 General Zero-Rollback Emitter Cleanups (`dispatch_abi.h`, `emit.rs`, `fast_leaf.rs`)

1. **Inline constant-size slot copy in `NewObjectWithBuffer` (`dispatch_abi.h`, `emit.rs`, `fast_leaf.rs`):**
   Add `copy_slots_fast` in `dispatch_abi.h` (`0..=8` inline slots copied via compile-time-constant `memcpy` sizes instead of a runtime-length `memcpy(..., (size_t)_ic * 4u)` libc call on every object!).
2. **Evaluated and intentionally omitted:**
   - Function-wide `__restrict` on `vm`/`fp`/`cage`/`ics` was removed during two-model review because slow calls mutate heap/frame/PIC state through `vm`, violating C11 §6.7.3.1p4.
   - Local cached `nursery_ptr`/`nursery_end` was deferred because `copy_slots_fast` + `DenseArrayReadLoop` delivered the target speedups without extra sync plumbing across every slow-call edge.

### 2.2 Read-Only Counted-Loop Specialization (`crates/ibex-aot/src/loop_opt.rs`)

Extend `detect_counted_loops` with a new `CountedLoop::DenseArrayReadLoop` pattern matching single-block `IncAndJLessN` loops (such as `j1-1shape`, `j1-2shape`, `j1-4shape`, and real array-reduction/scoring loops) whose body is strictly read-only and non-allocating:
- Permitted ops in body: `GetByVal` (indexed by loop counter `ra` on a loop-invariant register `arr`), `GetById` (4-entry `Pic4` inline own-slot read), pure `Mov` / `Load*` / `Add` / `AddN` / `Sub` / `SubN` / `Mul` / `MulN` / `Div` / `DivN` / bitwise ops; skipped if any non-carried register written in the body is live at `loop_top` (preserving exception-handler liveness).
- **Entry guards at `L_pc_<loopTop>` (zero stale pointers across GC, zero partial-iteration rollback):**
  - Verify `arr` is a `CELL_ARRAY` with `PackedValues` (`1`) or `HoleyValues` (`2`) storage, non-null `_st_off != 0`, integer loop bounds `0 <= _i < _lim <= _arr_len` and `_lim <= _sva_len`, `budget > 0`, and all live-in numeric accumulators are `< FIRST_TAG_BITS`.
  - Load the backing storage pointer `const uint32_t *_svs` and `const uint8_t *_cage = cage` once for the chunk.
  - Inside the chunked loop: read element `elem = unpack_sv(_cage, _svs[_k])`, verify `STAG_OBJECT` (holes fail cleanly and bail to the general body), probe the 4-entry `Pic4` inline fast path (`1..=4` shapes, verifying `_slot < _eic_{obj}` inline capacity before dereference), perform unboxed `double` math, decrement fuel cleanly per chunk, and reload all `live_at_loop_top` registers after `ibex_slow_budget`.
  - If ANY guard fails mid-chunk (e.g., hole/non-object element, PIC miss, overflow-slot object, non-number property value), write back the exact committed state up to iteration `_k` (registers `ra = _k` and completed accumulator values up to `_k - 1`, `budget -= (_k - _i)`) and jump straight to the general AOT loop body for iteration `_k` — **zero rollback, exact deterministic fuel, 100% identical to interpreter!**

### 2.3 Part 2 Acceptance Criteria
- `j1-1shape/2/4` on Apple M5 Pro AOT drops from `0.63–0.82 ms` to **`<= 0.30 ms`** (`>= 2.5×` faster).
- Constant-size template copy (`copy_slots_fast`) cleans up `NewObjectWithBuffer` across AOT with zero regressions on `j4-schema` or `j5-gen`.
- 100% parity with interpreter across all 39/39 conformance tests in AOT mode, `ibex-aot` integration tests (including exact deterministic fuel `--step-fuel 1` parity, `IBEX_GC_STRESS=1`, and Clang UBSan).

---

## Part 3: Fast C-ABI Host Property Accessors (`PIC_FAST_ACCESSOR`) — Deferred (Option 3A)

Unanimously deferred by the 4-family panel (`Neon` 95%, `Fable` 90%, `Astra` 98%, `Grok 4.7` 90%). Do **not** add `PIC_FAST_ACCESSOR` or `CellKind::HostObject`:
- Cross-language data movement in `ibex3` + Exact3 is already served by `LLP 0007`'s four coarse native-memory primitives (`SharedBytes`, `TypedSlab`, `FrameBuffer`, `OpaqueHandle`), which work identically across Rust, Swift, Kotlin, and Web without per-property FFI or moving-GC pointer hazards.
- Reopen only if a measured Exact3 / Web-API / Expo Module profile identifies host accessor dispatch as a top app-turn bottleneck — and even then, prefer optimizing prototype `NativeFn` accessor caching or data-property materialization over raw C callbacks in `Pic4`.

---

## Implementation & Measured Results (2026-12-04)

Parts 1 and 2 are implemented across `crates/ibex-vm/src/{json.rs,json_stringify.rs,builtins.rs,dispatch_abi.h,string.rs}` and `crates/ibex-aot/src/{analyze.rs,loop_opt.rs,emit.rs,fast_leaf.rs}` (after two-model blind code review by Fable and Astra — fixing mixed-array GC slot-length publication, `DenseArrayReadLoop` inline-capacity and null-storage guards, C11 `restrict` removal, full live-set reload across budget polls, exception-handler liveness guard, `u16` key-prefix widening, callable `toJSON`, out-of-line `MaybeUninit` inline-JSON stack buffer, and `i64::MIN` formatting).

Measured on Apple M5 Pro (`bench/run.mjs --engines ibex3,ibex3-aot --samples 5`, `1.22 MiB` stripped runtime binary, `+0.00 MiB` growth):

| Workload | `ibex3` Before (Interp / AOT) | `ibex3` After LLP 0008 (Interp / AOT) | Chamois Reference (Interp / AOT) |
|---|---:|---:|---:|
| **`j1-1shape`** | `1.40` / `0.63 ms` | **`0.91–1.35`** / **`0.12–0.21 ms`** | `3.19` / `0.11 ms` |
| **`j1-2shape`** | `1.42` / `0.71 ms` | **`1.00–1.35`** / **`0.13–0.22 ms`** | `3.95` / `0.17 ms` |
| **`j1-4shape`** | `1.45` / `0.82 ms` | **`1.00–1.47`** / **`0.22–0.28 ms`** | `4.02` / `0.20 ms` |
| **`j3-json-1m`** | `3.19` / `3.10 ms` | **`1.45–1.74`** / **`1.26–2.27 ms`** | `0.89` / `1.53 ms` |
| **`j4-schema`** | `3.77` / `3.45 ms` | **`2.56–3.72`** / **`2.91–3.72 ms`** | `6.20` / `3.46 ms` |

*(Linux x86-64 `j3-json-1m` split also dropped from `6.00 ms` (`2.40 ms` parse + `3.60 ms` stringify) to `4.00 ms` (`2.00 ms` parse + `2.00 ms` stringify).)*

