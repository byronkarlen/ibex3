# LLP 0001: ibex3 VM Architecture

**Type:** RFC
**Status:** Active
**Systems:** Core, VM, Heap, Bytecode, Compiler, Seam, CapSec
**Author:** Charlie Cheever
**Date:** 2026-12-02
**Revised:** 2026-12-02 (Pass 2 finalization from Astra, Fable, and blind Gemini: in-cage headers + 64-bit external backing pointers for >16 KiB payloads and dropped segment fallback; single C interpreter source with macro-selected `musttail`/`switch` dispatch; minimal flat CFG/SSA IR from Phase 1 with split op-count/dispatch gate attribution; lazy per-function `.ibc` verification on first call; `HostArena` copy-on-promotion lifecycle; strictly 1-byte ASCII/Latin-1 + 2-byte UTF-16 strings; complete shared intrinsic-graph hardening; unified resource-budget contract across interpreter, native built-ins, and `libregexp` port. Earlier: Pass 1 revisions from Astra, Fable, Grok 4.7, and blind Gemini.)
**Related:** LLP 0000

## Summary

This RFC specifies the proposed architecture for **ibex3**, Exact3's JavaScript and TypeScript VM, and the phased execution plan to prove it meets or beats pinned Hermes (`hermes-v260318099.0.4`, HBC 99, compressed pointers enabled) on boot time, execution time, and resident memory before investing in the full ECMAScript built-in tail.

**Why a fresh Rust VM instead of forking Hermes?** Forking Hermes keeps Exact3 tied to a large C++ codebase, per-platform CMake/ICU release bundles, and a permanent patch stack, gives poor agent legibility, and forces C++/JSI glue across Exact3's Rust data layer. The Hermes performance bar is the **entry fee**; a Rust-native, agent-legible VM with direct Rust/Contract data sharing, built-in capability-security invariants, and a relocatable snapshotable heap is the prize.

Core design choices:

1. **Interpreter-first (no JIT now, zero-cost JIT seam); AOT `.ibc` bytecode + single C dispatch kernel.** Compact variable-width wire bytecode (mmap-able, OTA-shippable, header-validated eagerly at load and instruction-verified lazily per function on first call, executed directly without predecoding) driven by **one single C interpreter source** whose dispatch macro compiles to Clang `[[clang::musttail]]` (with `#if __has_attribute(preserve_none)`) on `arm64`/`x86-64` and to a portable `switch` loop for `wasm32`/reference builds — zero dual-language hot-path duplication, checked directly with `static_assert` layout parity, Clang ASan/UBSan, `IBEX_GC_STRESS=1`, and Lean 4 differential testing.
2. **64-bit NaN-boxed register `Value` + 32-bit `SmallValue` heap slots from Phase 1.** Registers hold uniform `f64`/NaN-boxed 64-bit values; heap slots hold 32-bit `SmallValue` (compressed pointer / 29-bit Smi / immediates / boxed double, matching Hermes's default 64-bit `HermesValue32` layout) paired with unboxed `PackedDouble` arrays. Baking 32-bit slots and store GC-safepoints in from Phase 1 avoids a Phase 2 VM rewrite to hit Hermes RSS.
3. **Contiguous iOS-safe compressed-pointer cage (`cage_base + offset32`, required heap cap) + external backing for >16 KiB payloads + STW generational GC.** A page-aligned reservation sized to the realm's required `max_heap_size` (64–256 MiB, no mandatory 4 GiB VA reservation and no incompatible non-contiguous 4 MiB segment fallback) holds GC cell headers and small objects (≤ 16 KiB). All >16 KiB payloads (`ArrayBuffer`, large strings, large tables) are small in-cage GC header cells pointing via 64-bit pointer to GC-swept external Rust allocations (never copied, serialized by content in snapshots).
4. **Hidden classes + 4-entry PICs + complete override-safe intrinsic hardening.** Lockdown hardens the **entire shared intrinsic graph** (global bindings, constructors, namespace objects like `Math`/`JSON`, and prototypes) with an `immutable_prototype` flag that rejects direct prototype mutation while allowing derived objects to assign shadowing own properties (avoiding the ECMAScript override mistake). Prototype-chain PICs always keep their epoch check.
5. **Memory-safe Exact3 Contract/Rust seam + 1-byte/2-byte strings.** Eagerly materialize small flat Contract rows into bump-allocated, pre-shaped ordinary JS objects. Keep strings strictly **1-byte (ASCII/Latin-1) or 2-byte (UTF-16)** inside the VM (SIMD ASCII scan wraps pure-ASCII Rust UTF-8 strings zero-copy via `HostArena`, transcoding only non-ASCII UTF-8 to UTF-16). `HostArena` uses **copy-on-promotion**: zero-copy `(ptr, len)` with zero finalizers in the nursery, copying surviving strings into old-gen GC storage (and promoting surviving large `ArrayBuffer`s to owned external-payload handles) at minor GC / turn end so arenas release deterministically with zero UAF and zero pinning leaks.
6. **Oxc frontend + minimal flat CFG/SSA IR compiler from Phase 1.** Compiler and interpreter evolve together from Phase 1 on a minimal flat CFG/SSA IR (basic blocks, Mem2Reg, local/loop numeric & TDZ propagation, copy-prop/DCE, linear-scan coalescing regalloc), avoiding a Phase 2 middle-end rewrite; Phase 1 exit gate attributes compiler op-count ratio and interpreter speed separately.
7. **Unified resource-budget contract + ported `libregexp` + deferred `eval`.** One resource-budget contract covers the interpreter, native built-ins, register stacks, shape/IC tables, external payloads, and RegExp (via a Rust port of QuickJS `libregexp` with cooperative polling/allocator hooks + SIMD `memchr` literal prefilter, link-by-use). Runtime `eval` shares `ibex-compile` behind an optional feature flag in Phase 3.

## 1. Lessons from prior art

| Source | What we take | What we improve or avoid |
|---|---|---|
| **Hermes** (`hermes-v260318099.0.4` / Static Hermes line: `HermesValue.h`, `SmallHermesValue.h`, `CompressedPointer.h`, `HadesGC.h`, `HiddenClass.h`, `Interpreter.cpp`, `BytecodeList.def`, Hermes memory modes) | Variable-width AOT register bytecode with constant literal buffers (`NewObjectWithBuffer`, `NewArrayWithBuffer`); 64-bit NaN-boxed register values + 32-bit `HermesValue32` heap slots (enabled by default on 64-bit builds via `HERMESVM_ALLOW_COMPRESSED_POINTERS=ON`); generational bump-pointer nursery + cheap young-gen write barrier; lazy property-map creation ("map stealing"); iOS-safe non-4GiB memory reservations. | Classic Hermes's `GetById` IC is monomorphic (1 entry), causing a ~1.75× cliff at 2 shapes; `Call1`–`Call4` copy arguments; C++ computed-goto still spills registers across slow paths; Hades concurrent barriers add complexity unnecessary off the UI thread. We target 4-entry PICs, zero-copy register-window calls, `musttail` + `preserve_none` pinned-register dispatch, and STW generational GC. |
| **Bun / JavaScriptCore** (`JSCJSValue.h`, `LowLevelInterpreter64.asm`) | Pinned hardware registers (`PC`, `frame`, `cage_base`, `ic`, `vm`); zero-copy caller/callee frame windows; clean frame/IC/slow-path seams for optional future tier-up; fast SIMD string/JSON ops. | No JIT tiers now; no dual-arch hand-written assembly interpreter (JSC only sustains LLInt via its `offlineasm` DSL). |
| **V8** (`ptr-compr-inl.h`, `elements-kind.h`, `bytecodes.h`) | `ElementsKind` array lattice (`PackedDouble`, `PackedValues`, `HoleyValues`, `Dictionary`) so numeric loops never box doubles into 32-bit heap slots; clean feedback side tables separate from immutable bytecode. | No mandatory 4 GiB process-global aligned cage (fails iOS default entitlements per VM); register ISA over pure accumulator to cut interpreter dispatch count. |
| **`expo/exact3` LLP 1189** | Confirmed that shape-aware Contract/Rust sharing beats JSON by >10×; AOT bytecode + launch snapshots beat Hermes HBC on cold start; §12 prototype confirmed contiguous bump arenas, zero-copy register windows, flat closures, and uniform-double registers close the microkernel gap. | `#![forbid(unsafe_code)]`, `match` dispatch, handle-table + 16 KiB committed-page overhead, single-generation GC, and naive compiler output (~4.5× extra instructions) missed Hermes badly on Zod/Effect throughput and RSS. |

## 2. Target platforms, pinned comparator, and performance bars

### Platforms
- **Primary targets:** `aarch64-apple-ios`, `aarch64-apple-darwin`, `aarch64-linux-android`, `x86_64-unknown-linux-gnu` (CI and benchmark host).
- **Portable target:** `wasm32` (uses the portable Rust interpreter backend when needed; web host continues using the browser's engine by default).

### Pinned comparator
- **Primary comparator:** **`hermes-v260318099.0.4`** (commit `d412d3bd851278712c20cca25d094e32641a0465`, HBC 99, `hermesc -O`, compressed pointers / `HermesValue32` enabled) — the exact Hermes release Exact3 currently ships.
- In Phase 0 we also verify whether a newer Static Hermes / Hermes V1 release supersedes it for Exact3 and record both in the benchmark ledger if different.

### Reference benchmarks and bars

The product bar in [rules/RULES.md](../rules/RULES.md) is **≤ 1.0× Hermes** on boot time and execution time, measured on identical JS/TS source bodies and pinned CPU:

| Bar | Workloads | Target vs. pinned Hermes |
|---|---|---|
| **Cold boot (J8)** | Realm creation + load AOT bytecode + first checked answer (small, 512-string, and 1,400-string modules; with and without launch snapshot) | **≤ 1.0× Hermes HBC** (target ≤ 0.7× with template intrinsics + mmap bytecode) |
| **Tight / polymorphic loops (J1)** | 8,192 dot products over 1, 2, and 4 object shapes (compiled from source) | **≤ 1.0× Hermes** on all shapes |
| **Contract/Rust seam (J2)** | 512 & 4,096 six-field rows in, out, and full transform | **≤ 1.0× Hermes HostObject** and **< 1.0 ms** each way at 4,096 rows |
| **JSON & strings (J3)** | 1 MiB & 4 MiB `JSON.parse` / `JSON.stringify` round trips | **≤ 1.0× Hermes** (SIMD-accelerated) |
| **Allocation-heavy libraries (J4, J5, J6)** | Zod schema validation (10k records), Effect generators (10k steps), Marked Markdown render (~200 KB) — run in the **shipped hardened profile** | **≤ 1.0× Hermes** throughput, **≤ 1.2× Hermes** peak RSS above process baseline |
| **Typed arrays (J7)** | 16 MiB `Uint8Array` fill + reduction | **≤ 1.0× Hermes** (SIMD-accelerated) |
| **Binary size** | Stripped `arm64` core VM (without parser/`eval`/`Intl`/`RegExp`) | **< Hermes lean archive** (target ≤ 1.5 MB core; optional units link-by-use) |

## 3. Core VM architecture

### 3.1 Value representation: 64-bit register `Value`, 32-bit heap `SmallValue`

**Register value (`Value`, 64-bit NaN-boxed):**
- Numbers have one representation in registers: IEEE-754 `f64` (all NaNs canonicalized to quiet NaN `0x7ff8_0000_0000_0000`, `-0.0` preserved).
- `raw < 0xfff9_0000_0000_0000` → `f64` number (one unsigned compare guards arithmetic).
- Immediate tags (`0xfff9`..`0xfffb`): `Empty` (hole/TDZ), `Undefined`, `Null`, `Bool`, `Symbol(u32)`, `BuiltinId(u32)`, `HostCap(u32)` (unforgeable capability handle).
- Heap pointer tags (`0xfffc`..`0xffff`): `String`, `BigInt`, `Object`, `Cell` — lower 32 bits hold `HeapPtr32` (byte offset from `cage_base`, 8-byte aligned).

**Heap slot value (`SmallValue`, 32-bit, from Phase 1):**
- Object property slots, `PackedValues`/`HoleyValues` array slots, and closure environment cells store 32-bit `SmallValue` (matching Hermes's `HermesValue32` default on 64-bit):
  - Low 3 tag bits (free because all heap cells are 8-byte aligned): `Object`, `String`, `BigInt`, `BoxedDouble`, `SmallInt` (signed 29-bit integer, `[-2^28, 2^28 - 1]`), `Symbol`, `BoolAndUndefined`, `EmptyAndNull` (plus `HostCap` via extended tag).
  - Unpacking `SmallValue → Value` on read is branch-free/1-branch for pointers, Smis, and immediates; `BoxedDouble` loads the 8-byte `f64` from the cage.
  - Storing a non-Smi `f64` into a `SmallValue` slot allocates a 16-byte `BoxedDouble` in the bump nursery — therefore **every heap store (`PutById`, `PutByVal`, `PutEnv`) is designed as a GC safepoint from Phase 1** (preventing a Phase 2 rewrite!).
  - Numeric arrays (`PackedDouble`) store raw unboxed `f64`s directly in their backing buffer so numeric loops never allocate `BoxedDouble`s.

### 3.2 iOS-safe heap cage and stop-the-world generational GC

**iOS-safe contiguous virtual address cage (`cage_base + offset32`):**
- Reserve a contiguous, **page-aligned** virtual address range sized to the realm's **required** `max_heap_size` (e.g., 64–256 MiB, committing physical pages on demand) — **never** a mandatory 4 GiB aligned reservation (which fails iOS default VA entitlements) and **no** non-contiguous 4 MiB segment fallback (which breaks single-instruction decompression).
- Decompression is **one instruction** using addition (`add x0, x_base, w1, uxtw` on `arm64`; `lea rax, [r_base + rcx]` on `x86-64`), with `cage_base` pinned in a register by the `musttail` kernel.
- **Large payloads (> 16 KiB):** All >16 KiB variable payloads (`ArrayBuffer` backing stores, large strings, large `Array`/`Map`/`Set`/dictionary buffers) are represented by a small **in-cage GC header cell** holding a 64-bit pointer to an external Rust allocation, tracked on a GC-swept external-payload list (never copied, never fragmenting the cage, serialized by content in snapshots).
- Fixed cage regions:
  - `[0, TEMPLATE_END)`: small per-realm intrinsic template block (~16–32 KiB copied from a static template at realm creation in ~2–5 µs, trivially supporting per-realm identity, optional host shim window, and Test262 mutable mode).
  - `[TEMPLATE_END, NURSERY_END)`: contiguous bump-pointer **young generation (nursery)** (e.g., 512 KiB–4 MiB, demand-paged).
  - `[NURSERY_END, cap)`: **old generation** (two-semi-space compacting copy collector for small ≤ 16 KiB cells; see `crates/ibex-heap/src/gc.rs`).

**Stop-the-world generational GC & unified memory accounting:**
- **Minor GC (nursery):** Fast bump allocation (`ptr = bump; bump += size; if bump > limit { slow_alloc() }`). Precise Cheney copying evacuation into old gen; dead short-lived objects cost zero work.
- **Major GC (old gen):** Stop-the-world two-semi-space copying compaction when old-gen live bytes pass `max(2 × live, live + 512 KiB)` or before exceeding the hard byte cap; sweeps unmarked external >16 KiB payloads (`ExternalPayload`) and runs transitive `WeakMap`/`WeakSet` ephemeron fixpoint marking.
- **Write barrier:** Single unsigned range check on the container offset: `if unlikely((obj_off - TEMPLATE_END) >= NURSERY_SIZE && is_nursery_ptr(val)) { record_remembered(obj_off); }`. Writes to young-gen objects never fire the barrier.
- **Rooting:** Contiguous JS register stack scanned directly; Rust slow paths currently use an indexed handle stack (`VmRoots::handles`) verified continuously by `IBEX_GC_STRESS=1` (collect at every allocation) and Clang ASan/UBSan on the shipping C kernel, upgraded to type-checked `Handle` / `RootScope` / `&'a Vm` borrowed views + persistent `HostRoot`s in LLP 0005.001.
- **Unified byte cap & snapshots:** **All** realm-attributable memory — committed cage pages, external >16 KiB payloads, register stack, shape/IC tables, `HostArena` live bytes, and native built-in / `libregexp` working memory — counts against one hard realm byte cap (clean `OutOfMemory` containment). Turn-boundary snapshots evacuate the nursery (promoting/flattening any `HostArena` strings), serialize live cage bytes + realm tables, and serialize external payloads by content.

### 3.3 Object model, hidden classes, and inline caches

- **Hidden classes (`Shape`):** Immutable transition tree in a dense per-realm array indexed by 32-bit `ShapeId`.
  - Inline slot capacity fixed by root shape (object literal count, constructor instance shape, or 4 inline slots for `{}`), with an overflow `SmallValue` array beyond inline capacity.
  - Hermes-style lazy property map + map stealing on transition; dictionary mode past 64 properties or non-tail deletion.
  - Class flags pack `dictionary_mode`, `has_index_like_props`, `may_have_accessor`, `frozen`, and `immutable_prototype` into one byte.
- **Polymorphic inline caches (PICs):**
  - Per-function side table (`IcSlot`): inline **4-entry polymorphic cache** (`[(ShapeId, u32 slot_or_proto_info); 4]`), falling back to a small realm-wide megamorphic cache before slow lookup.
  - **Prototype-chain hits ALWAYS validate `proto_epoch`** (one load + compare): even when the cached holder is an immutable intrinsic, an intermediate mutable prototype could acquire a shadowing property, so holder immutability never skips the epoch check.
  - Absent-property reads cache `(receiver_shape, proto_epoch)`.
- **Arrays (`ElementsKind`):** `PackedDouble` (raw unboxed `f64`s), `PackedValues` (`SmallValue`), `HoleyValues`, `Dictionary`.
- **Strings (strictly 1-byte ASCII/Latin-1 or 2-byte UTF-16):** Compact header (`is_two_byte`, length in code units, cached hash) + inline bytes (≤ 16 KiB), external >16 KiB payload pointer, rope/cons concatenation (flattened lazily), or nursery `HostArena` 1-byte ASCII slice. Keeping strictly 1-byte and 2-byte encodings inside the VM guarantees $O(1)$ UTF-16 indexing, matches `libregexp` directly, and avoids $O(N^2)$ UTF-8 indexing cliffs; SIMD (`NEON` / `SSE2` / `AVX2`) accelerates ASCII checks, UTF-8→UTF-16 transcoding at the seam, search, and JSON.

### 3.4 Bytecode ISA and `musttail` dispatch

- **Wire & execution format (`.ibc` v2, direct variable-width execution, lazy per-function verification):**
  - Compact IBC v2 container (4-byte packed string directory + suffix/overlap + lex-locality string storage, deduplicated SLP literal templates, varint-packed function headers, ULEB128/zigzag delta debug line tables filtered to observable PCs) and 147-opcode variable-width register ISA (8-bit opcode + 8-bit registers + narrow 8-bit/16-bit operand/branch encodings `0x70..=0xA2`, fused `GetUpvals`, `JTypeOf`/`JTypeOf8`, `ThrowError`/`ThrowError8`, `IterOpen`/`IterNext`/`IterClose`, `RequireObject`, `GetByIdx`/`PutByIdx`, `JNullish`/`JNotNullish`, `CallThis0/1/2`, `DefineOwn`, and whole-module `optimize_layout` frequency-sorting & branch relaxation).
  - Mmap-able directly with zero parsing and zero load-time instruction decoding (protecting cold boot and code RAM).
  - **Two-stage verifier:** File header, section bounds, and table sizes are verified eagerly at load (`O(1)`). Each function's instruction stream (jump targets, register bounds, constant/IC/function indices, handler ranges, 36-entry `CallBuiltin` allowlist including `IterRest=575`) is verified **lazily on first call** via a `verified` flag on `FunctionCode` (or verified eagerly at OTA install time) so cold boot pays zero cost for uncalled functions.
- **Single-sourced C dispatch kernel (`IBEX_USE_CGOTO` computed-goto / `switch` macro) — zero dual-language hot-path duplication:**
  - **One C interpreter TU** (`crates/ibex-vm/src/dispatch.c` + `#include`d handler slices `dispatch_{arith,obj,call,shared}.inc.c` inside `ibex_dispatch_enter`) owns the hot-path handlers (PIC lookup, `SmallValue` unpack/pack, bump alloc, write barrier, register-window calls, `ElementsKind` fast paths, zero-alloc `ibex_try_iter_next_raw` iterator stepping), with `static_assert` compile-time checks verifying exact struct/offset parity with Rust's `#[repr(C)]` types:
    - On Clang/GCC `arm64` & `x86-64`: dispatch compiles as a single computed-goto (`IBEX_USE_CGOTO`) function keeping `vm`/`ip`/`regs`/`cage`/`ics`/`budget` pinned in registers with zero per-op prologue/epilogue (superseding the Phase 0 `[[clang::musttail]]` prototype in production `dispatch.c`, with the 256-entry jump table and opcode macros generated into `OUT_DIR/ibex_isa_gen.h` from `ibex_bc::spec::OPCODE_SPECS` per LLP 0005.002).
    - On `wasm32` / portable builds: the exact same C source compiles with the dispatch macro expanding to a standard `switch` loop.
    - Verified directly with Clang ASan/UBSan, `IBEX_GC_STRESS=1`, Hermes/Test262 differential testing, and Lean 4 executable core-ISA differential testing ([LLP 0002](./0002-formal-verification-with-aristotle.rfc.md)).
    - Targeted `global_asm!` is reached for only if a specific hot handler loses to Hermes in Phase 2 profiling.
- **Zero-copy call frames:** Contiguous register stack (accounted against the realm's resource budget, with explicit depth limit); caller places arguments at the top of its live register window so callee's `frame_regs` starts directly on the arguments; fixed 32-byte `CallFrame` header.
- **Specialized opcodes:** `AddN`/`SubN`/`MulN`/`DivN`, fused compare-and-branch (`JLess`, `JLessN`, `JStrictEq`, `JNotStrictEq`, `IncAndJLess`), short calls (`Call0`–`Call4`), `GetById`/`PutById` with 8-bit IC slot index, `NewObjectWithBuffer`/`NewArrayWithBuffer`, `GetEnv`/`PutEnv`.
- **Unified resource-budget contract (interpreter + native built-ins + RegExp):** Back-edge and call-entry checks decrement a budget register (~1 cycle/iteration), **and** expensive native built-ins (loops in `Array`/`String`/`JSON`, `libregexp` execution, and optional runtime `eval`) cooperatively poll the same interrupt/budget hook and charge temporary working allocations to the realm's byte cap.
- **Zero-cost door open for a future JIT (or native AOT tier):** No JIT, W^X, OSR, or deopt is built now. Four choices already required by the `musttail` interpreter — uniform `CallFrame` header + register window, immutable `.ibc` separated from mutable `IcSlot` side tables + callable `entry_ptr` on `FunctionCode`, clean 3-address register opcodes with no hidden cross-instruction state, and C-ABI slow-path helpers — keep a future Sparkplug-style baseline JIT or native AOT backend straightforward at zero cost today.

### 3.5 TypeScript frontend and AOT compiler (`ibex-compile`)

- **Oxc frontend from Phase 1:** `oxc_parser`, `oxc_semantic`, and `oxc_transformer` parse full ES2024+ and strip/lower TypeScript in pure Rust.
- **Compiler IR (`ibex-compile`):** Currently lowers Oxc AST into a compact label-relaxation bytecode IR (`crates/ibex-compile/src/ir.rs`) with scope/capture analysis, constant folding, property CSE, move forwarding, numeric loop specialization (`AddN`/`IncAndJLessN`), and `NewObjectWithBuffer`/`NewArrayWithBuffer` literal packing; remaining ES2024 source-text rewrites are replaced with AST-direct IR lowering in LLP 0005.003.
  - **Compiler optimization Wave 1 (implemented 2026-12-02, Codex):** Fuse comparisons in conditional branches; preserve repeated data-property reads in a basic block across temporary-register reuse, invalidating at calls, stores, deletes, and control edges; coalesce result moves and delete dead initial loads. Inline immutable top-level function declarations with one small return expression (cost ≤24), parameter-only references, and no calls, closures, `this`, or `arguments`. Keep `opaque(...)` call and allocation boundaries; return-value proofs may specialize numeric sums without removing those calls.
  - **Counted loops and captures:** Hoist an array's binding and length only after proving its identity, lack of escaping aliases, and absence of length-changing writes during the loop, including nested functions. Emit `IncAndJLessN` for numeric counters with no body writes. Capture a `for (let ...)` iteration binding by value only when nested functions capture it in the body and every write is in the owning loop's update; header captures and body/nested writes retain per-iteration cells. Arrows capture lexical `this` only when their body or a nested arrow uses it. Full canonical answers and opcode-shape regressions run in the compiler tests alongside the independent execution oracle.
  - **Phase 2+ passes (layered onto the same IR as J4/J5 profiling demands):** General LICM and inlining, accessor-aware CSE, `async` state-machine lowering, and IBC v2 density passes (contiguous upvalue hoisting + `GetUpvals` fusion, `typeof` branch fusion, redundant constant-load dedup, constant-branch folding + DCE, `LoadThis` hoisting, loop-compressed spilled-frame prologues, small-loop-body duplication gate, wide-atom fallback, JSX props `NewObjectWithBuffer` packing, and dead-atom pruning).
- **Optional runtime `eval` (Phase 3):** Linked behind a Cargo feature (`eval`) invoking the same pure-Rust `ibex-compile` crate; apps that don't use `eval` link zero compiler bytes.

## 4. Contract and Rust data-sharing seam

Exact3's Contract data layer (`exact_plan::Value` / `Shape` — `Number`, `Bool`, `String`, `Unit`, `Option<T>`, `List<T>`, `Record<Vec<(String, Shape)>>`) crosses into `ibex3` without JSON serialization and with memory-safe lifetimes:

- **Batch/arena-level ownership (`HostArena`) with copy-on-promotion:** A Contract call or collection window registers one `HostArena` on the turn holding the Rust refcount for that batch's backing strings and byte buffers.
  - At the seam, a SIMD ASCII scan (~20+ GB/s) wraps pure-ASCII Rust UTF-8 strings **zero-copy** as 1-byte external nursery cells pointing into `HostArena` (**zero per-cell `Arc`s, zero nursery finalizers**), while transcoding only non-ASCII UTF-8 strings directly into 2-byte UTF-16 GC strings.
  - **Copy-on-promotion (eliminating UAF and whole-arena pinning):** When minor GC evacuates the nursery (or at turn end before releasing the turn's `HostArena`), any *surviving* `HostArena`-backed string is copied into normal old-gen GC string storage, and any *surviving* large `ArrayBuffer` is promoted to an owned external-payload handle. The `HostArena` then releases deterministically at turn end with zero dangling pointers and zero memory pinning!
- **Eager pre-shaped flat rows (default for small records like J2):** Registering a Contract `Shape::Record` pre-builds its `ShapeId` in the realm. Incoming flat rows (e.g., J2's 4,096 six-field rows) bump-allocate directly into ordinary nursery JS objects with that `ShapeId` (~50 µs total!) and `HostArena` zero-copy ASCII strings. This gives true native `GetById` PICs, ordinary mutation, and zero COW machinery.
- **Laziness at the cursor boundary:** Windowed collection cursors yield pre-shaped row objects on demand per step rather than materializing an entire table up front. *(Lazy `RecordView` is in `NOT-DOING.md` unless a wide unread-field workload measures slow.)*
- **Answers back to Rust:** Read directly by slot index from the JS object's known `ShapeId` (falling back to property lookup if shape changed), validating types by field path with zero JSON text.

## 5. Capability security invariants (Phase 1)

Designed into the VM core from day one with **0% overhead** on normal JS execution:

1. **Complete shared intrinsic-graph hardening (override-safe Exact3 profile):**
   - Realms initialize intrinsics from a tiny (~16–32 KiB) static template into `[0, TEMPLATE_END)`.
   - After any optional host shim/polyfill window, `lockdown_intrinsics()` hardens the **entire shared intrinsic graph** — built-in global bindings (e.g., `Object`, `Array`, `Error`, `Promise`, `JSON`, `Math`, `Reflect`), constructors and their static methods (e.g., `Object.freeze`, `Object.defineProperty`), namespace objects, and built-in prototypes — so one module cannot replace `Object.freeze` or monkey-patch a constructor to intercept another module's genuine capabilities.
   - Built-in prototypes carry an `immutable_prototype` flag that **rejects all direct writes, definitions, deletions, and prototype changes on the prototype itself**, while **`[[Set]]` on derived objects creates shadowing own properties** (avoiding the ECMAScript `OrdinarySetWithOwnDescriptor` override mistake so `this.name = "ZodError"`, `obj.toString = fn`, and `proto.constructor = Sub` work in strict modules without slow SES accessor shims).
   - User-frozen objects (`Object.freeze`) retain standard ECMAScript `writable: false` semantics; an explicit mutable-intrinsics mode supports Test262 runs that mutate globals. **All Exact3 library benchmarks (Zod, Effect, Marked) run and are tested in the shipped hardened profile.**
2. **Capability-free `globalThis` + unforgeable `HostCap` values:** No I/O, network, storage, or secret API sits on `globalThis`. Capabilities enter modules solely as lexical/parameter bindings carrying opaque, unforgeable `HostCap(u32)` handles owned by the Rust host; permission checks happen once at the Rust host-call boundary.
3. **No ambient mutable built-in state:** Exclude legacy mutable statics (`RegExp.$1`–`$9`, `Function.prototype.caller`) and route clock/PRNG/locale through the realm's host trait.
4. **Scoped `eval` by construction:** Direct `eval` (Phase 3) sees only the caller's lexical scope; indirect `eval` and `new Function` see only the capability-free `globalThis`.

Exact3's grant manifest format and host capability families stay outside the VM in Exact3's host layer.

## 6. Verifiability and agent-friendliness

- **Always-on (zero or near-zero hot-path cost):** Lazy per-function `.ibc` bytecode verifier; unified realm resource budget (cage + external payloads + stacks + tables + native/RegExp polling); deterministic host trait (clock/PRNG/locale); relocatable `offset32` cage snapshots.
- **Formal verification in Lean 4 + Aristotle ([LLP 0002](./0002-formal-verification-with-aristotle.rfc.md)):** Machine-checked proofs (asynchronous, off the 60s gate) for `Value`/`SmallValue` tag disjointness, `.ibc` verifier soundness, `HostCap` unforgeability & `immutable_prototype` soundness, generational GC/write-barrier completeness, and PIC equivalence, plus executable Lean 4 core-ISA differential testing.
- **Test / agent / debug modes (off in production hot paths):**
  - **Direct C kernel sanitization:** Clang ASan/UBSan + `IBEX_GC_STRESS=1` + `static_assert` Rust↔C layout checks on the shipping C kernel.
  - **Oracle differential testing:** Test262 and Exact3 workloads run differentially against pinned Hermes, QuickJS-ng, Bun (JSC), and Node (V8).
  - **Structured VM inspection:** Machine-readable JSON diagnostics (`disasm`, `inspect-heap`, `profile-ic`, `bench-compare`) for autonomous agents.

## 7. Phased implementation plan and exit gates

### Phase 0 — Benchmark harness & architecture lock (now)
- Stand up the Rust workspace (`Cargo.toml`) + Lean 4 `formal/` package and reproducible benchmark harness (`bench/`) comparing against pinned Hermes (`hermes-v260318099.0.4`, `hermesc -O`), QuickJS-ng, Bun (JSC), and Node (V8) on idle pinned hardware (`expo-build-450a`).
- Validate the page-aligned sized `cage_base + offset32` reservation on iOS entitlement constraints and lock the `musttail` dispatch kernel design.

### Phase 1 — Prove the core + CFG/SSA compiler beats Hermes
- Build together so the ISA is shaped by real compiled code:
  - Sized `cage_base + offset32` heap + external >16 KiB payload list + STW generational GC (`ibex-heap`)
  - 64-bit register `Value`, 32-bit `SmallValue` heap slots (with store safepoints), `PackedDouble` arrays, 1-byte/2-byte strings, hidden classes, 4-entry PICs (with kept epoch checks), complete override-safe intrinsic hardening (`ibex-vm`)
  - Compact `.ibc` wire format + lazy per-function verifier (`ibex-bc`)
  - Single C interpreter source (`musttail` / `switch` macro) with `static_assert` Rust↔C parity + unified resource-budget helper hooks
  - Oxc frontend + minimal flat CFG/SSA IR compiler (`ibex-compile`)
  - Lean 4 + Aristotle Targets 1, 2, 4 (`formal/`)
- **Phase 1 Exit Gate (real JS/TS source, same source into `ibex3c` and `hermesc -O`, with separate compiler vs. interpreter attribution):**
  - **Cold boot:** `boot-empty`, `boot-512str`, `boot-1400str` ≤ 1.0× Hermes HBC (target < 3.0 ms, < 5 MiB RSS).
  - **Runtime binary size (`ibex3`, stripped):** < 1.5 MiB (vs. Hermes 6.94 MiB).
  - **Dynamic op-count ratio vs. `hermesc -O`:** ≤ 1.25× on J1 and core micro-ops (attributing compiler quality explicitly).
  - **Execution & RSS:** J1 (1/2/4 shapes), core micro-ops (`m-loop`, `m-call*`, `m-alloc-*`), and `j4-schema` (in the shipped hardened profile) all pass **≤ 1.0× Hermes** execution time and **≤ 1.2× Hermes** peak RSS, with `IBEX_GC_STRESS=1` and ASan/UBSan green.

### Phase 2 — Split gates for compiler, Contract seam, and core JS
Split into three independent gates so each subsystem can fail and be fixed on its own:
- **Gate 2A (Compiler & Core JS):** Complete core ES built-ins (`Object`, `Array`, `String` with SIMD, `Number`, `Math`, `Map`, `Set`, `Error`, `Promise`, generators, `async`/`await`, modules) + SSA optimization passes (CSE, LICM, generator lowering); **J1, J4 (real Zod), and J5 (Effect)** pass in the hardened profile at **≤ 1.0× Hermes** time and **≤ 1.2× Hermes** RSS.
- **Gate 2B (Contract/Rust Seam):** Build `ibex-seam` (`HostArena` with copy-on-promotion, eager pre-shaped rows, zero-copy ASCII strings / COW `ArrayBuffer`s, cursors); **J2** beats Hermes HostObject and clears **< 1.0 ms** each way at 4,096 rows.
- **Gate 2C (SIMD Built-ins & Core Conformance):** SIMD `JSON`, `TypedArray`/`ArrayBuffer`, Test262 runner, and Lean 4 Targets 3, 5, 6; **J3 (JSON)** and **J7 (TypedArray)** hit **≤ 1.0× Hermes** and core Test262 ledger is green on Linux x86-64 and Apple arm64.

### Phase 3 — Spec tail, ported `libregexp`, optional `eval`, snapshots, and Exact3 integration
- Integrate a Rust port of QuickJS `libregexp` (with cooperative poll/allocator hooks matching the unified resource-budget contract) + SIMD `memchr` literal prefilter as a link-by-use unit (**J6 Marked ≤ 1.0× Hermes**).
- Complete remaining ES spec features (`Proxy`/`Reflect`, `BigInt`, `WeakMap`/`WeakSet`/`WeakRef`/`FinalizationRegistry`, `Date`, link-by-use `Intl`) and push Test262 conformance.
- Wire optional, link-by-use runtime `eval` / `new Function` sharing `ibex-compile`.
- Wire turn-boundary snapshots, build-time launch snapshots, and Exact3's capability-grant host layer onto the Phase 1 `HostCap` hooks.

## 8. Deterministic resumable fuel (`crates/ibex-vm/src/fuel.rs`)

To support frame-budgeted UI execution, exact regression-testable operation costs, and bit-identical session replay across heterogeneous CPUs, `ibex3` implements **deterministic, resumable fuel accounting** directly in `VmState` and `dispatch.c`:

- **Two zero-overhead modes:**
  - `fuel_enabled = false` (default): `dispatch.c` keeps a large sentinel `fuel_budget_left` on the loop counter so normal execution pays zero branching overhead.
  - `fuel_enabled = true`: hosts grant a finite budget (`vm.set_fuel_budget(n)`); `dispatch.c` charges backward jumps (including `rel <= 0` self-loops), function calls, and native/RegExp/microtask steps monotonically and tracks exact `vm.fuel_spent()`.
- **Clean pause & resume:** When the budget reaches zero at a bytecode safepoint, `dispatch.c` flushes `fp`, `cur_ip`, and remaining budget and returns `DISPATCH_OUT_OF_FUEL`. `Vm::exec_main_with_fuel` returns `RunOutcome::OutOfFuel { spent }`, preserving the live call stack, registers, and heap across arbitrary host pauses; `vm.resume_with_fuel(additional)` resumes execution from the exact suspended instruction. On any terminal outcome (normal return, uncaught exception, OOM, or verifier error), `reset_paused_frames()` clears suspended frame state cleanly.
- **Unified budget coverage:** Microtask queue draining (`promise.rs`) charges fuel before popping each job, and RegExp backtracking (`regexp_exec.rs`) polls step budgets cooperatively so neither microtask loops nor pathological regexes can starve a frame.

## 9. Final verification results (2026-12-02)

Measured on `expo-build-450a` (pinned CPU 2, 5 samples, commit `49f8a72`, full ledger in [bench/results-final-450a.json](../bench/results-final-450a.json)):

| Metric / Workload | `ibex3` | Hermes | QuickJS-ng | Bun (JSC) | Node (V8) | `ibex3` vs Hermes |
|---|---:|---:|---:|---:|---:|---:|
| **Binary size (stripped)** | **0.87 MiB** | 6.94 MiB | 1.37 MiB | 88.46 MiB | 116.85 MiB | **8.0× smaller** |
| `boot-empty` | **2.37 ms (3.0M)** | 4.61 ms (9.1M) | 2.40 ms (3.1M) | 16.02 ms (31.5M) | 22.84 ms (43.9M) | **1.95× faster, 3.0× less RSS** |
| `boot-1400str` | **2.79 ms (3.3M)** | 5.21 ms (9.3M) | 6.03 ms (3.7M) | 17.65 ms (31.4M) | 26.07 ms (50.0M) | **1.87× faster, 2.8× less RSS** |
| `j1-4shape` | **2.35 ms (3.1M)** | 6.20 ms (9.9M) | 9.40 ms (4.5M) | 1.30 ms (41.6M) | 0.85 ms (52.8M) | **2.64× faster, 3.2× less RSS** |
| `j3-json-1m` | **3.23 ms (10.4M)** | 6.00 ms (19.4M) | 21.33 ms (10.6M) | 3.56 ms (44.0M) | 6.28 ms (52.6M) | **1.86× faster (beats Bun & V8)** |
| `j4-schema` | **7.93 ms (6.0M)** | 22.33 ms (15.1M) | 39.67 ms (6.9M) | 4.35 ms (75.1M) | 3.82 ms (61.5M) | **2.82× faster, 2.5× less RSS** |
| `j5-gen` | **1.69 ms (4.9M)** | 2.33 ms (12.9M) | 4.67 ms (3.1M) | 1.14 ms (45.3M) | 1.00 ms (52.5M) | **1.38× faster, 2.6× less RSS** |
| `j6-marked` | **0.69 ms (6.5M)** | 2.67 ms (13.3M) | 4.67 ms (3.9M) | 0.71 ms (37.0M) | 0.68 ms (47.8M) | **3.87× faster (beats Bun)** |
| `j7-u8-16m` | **106.53 ms (34.8M)** | 803.33 ms (41.1M) | 1107.00 ms (19.1M) | 13.31 ms (88.1M) | 17.64 ms (114.4M) | **7.54× faster, 1.2× less RSS** |
| All 21 workloads | **21/21 wins** | — | **21/21 wins** | **21/21 lower RSS** | **21/21 lower RSS** | **Clean sweep** |
| Gate 2B (`ibex-seam`, 4,096 rows) | **0.883 ms in / 0.766 ms out** | — | — | — | — | **Both < 1.0 ms** |
