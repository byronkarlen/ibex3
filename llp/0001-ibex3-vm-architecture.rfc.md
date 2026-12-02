# LLP 0001: ibex3 VM Architecture

**Type:** RFC
**Status:** Draft
**Systems:** Core, VM, Heap, Bytecode, Compiler, Seam, CapSec
**Author:** Charlie Cheever
**Date:** 2026-12-02
**Revised:** 2026-12-02 (incorporates Panel Pass 1 findings from Astra, Fable, Grok 4.7, and blind Gemini: iOS-safe sized `base + offset32` cage, 32-bit `SmallValue` heap slots from Phase 1, override-safe immutable intrinsics with kept prototype epoch checks, single Clang `musttail` + `preserve_none` dispatch kernel, eager pre-shaped flat rows + arena-owned zero-copy strings/buffers, Oxc + compiler moved into Phase 1 with split Phase 2 gates, STW generational GC, ported RegExp, and pinned Hermes comparator + fork disqualifier)
**Related:** LLP 0000

## Summary

This RFC specifies the proposed architecture for **ibex3**, Exact3's JavaScript and TypeScript VM, and the phased execution plan to prove it meets or beats pinned Hermes (`hermes-v260318099.0.4`, HBC 99, compressed pointers enabled) on boot time, execution time, and resident memory before investing in the full ECMAScript built-in tail.

**Why a fresh Rust VM instead of forking Hermes?** Forking Hermes keeps Exact3 tied to a large C++ codebase, per-platform CMake/ICU release bundles, and a permanent patch stack, gives poor agent legibility, and forces C++/JSI glue across Exact3's Rust data layer. The Hermes performance bar is the **entry fee**; a Rust-native, agent-legible VM with direct Rust/Contract data sharing, built-in capability-security invariants, and a relocatable snapshotable heap is the prize.

Core design choices:

1. **Interpreter-first (no JIT now, zero-cost JIT seam); AOT `.ibc` bytecode + single `musttail` dispatch kernel.** Compact variable-width wire bytecode (mmap-able, OTA-shippable, verified at load, executed directly without predecoding) driven by one thin C dispatch kernel compiled with Clang `[[clang::musttail]]` + `preserve_none` (pinning hot VM state in registers on both `arm64` and `x86-64` from one readable source), backed by a portable Rust `match` oracle (`wasm32`/Miri/differential testing). Targeted `global_asm!` is used only for individual hot handlers if Phase 2 profiling proves the C kernel loses to Hermes.
2. **64-bit NaN-boxed register `Value` + 32-bit `SmallValue` heap slots from Phase 1.** Registers hold uniform `f64`/NaN-boxed 64-bit values; heap slots hold 32-bit `SmallValue` (compressed pointer / 29-bit Smi / immediates / boxed double, matching Hermes's default 64-bit `HermesValue32` layout) paired with unboxed `PackedDouble` arrays. Baking 32-bit slots and store GC-safepoints in from Phase 1 avoids a Phase 2 VM rewrite to hit Hermes RSS.
3. **iOS-safe compressed-pointer cage (`cage_base + offset32`, sized to heap cap) + stop-the-world generational GC.** No mandatory 4 GiB aligned VA reservation (which fails iOS default entitlements). A page-aligned reservation sized to the configured heap cap (or Hermes-style segments) holds a small per-realm intrinsic template region, a contiguous bump-pointer nursery (Cheney copying minor GC), and a compacting/mark-sweep old gen with a single-compare write barrier.
4. **Hidden classes + 4-entry polymorphic inline caches + override-safe immutable intrinsics.** Built-in prototypes are instantiated from a small immutable template and locked down with an `immutable_prototype` shape flag that rejects direct mutations on the prototype itself while still allowing derived objects to assign shadowing own properties (avoiding the ECMAScript override mistake that breaks Zod/Effect/TS under raw `Object.freeze`). Prototype-chain PICs **keep** their epoch check so intermediate mutable prototypes remain sound.
5. **Simple, fast Exact3 Contract/Rust seam.** Eagerly materialize small flat Contract rows (e.g., J2's 4,096 six-field rows) into bump-allocated, pre-shaped ordinary JS objects (~50 µs, native `GetById` ICs, ordinary mutation, zero COW/finalizer complexity). Keep **zero-copy** where bytes are large (strings and `ArrayBuffer`s) using **batch/arena-level `HostArena` ownership** (one Rust refcount per batch/window — zero per-cell nursery finalizers), and keep laziness at the cursor boundary.
6. **Oxc frontend + real bytecode compiler in Phase 1.** Compiler and interpreter evolve together from Phase 1, gated on identical JS/TS source fed to `ibex-compile` and `hermesc -O` (including an allocation-heavy workload), with split Phase 2 gates (compiler, seam, built-ins).
7. **Proven RegExp, link-by-use optional units, and deferred `eval`.** Adopt/port a proven JS-compatible RegExp engine (`regress` or Rust port of QuickJS `libregexp`) with SIMD literal prefiltering rather than writing one from scratch; link `RegExp`, `Intl`, and later runtime `eval` (sharing `ibex-compile`) only when used.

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

**iOS-safe virtual address cage (`cage_base + offset32`):**
- Reserve a contiguous, **page-aligned** virtual address range sized to the realm's configured `max_heap_size` (e.g., 64–256 MiB, committing physical pages on demand) — **never** a mandatory 4 GiB aligned reservation, which fails iOS default virtual-address entitlements (and on `wasm32` maps cleanly to a linear `Vec` / allocator buffer).
- Decompression is **one instruction** using addition (`add x0, x_base, w1, uxtw` on `arm64`; `lea rax, [r_base + rcx]` on `x86-64`), with `cage_base` pinned in a register by the `musttail` kernel.
- If a workload requires heaps larger than a single initial reservation on constrained iOS devices, fallback to Hermes-style 4 MiB segments is explicitly tested during Phase 0/1 iOS validation before locking the ABI.
- Fixed cage regions:
  - `[0, TEMPLATE_END)`: small per-realm intrinsic template block (~16–32 KiB copied from a static template at realm creation in ~2–5 µs, trivially supporting per-realm identity, optional host shim window, and Test262 mutable mode).
  - `[TEMPLATE_END, NURSERY_END)`: contiguous bump-pointer **young generation (nursery)** (e.g., 512 KiB–2 MiB).
  - `[NURSERY_END, cap)`: **old generation** (segmented/compacting regions) + out-of-band large-object list (> 16 KiB, never copied).

**Stop-the-world generational GC:**
- **Minor GC (nursery):** Fast bump allocation (`ptr = bump; bump += size; if bump > limit { slow_alloc() }`). Precise Cheney copying evacuation into old gen; dead short-lived objects cost zero work.
- **Major GC (old gen):** Stop-the-world mark-sweep-compact when old-gen live bytes pass `max(2 × live, live + 512 KiB)` or before exceeding the hard byte cap. Off-UI-thread execution in Exact3 makes STW simpler, faster, smaller, and deterministic vs. concurrent Hades barriers.
- **Write barrier:** Single unsigned range check on the container offset: `if unlikely((obj_off - TEMPLATE_END) >= NURSERY_SIZE && is_nursery_ptr(val)) { record_remembered(obj_off); }`. Writes to young-gen objects never fire the barrier.
- **Rooting:** Contiguous JS register stack scanned directly; Rust slow paths use a lightweight `HandleScope` stack verified continuously by `IBEX_GC_STRESS=1` (collect at every allocation) and Miri on the portable backend.
- **Hard byte cap & snapshots:** Committed cage pages + large allocations + `HostArena` bytes count against the realm cap (clean `OutOfMemory` containment). Turn-boundary snapshots evacuate the nursery, serialize live cage bytes + realm tables, and flatten any live `HostArena` strings/buffers by content — portable across `arm64` and `x86-64`.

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
- **Strings:** Compact header (`is_ascii`, UTF-16 length, cached hash) + inline bytes, rope/cons concatenation (flattened lazily), or `HostArena`-backed external slice; SIMD (`NEON` / `SSE2` / `AVX2`) for ASCII check, UTF-8↔UTF-16 indexing, search, and JSON.

### 3.4 Bytecode ISA and `musttail` dispatch

- **Wire & execution format (`.ibc`, direct variable-width execution):**
  - Compact variable-width register bytecode (8-bit opcode + 8-bit registers + `Long` wide variants, deduplicated string/atom table, `NewObjectWithBuffer` / `NewArrayWithBuffer` templates, exception tables, optional stripped debug info).
  - Mmap-able directly with zero parsing and zero load-time decoding (protecting cold boot and code RAM).
  - **Load-time verifier** checks magic/version, jump targets, register bounds, constant/function indices, and handler ranges before running.
- **Single fast dispatch kernel (`[[clang::musttail]]` + `preserve_none`) + Rust oracle:**
  - **One opcode table** generates both backends so semantics cannot drift:
    1. **Primary fast backend (`arm64` & `x86-64`):** One thin C translation unit compiled with Clang `[[clang::musttail]]` + `preserve_none` (linked via `cc`), pinning `PC`, `frame_regs`, `cage_base`, `ic_table`, and `vm` in hardware registers across handlers without LLVM register spills — giving ~95–100% of hand-written assembly speed from a single agent-legible file.
    2. **Portable reference/oracle backend:** Clean Rust `match` loop (`wasm32`, Miri, differential oracle).
    3. **Targeted `global_asm!` only by measurement:** Only rewrite an individual hot handler in assembly if Phase 2 profiling proves the C `musttail` kernel loses to Hermes on a real workload.
- **Zero-copy call frames:** Contiguous register stack with guard page; caller places arguments at the top of its live register window so callee's `frame_regs` starts directly on the arguments; fixed 32-byte `CallFrame` header.
- **Specialized opcodes:** `AddN`/`SubN`/`MulN`/`DivN`, fused compare-and-branch (`JLess`, `JLessN`, `JStrictEq`, `JNotStrictEq`, `IncAndJLess`), short calls (`Call0`–`Call4`), `GetById`/`PutById` with 8-bit IC slot index, `NewObjectWithBuffer`/`NewArrayWithBuffer`, `GetEnv`/`PutEnv`.
- **Interruption / fuel:** Single decremented budget counter checked at loop back-edges and call entries (~1 cycle/iteration).
- **Zero-cost door open for a future JIT (or native AOT tier):** No JIT, W^X, OSR, or deopt is built now. Four choices already required by the `musttail` interpreter — uniform `CallFrame` header + register window, immutable `.ibc` separated from mutable `IcSlot` side tables + callable `entry_ptr` on `FunctionCode`, clean 3-address register opcodes with no hidden cross-instruction state, and C-ABI slow-path helpers — keep a future Sparkplug-style baseline JIT or native AOT backend straightforward at zero cost today.

### 3.5 TypeScript frontend and AOT compiler (`ibex-compile`)

- **Oxc frontend from Phase 1:** `oxc_parser`, `oxc_semantic`, and `oxc_transformer` parse full ES2024+ and strip/lower TypeScript in pure Rust.
- **Compiler evolution (start simple in Phase 1, add passes by profile):**
  - **Phase 1 compiler:** Direct AST/HIR → register bytecode with scope/capture analysis (flat closures, lazy `arguments`, direct-`eval` tainting so non-`eval` functions stay pure register), constant folding, `NewObjectWithBuffer`/`NewArrayWithBuffer` packing, local number specialization (`AddN`/`JLessN`), and call-window register allocation.
  - **Phase 2+ passes (added as J1/J4/J5 profiling demands):** Lightweight SSA IR (like `HermesIR`) for copy propagation, CSE, DCE, and tighter register coalescing.
- **Optional runtime `eval` (Phase 3):** Linked behind a Cargo feature (`eval`) invoking the same pure-Rust `ibex-compile` crate; apps that don't use `eval` link zero compiler bytes.

## 4. Contract and Rust data-sharing seam

Exact3's Contract data layer (`exact_plan::Value` / `Shape` — `Number`, `Bool`, `String`, `Unit`, `Option<T>`, `List<T>`, `Record<Vec<(String, Shape)>>`) crosses into `ibex3` without JSON serialization and without breaking the copying nursery:

- **Batch/arena-level ownership (`HostArena`):** A Contract call or collection window registers one `HostArena` handle on the realm/turn holding the Rust refcount for that batch's backing strings and byte buffers. Individual GC cells hold plain non-owning `(ptr, len)` references into the pinned `HostArena` — **zero per-cell `Arc`s, zero nursery finalizers, zero atomic refcount churn**. When a turn snapshot is encoded, live `HostArena`-backed strings and buffers are serialized by content.
- **Eager pre-shaped flat rows (default for small records like J2):** Registering a Contract `Shape::Record` pre-builds its `ShapeId` in the realm. Incoming flat rows (e.g., J2's 4,096 six-field rows) bump-allocate directly into ordinary nursery JS objects with that `ShapeId` (~50 µs total!) and `HostArena`-backed zero-copy strings. This gives true native `GetById` PICs, ordinary mutation with zero COW machinery, and zero GC-allocating property reads.
- **Zero-copy for large bytes & strings:** Immutable Rust UTF-8 strings wrap as `HostArena`-backed external `String` cells (with SIMD ASCII bit); immutable byte slices wrap as copy-on-write `ArrayBuffer`s copied to GC storage only on first JS write.
- **Laziness at the cursor boundary:** Windowed collection cursors yield pre-shaped row objects on demand per step rather than materializing an entire table up front. *(A lazy `RecordView` with a dedicated GC-safe IC kind is deferred and added only if wide/deep unread-field workloads actually measure slow.)*
- **Answers back to Rust:** Read directly by slot index from the JS object's known `ShapeId` (falling back to property lookup if shape changed), validating types by field path with zero JSON text.

## 5. Capability security invariants (Phase 1)

Designed into the VM core from day one with **0% overhead** on normal JS execution:

1. **Override-safe immutable built-in prototypes (hardened Exact3 profile):**
   - Realms initialize intrinsics from a tiny (~16–32 KiB) static template into `[0, TEMPLATE_END)`.
   - After any optional host shim/polyfill window, the host calls `lockdown_intrinsics()`, setting an `immutable_prototype` flag on built-in prototypes.
   - `immutable_prototype` **rejects all direct writes, definitions, deletions, and prototype changes on the built-in prototype itself** (full prototype-pollution defense), while **`[[Set]]` on derived objects creates shadowing own properties** (avoiding the ECMAScript `OrdinarySetWithOwnDescriptor` override mistake so `this.name = "ZodError"`, `obj.toString = fn`, and `proto.constructor = Sub` work in strict modules without slow SES accessor shims).
   - User-frozen objects (`Object.freeze`) retain standard ECMAScript `writable: false` semantics; an explicit mutable-intrinsics mode supports Test262 runs that mutate globals. **All Exact3 library benchmarks (Zod, Effect, Marked) run and are tested in the shipped hardened profile.**
2. **Capability-free `globalThis` + unforgeable `HostCap` values:** No I/O, network, storage, or secret API sits on `globalThis`. Capabilities enter modules solely as lexical/parameter bindings carrying opaque, unforgeable `HostCap(u32)` handles owned by the Rust host; permission checks happen once at the Rust host-call boundary.
3. **No ambient mutable built-in state:** Exclude legacy mutable statics (`RegExp.$1`–`$9`, `Function.prototype.caller`) and route clock/PRNG/locale through the realm's host trait.
4. **Scoped `eval` by construction:** Direct `eval` (Phase 3) sees only the caller's lexical scope; indirect `eval` and `new Function` see only the capability-free `globalThis`.

Exact3's grant manifest format and host capability families stay outside the VM in Exact3's host layer.

## 6. Verifiability and agent-friendliness

- **Always-on (zero or near-zero hot-path cost):** Load-time `.ibc` verifier; hard heap byte cap with clean `OutOfMemory` containment; back-edge/call-site budget check; deterministic host trait (clock/PRNG/locale); relocatable `offset32` cage snapshots.
- **Test / agent / debug modes (off in production hot paths):**
  - **Dual-backend differential testing:** Every test runs on both the Clang `musttail` kernel and the portable Rust `match` oracle, asserting identical results.
  - **Oracle differential testing:** Test262 and Exact3 workloads run differentially against pinned Hermes / Bun / V8.
  - **GC stress & Miri:** `IBEX_GC_STRESS=1` collects at every allocation (proving every `SmallValue` store and slow-path root is sound); Miri checks the portable layers.
  - **Structured VM inspection:** Machine-readable JSON diagnostics (`disasm`, `inspect-heap`, `profile-ic`, `bench-compare`) for autonomous agents.

## 7. Phased implementation plan and exit gates

### Phase 0 — Benchmark harness & architecture lock (now)
- Stand up the Rust workspace (`Cargo.toml`) and a reproducible benchmark harness (`bench/`) comparing against pinned Hermes (`hermes-v260318099.0.4`, `hermesc -O`, compressed pointers on) on pinned CPU cores.
- Validate the page-aligned sized `cage_base + offset32` reservation on target iOS entitlement constraints and record baseline Hermes numbers for boot, J1, J2, J3, J4–J7, and micro-ops.

### Phase 1 — Prove the core + real compiler beats Hermes
- Build together so the ISA is shaped by real compiled code:
  - Sized `cage_base + offset32` heap + STW generational GC (`ibex-heap`)
  - 64-bit register `Value`, 32-bit `SmallValue` heap slots (with store safepoints), `PackedDouble` arrays, hidden classes, 4-entry PICs (with kept epoch checks), override-safe immutable intrinsics (`ibex-vm`)
  - Compact `.ibc` wire format + load-time verifier (`ibex-bc`)
  - Single Clang `[[clang::musttail]]` + `preserve_none` dispatch kernel + portable Rust `match` oracle
  - Oxc frontend + initial `ibex-compile` (scoping, flat closures, literal buffers, numeric ops, call-window regalloc)
- **Phase 1 Exit Gate (real JS/TS source, same source into `ibex-compile` and `hermesc -O`):**
  - Cold boot from `.ibc`, J1 (1/2/4 shapes), object/call/closure/array allocation kernels, and **one representative allocation-heavy schema/validator workload** (in the shipped hardened profile) all measure **≤ 1.0× Hermes** on boot & execution time and **≤ 1.2× Hermes** peak RSS, with `IBEX_GC_STRESS=1` passing and zero mismatch against the Rust oracle.

### Phase 2 — Split gates for compiler, Contract seam, and core JS
Split into three independent gates so each subsystem can fail and be fixed on its own:
- **Gate 2A (Compiler & Core JS):** Complete core ES built-ins (`Object`, `Array`, `String` with SIMD, `Number`, `Math`, `Map`, `Set`, `Error`, `Promise`, generators, `async`/`await`, modules) + targeted compiler optimization passes; **J1, J4 (Zod), and J5 (Effect)** pass in the hardened profile at **≤ 1.0× Hermes** time and **≤ 1.2× Hermes** RSS.
- **Gate 2B (Contract/Rust Seam):** Build `ibex-seam` (`HostArena`, eager pre-shaped rows, zero-copy strings/COW `ArrayBuffer`s, cursors); **J2** beats Hermes HostObject and clears **< 1.0 ms** each way at 4,096 rows.
- **Gate 2C (SIMD Built-ins & Core Conformance):** SIMD `JSON`, `TypedArray`/`ArrayBuffer`, and Test262 runner; **J3 (JSON)** and **J7 (TypedArray)** hit **≤ 1.0× Hermes** and core Test262 ledger is green on Linux x86-64 and Apple arm64.

### Phase 3 — Spec tail, ported RegExp, optional `eval`, snapshots, and Exact3 integration
- Integrate a proven JS-compatible RegExp engine (`regress` or Rust port of QuickJS `libregexp`) + SIMD `memchr` literal prefilter as a link-by-use unit (**J6 Marked ≤ 1.0× Hermes**).
- Complete remaining ES spec features (`Proxy`/`Reflect`, `BigInt`, `WeakMap`/`WeakSet`/`WeakRef`/`FinalizationRegistry`, `Date`, link-by-use `Intl`) and push Test262 conformance.
- Wire optional, link-by-use runtime `eval` / `new Function` sharing `ibex-compile`.
- Wire turn-boundary snapshots, build-time launch snapshots, and Exact3's capability-grant host layer onto the Phase 1 `HostCap` hooks.
