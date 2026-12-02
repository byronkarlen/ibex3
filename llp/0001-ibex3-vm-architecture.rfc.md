# LLP 0001: ibex3 VM Architecture

**Type:** RFC
**Status:** Draft
**Systems:** Core, VM, Heap, Bytecode, Compiler, Seam, CapSec
**Author:** Charlie Cheever
**Date:** 2026-12-02
**Related:** LLP 0000

## Summary

This RFC specifies the proposed architecture for **ibex3**, Exact3's JavaScript and TypeScript VM, and the phased execution plan to prove it beats Hermes on both boot time and execution time before investing in the full ECMAScript built-in tail.

Core design choices:

1. **Interpreter-first (no JIT now, zero-cost JIT seam); AOT bytecode + assembly-tuned register interpreter.** Compact variable-width wire bytecode (mmap-able, OTA-shippable, verified at load) executed by a tail-call / assembly-threaded interpreter on `arm64` and `x86-64` (with a portable Rust dispatch fallback), keeping frame layout, IC side tables, and C-ABI slow paths clean so an optional baseline JIT or native AOT tier fits later at zero cost today.
2. **64-bit NaN-boxed register values + 32-bit compressed heap pointers in a contiguous 4 GiB cage.** Eliminates hot-path handle-table indirection while keeping the heap relocatable, snapshotable, and hard-capped in bytes.
3. **Generational bump-allocated GC** (copying nursery + mark-sweep/compact old gen, inspired by Hermes Hades/GenGC) with a single-instruction address-range write barrier so short-lived JS allocations die cheaply without bloating RSS.
4. **Hidden classes + polymorphic inline caches (2–4 entries) + immutable ROM built-in prototypes.** Directly beats Hermes's monomorphic property cache on polymorphic code while giving faster boot and the frozen-intrinsics half of capability security for zero runtime cost.
5. **First-class zero-copy Exact3 Contract/Rust seam.** Pre-built hidden classes for declared Contract `Shape`s, direct-read record views (copy-on-write on mutation), shared immutable strings/buffers, and SIMD-accelerated string/JSON/typed-array paths.
6. **Oxc frontend + optimizing AOT bytecode compiler.** Pure-Rust JS/TS parsing and type stripping via Oxc feeding an SSA/register-allocated bytecode compiler (`ibex-compile`) — shared later by optional, link-by-use runtime `eval`.
7. **Capability security invariants in Phase 1.** Frozen ROM intrinsics, capability-free `globalThis`, unforgeable opaque host capability handles, clean `eval` scoping, and no ambient mutable built-in statics — 0% overhead on normal JS execution.

## 1. Lessons from prior art

Every core decision here is grounded in direct study of production engines and Exact3's earlier VM attempt (`expo/exact3` LLP 1189):

| Source | What we take | What we improve or avoid |
|---|---|---|
| **Hermes** (`HermesValue.h`, `SmallHermesValue.h`, `CompressedPointer.h`, `HadesGC.h`, `HiddenClass.h`, `Interpreter.cpp`, `BytecodeList.def`) | AOT register bytecode with constant object/array buffers (`NewObjectWithBuffer`, `NewArrayWithBuffer`); NaN-boxed 64-bit register values with no separate int32 arithmetic tag; 32-bit compressed heap pointers; generational bump-pointer nursery + cheap young-gen write barrier; lazy property-map creation on hidden classes ("map stealing" on transition). | Hermes's `GetById` IC is **monomorphic (1 entry)**, causing a ~1.75× cliff at 2 shapes; Hermes's `Call1`–`Call4` copy arguments into a new frame; C++ computed-goto still spills registers across slow paths. We target 2–4 entry PICs, zero-copy register-window calls, and pinned-register asm/tail-call dispatch. |
| **Bun / JavaScriptCore** (`JSCJSValue.h`, `LowLevelInterpreter64.asm`) | Dedicated hardware registers pinned to `PC`, `CallFrame`, `Metadata/IC`, and `HeapBase` in the assembly interpreter (LLInt); zero-copy caller/callee frame windows; fast SIMD string/JSON operations; compact structure transitions. | No JIT tiers (DFG/FTL/Baseline) — iOS disallows W^X and Exact3 prioritizes startup, binary size, and OTA bytecode. |
| **V8** (`ptr-compr-inl.h`, `elements-kind.h`, `bytecodes.h`) | 4 GiB aligned pointer-compression cage (`cage_base \| offset32`); typed array/JSArray `ElementsKind` lattice (packed SMI/double/values, holey, dictionary) to avoid per-element boxing/checks in hot loops. | No JIT/deopt machinery; register ISA over pure accumulator to cut move/dispatch count in an interpreter. |
| **`expo/exact3` LLP 1189** | Confirmed that shape-aware Contract/Rust views beat JSON serialization by >10×; AOT bytecode + launch snapshots beat Hermes HBC on cold start; §12 prototype proved contiguous bump arenas, zero-copy register windows, flat closures, and uniform double NaN-boxing close the microkernel gap. | `#![forbid(unsafe_code)]`, `match` dispatch, 16 KiB committed-page + handle-table indirection, single-generation GC, and unoptimized compiler codegen (~4.5× extra instructions) left 4×–35× throughput gaps and 5×–9× RSS gaps vs. Hermes on real SDK workloads (Zod, Effect). |

## 2. Target platforms and performance bars

### Platforms

- **Primary mobile/desktop targets:** `aarch64-apple-ios`, `aarch64-apple-darwin`, `aarch64-linux-android`, `x86_64-unknown-linux-gnu` (CI and benchmark host), `x86_64-pc-windows-msvc` / `aarch64-pc-windows-msvc`.
- **Portable target:** `wasm32` (uses the portable Rust interpreter backend when needed; web host continues using the browser's engine by default).

### Reference benchmarks and bars

The product bar in [rules/RULES.md](../rules/RULES.md) is **≤ 1.0× Hermes** on boot time and execution time. We carry forward and refine Exact3's benchmark corpus so every change is judged against Hermes (`hermesc -O` + Hermes runtime) on the same checked bodies and pinned CPU:

| Bar | Workloads | Target vs. Hermes |
|---|---|---|
| **Cold boot** | Realm creation + load AOT bytecode + first checked answer (small, 512-string, and 1,400-string modules; with and without launch snapshot) | **≤ 1.0× Hermes HBC** (target ≤ 0.7× with ROM intrinsics + mmap bytecode) |
| **Tight / polymorphic loops (J1)** | 8,192 dot products over 1, 2, and 4 object shapes | **≤ 1.0× Hermes** on all shapes (beats Hermes on 2 & 4 shapes via PICs) |
| **Contract/Rust seam (J2)** | 512 & 4,096 six-field rows in, out, and full transform | **≤ 1.0× Hermes HostObject** and **< 1.0 ms** each way at 4,096 rows |
| **JSON & strings (J3)** | 1 MiB & 4 MiB `JSON.parse` / `JSON.stringify` round trips | **≤ 1.0× Hermes** (SIMD-accelerated) |
| **Allocation-heavy libraries (J4, J5, J6)** | Zod schema validation (10k records), Effect generators (10k steps), Marked Markdown render (~200 KB) | **≤ 1.0× Hermes** throughput, **≤ 1.2× Hermes** peak RSS above process baseline |
| **Typed arrays (J7)** | 16 MiB `Uint8Array` fill + reduction | **≤ 1.0× Hermes** (SIMD-accelerated) |
| **Binary size** | Stripped `arm64` core VM (without parser/`eval`) | **< Hermes lean archive** (target ≤ 1.5 MB core; optional `Intl`/`RegExp`/`eval` link-by-use) |

## 3. Core VM architecture

### 3.1 Value representation (`Value` and optional `SmallValue`)

**Register value (`Value`, 64-bit NaN-boxed):**

Following Hermes (`HermesValue.h`) and the LLP 1189 §12 finding, numbers have **one representation** in registers (IEEE-754 `f64`, all NaNs canonicalized to quiet NaN `0x7ff8_0000_0000_0000`, `-0.0` preserved). Non-number tags occupy the negative quiet-NaN space (`0xfff9_xxxx_xxxx_xxxx`..`0xffff_xxxx_xxxx_xxxx`):

- `raw < 0xfff9_0000_0000_0000` → **`f64` number** (a single unsigned comparison guards both operands of arithmetic!).
- Extended immediate tags (`0xfff9`..`0xfffb`): `Empty` (hole/TDZ), `Undefined`, `Null`, `Bool` (`0`/`1`), `Symbol` (32-bit `SymbolId`), `SmallInt` / `BuiltinId` (internal fast dispatch), `HostCap` (32-bit unforgeable capability handle).
- Heap pointer tags (`0xfffc`..`0xffff`): `String`, `BigInt`, `Object`, `Cell` (internal heap records such as environments/shapes) — lower 32 bits hold a **32-bit compressed heap offset** (`HeapPtr32`).

Why uniform `f64` in registers (no separate `Int32` tag in Phase 1):
- Arithmetic guards are one comparison per operand; equality is a word compare (except `NaN` / `±0`).
- Eliminates the int32-vs-double branch tax measured in LLP 1189 §12.
- Bitwise ops truncate via hardware `cvttsd2si` / `fcvtzs`; loop counters can still use specialized integer opcodes where the compiler proves int32 bounds.

**Heap slot compression (`SmallValue`, measured knob for Phase 1/2):**
- Phase 1 starts with 64-bit `Value` in object/array slots for minimum decode overhead on property reads.
- If Phase 1/2 memory readings on J4/J5 exceed the Hermes RSS target, we evaluate Hermes's 32-bit `SmallHermesValue` encoding (3-bit alignment tag: compressed pointer / 29-bit Smi / symbol / bool / null / undefined / boxed double) in heap slots, keeping 64-bit `Value` in registers.

### 3.2 Heap layout and generational GC

**Contiguous 4 GiB virtual address cage (per VM / realm group):**
- Reserve a 4 GiB-aligned virtual address range (or smaller capped reservation on 32-bit/wasm32), committing physical pages only as used.
- `HeapPtr32` is a 32-bit byte offset from `cage_base` (8-byte aligned, addressing up to 4 GiB — or 32 GiB if shifted by 3, though 4 GiB far exceeds mobile heap budgets).
- Decompression is **one instruction** (`cage_base | offset32` or `cage_base + offset32`) with `cage_base` pinned in a hardware register during interpreter execution.
- Every heap cell starts with a compact 64-bit header (kind/tag, GC forwarding/mark bits, size or `ShapeId` 32-bit index).

**Two-generation collector (nursery + old gen):**
- **Young generation (nursery):** Contiguous bump-pointer region (e.g., 512 KiB–2 MiB, tunable) at a fixed offset at the bottom of the cage (`offset < NURSERY_END`).
  - Fast-path allocation is 2 instructions (`ptr = bump; bump += size; if bump > limit { slow_alloc() }`).
  - Minor GC is a precise stop-and-copy Cheney evacuation from nursery into old gen; dead short-lived objects cost zero work.
- **Old generation:** Segmented/size-classed or mark-sweep-compact regions above `NURSERY_END`, with large objects (> 16 KiB) in a dedicated large-object list (never copied).
  - Major GC marks and sweeps/compacts old gen when old-gen live bytes cross `max(2 × live, live + 512 KiB)` or before exceeding the realm's hard byte cap.
- **Write barrier:** Because nursery occupies `[0, NURSERY_END)`, the generational write barrier is a single unsigned comparison on the container's `HeapPtr32`: `if unlikely(obj_off >= NURSERY_END && val_is_nursery_ptr(val)) { record_remembered(obj_off); }`. Writes to newly allocated young objects never fire the barrier.
- **Rooting (`unsafe` fast path + debug verification):**
  - The JS register stack is contiguous and scanned directly by the GC (no per-register handle wrappers).
  - Rust native functions use a lightweight thread-local/VM-owned `HandleScope` stack (like Hermes `GCScope`), checked in debug builds by a **GC-stress mode** (`IBEX_GC_STRESS=1` collecting at every allocation) and Miri where applicable.
- **Hard byte cap & snapshots:**
  - Every committed nursery/old-gen page, large allocation, and retained host buffer counts against the realm's configurable byte budget; exceeding it after a major GC fails cleanly (`OutOfMemory`) without crashing the host process.
  - Because every heap reference is a relative 32-bit offset (never a raw 64-bit OS pointer), a turn-boundary snapshot evacuates the nursery and serializes live cage segments + realm tables directly — portable across `arm64` and `x86-64` with zero pointer-fixup tables on the hot path.

### 3.3 Object model, hidden classes, and inline caches

- **Hidden classes (`Shape`):** Immutable transition tree per realm (stored in a dense array indexed by 32-bit `ShapeId`, never a heap pointer dereference to compare shapes!).
  - Inline capacity is fixed at object allocation by the root shape (e.g., object literal key count, constructor instance shape, or 4 inline slots for `{}`), with an overflow slot array beyond inline capacity.
  - Hermes-style **lazy property map + map stealing**: intermediate shapes during object construction do not allocate hash maps; only leaf shapes keep a `SymbolId → (slot, flags)` map.
  - Objects transition to dictionary mode after 64 named properties or non-tail deletion.
  - Class flags pack `dictionary_mode`, `has_index_like_props`, `may_have_accessor`, and `frozen` into one byte.
- **Polymorphic inline caches (PICs):**
  - Each property get/put/call site has a compact side-table cache entry (`IcSlot`) per function: **inline 4-entry polymorphic cache** (`[(ShapeId, u32 slot_or_proto_info); 4]`), falling back to a small realm-wide megamorphic cache before the slow lookup.
  - Prototype-chain hits cache `(receiver_shape, holder_ptr32, slot, proto_epoch)` and validate with one epoch check — and when the holder is a **frozen ROM intrinsic**, the epoch check can be elided completely!
  - Absent-property reads cache `(receiver_shape, proto_epoch)` to avoid repeated prototype walks.
- **Arrays (`ElementsKind`):**
  - Dense backing store tagged with V8-style element kinds: `PackedDouble`, `PackedValues`, `HoleyValues`, `Dictionary` (sparse). Tight numeric/byte array loops stay on unboxed or branch-free paths.
- **Strings:**
  - Compact header with `is_ascii` flag, UTF-16 length, cached hash, and inline bytes (or external shared host slice for zero-copy Exact3 strings; rope/cons strings for fast concatenation, flattened lazily on index/C-seam access).
  - SIMD (`NEON` / `SSE2` / `AVX2`) for ASCII validation, UTF-8↔UTF-16 indexing, substring search, and JSON escaping/scanning.

### 3.4 Bytecode ISA and interpreter dispatch

**Two-level bytecode design (compact wire format, fast execution):**

- **Wire format (`.ibc`, AOT / OTA artifact):**
  - Compact variable-width register bytecode inspired by Hermes HBC: 8-bit opcode + 8-bit registers (with `Long` / wide variants for >255 registers or 32-bit immediates), deduplicated string/atom table, constant pool, `NewObjectWithBuffer` / `NewArrayWithBuffer` literal templates, exception handler table, and optional debug/source-map section (stripped in release).
  - Mmap-able directly from disk/bundle with zero parsing at boot.
  - **Load-time verifier** checks magic/version, jump targets, register bounds, constant/function indices, and handler ranges before execution — verified bytecode cannot make the interpreter index out of bounds.
- **Execution dispatch (Phase 1 benchmarked decision):**
  - **Primary fast backend (`arm64` & `x86-64`):** Hand-tuned **tail-call / assembly-threaded interpreter** (modeled on JSC's LLInt and Clang `musttail` / small asm dispatch stubs) that pins `PC`, `frame_regs`, `cage_base`, `ic_table`, and `vm` in callee-saved registers, dispatching directly through a 256-entry handler table (`jmp [table + op*8]` / `br x_handler`).
  - **Portable fallback (all targets / `wasm32` / Miri):** Clean Rust `match` loop over the exact same ISA semantics, ensuring every opcode can be tested and cross-checked differentially against the asm backend.
  - **Zero-copy call frames:** One contiguous register stack (`Vec<Value>` / mmap stack with guard page). Caller places arguments at the top of its live register window; callee's `frame_regs` starts directly on the arguments (zero argument copies on normal calls!). Fixed 32-byte `CallFrame` metadata header per frame.
  - **Fused & specialized opcodes (proven in Hermes & LLP 1189):**
    - Specialized numeric ops (`AddN`, `SubN`, `MulN`, `DivN`) and fused compare-and-branch (`JLess`, `JLessN`, `JStrictEq`, `JNotStrictEq`, `IncAndJLess`).
    - Specialized short calls (`Call0`–`Call4`), `GetById` / `PutById` with inline 8-bit IC slot index, `NewObjectWithBuffer` / `NewArrayWithBuffer`, `GetEnv` / `PutEnv` for flat closure captures.
  - **Interruption / fuel:** Back-edge and call-site check on a single decremented counter/flag register (`if unlikely(--budget == 0) { check_interrupt(); }`), giving exact bounded execution and optional deterministic fuel metering with ~1 cycle overhead on loops (never checked on every straight-line instruction).
  - **Zero-cost door open for a future JIT (or native AOT tier):** We do not build a JIT now, reserve no W^X memory, and add no deopt/OSR machinery. However, four choices we already make for the assembly interpreter happen to be the exact seams JSC (LLInt → Baseline) and V8 (Ignition → Sparkplug) use to tier up cleanly later:
    1. A uniform, fixed-layout `CallFrame` header + register window so interpreted and future compiled functions can share the same stack seamlessly.
    2. Immutable `.ibc` bytecode separated from mutable per-function IC side tables (`IcSlot`), plus a callable entry slot on `FunctionCode` (defaulting to the interpreter trampoline).
    3. Clean 3-address register opcodes with no hidden cross-instruction interpreter state (making a template/baseline JIT straightforward if ever wanted).
    4. Slow-path helpers (`rt_get_by_id_slow`, `rt_put_by_id_slow`, `rt_add_slow`, etc.) behind a clean C-ABI boundary shared by assembly dispatch and any future code generator.

### 3.5 TypeScript frontend and AOT compiler (`ibex-compile`)

- **Parsing & TypeScript stripping:** Integrate **Oxc** (`oxc_parser`, `oxc_semantic`, `oxc_transformer`) in pure Rust. Oxc handles full ES2024+ and TypeScript (enums, namespaces, parameter properties, decorators, type stripping) in milliseconds.
- **Compiler pipeline (`Oxc AST → Typed/Scoped HIR → Register SSA IR → Optimization passes → `.ibc` bytecode`):**
  - Remember LLP 1189 §12: naive bytecode emission cost **4.5×** on composite workloads! Our compiler invests early in the high-leverage AOT passes that Hermes (`hermesc -O`) relies on:
    1. **Scope & escape analysis:** Identify captured variables (heap env cells vs. frame registers), flat closure capture lists, lazy `arguments` detection, and **direct-`eval` scope tainting** (only functions lexically containing direct `eval` keep dynamic scope descriptors; all other functions compile to pure registers!).
    2. **Constant folding, copy propagation, and dead-code elimination.**
    3. **Type/number flow inference (local):** Emit `AddN` / `SubN` / `JLessN` where operands are statically known numbers (e.g., loop counters, literal arithmetic, bitwise results) — safe without TS unsoundness.
    4. **Literal buffer packing:** Lower constant object/array literals into `NewObjectWithBuffer` / `NewArrayWithBuffer` templates.
    5. **Linear-scan register allocation with call-window coalescing:** Coalesce call arguments into the top of the frame so calls copy zero registers.
- **Optional runtime `eval` (deferred to Phase 3):** Because `ibex-compile` is pure Rust, linking it behind a Cargo feature (`eval`) lets runtime `eval` / `new Function` invoke the exact same compiler, while apps that never use `eval` link zero compiler bytes.

## 4. Contract and Rust data-sharing seam

Exact3's Contract data layer (`exact_plan::Value` / `Shape` — `Number`, `Bool`, `String`, `Unit`, `Option<T>`, `List<T>`, `Record<Vec<(String, Shape)>>`) crosses into `ibex3` without JSON serialization:

- **Pre-built declared shapes:** Registering a Contract `Shape::Record` pre-builds its `ShapeId` in the realm with exact field offsets matching the Rust record layout. Property reads hit the normal `GetById` inline cache on the very first warm access.
- **Zero-copy `RecordView` objects:** A Rust/Contract record arrives as a thin GC cell holding a refcounted handle to the immutable Rust backing record + its pre-built `ShapeId`.
  - Reads index directly into the Rust backing fields (zero field copying!).
  - Nested records/lists materialize lazily and cache on the view.
  - Any mutating JS operation (`[[Set]]`, `[[Delete]]`, `[[DefineOwnProperty]]`, prototype change) clones into an ordinary mutable JS object in place, preserving object identity.
- **Zero-copy strings and byte buffers:**
  - Immutable Rust UTF-8 strings wrap as external `String` cells (with fast ASCII bit) — shared with zero copy until GC releases the refcount.
  - Immutable Rust byte slices wrap as copy-on-write `ArrayBuffer`s — copied to private GC storage only on first JS write.
- **Answers back to Rust:** Read directly by slot index from the JS object's known shape (falling back to property lookup if the object's shape changed), validating types by field path with zero JSON text.
- **Windowed cursors:** Exposed as lightweight JS iterators yielding `RecordView`s directly over Exact3's paged collection windows.

## 5. Capability security invariants (Phase 1)

Designed into the VM core from day one so capability security adds **zero overhead** to normal JS execution (and improves boot + IC speed):

1. **Frozen ROM built-in intrinsics (default):** Built-in prototypes (`Object.prototype`, `Array.prototype`, `Function.prototype`, `String.prototype`, etc.) and intrinsic method tables are born frozen in shared read-only memory (or immutable static templates). Realms initialize in microseconds with no startup freeze walk, and prototype-chain ICs skip epoch checks on ROM holders. *(An opt-in mutable-intrinsics realm flag is kept strictly for Test262 conformance runs that mutate built-ins.)*
2. **Capability-free `globalThis` + unforgeable `HostCap` values:** Nothing touching I/O, network, storage, or secrets ever sits on `globalThis`. Capabilities enter modules solely as lexical/parameter bindings carrying opaque, unforgeable `HostCap(u32)` handles owned by the Rust host. Permission checks happen once in Rust at the host-call boundary — never via stack walking or per-opcode VM checks.
3. **No ambient mutable built-in state:** Exclude legacy mutable statics (`RegExp.$1`–`$9`, `Function.prototype.caller`, `arguments.callee` in strict code) and route clock/PRNG/locale through the realm's host trait (which also enables deterministic replay).
4. **Scoped `eval` by construction:** Direct `eval` (when wired in Phase 3) only sees the caller's lexical scope; indirect `eval` and `new Function` only see the capability-free `globalThis`.

Exact3's grant manifest format and host capability families (`net.fetch`, `storage.kv`, `sqlite`, `secret.keep`, etc.) stay outside the VM in Exact3's host layer.

## 6. Verifiability and agent-friendliness

Because performance slightly outweighs verifiability when they directly conflict, we separate **zero-cost always-on guarantees** from **debug/test-mode verification**:

- **Always-on (zero or near-zero hot-path cost):**
  - Load-time bytecode verifier (prevents OOB register/constant/jump access before execution).
  - Hard heap byte cap + clean OOM containment (realm fails without crashing host).
  - Back-edge/call-site interruption/fuel budget (prevents infinite loops).
  - Deterministic host trait for clock, PRNG, and `Intl` session defaults.
  - Relocatable 32-bit cage offsets (enables turn-boundary heap snapshots and replay).
- **Test / agent / debug modes (off in production hot paths):**
  - **Dual-backend differential testing:** Run every test suite against both the assembly-threaded interpreter and the portable safe-Rust reference interpreter; assert identical results.
  - **Oracle differential testing:** Run Test262 and Exact3 workloads differentially against Hermes / Bun / V8, tracking pass rates in a committed ledger.
  - **GC stress & Miri:** `IBEX_GC_STRESS=1` collects on every allocation to catch missing roots immediately; Miri runs over the portable heap/value/compiler layers.
  - **Structured VM inspection:** CLI/API commands (`disasm`, `inspect-heap`, `profile-ic`, `bench-compare`) emitting machine-readable JSON so agents can diagnose hot spots, IC misses, and allocation sites directly without guessing.

## 7. Phased implementation plan and exit gates

No phase builds a huge surface on an unproven core. Every phase has a hard measurement gate:

### Phase 0 — Benchmark harness & architecture lock (now)
- Stand up the Rust workspace (`Cargo.toml`) and a reproducible benchmark harness (`bench/`) comparing against the local Hermes release binary (`hermesc -O` + `hermes`) on pinned CPU cores.
- Refine `LLP 0001` (optionally via the `panel` skill) and record the exact baseline Hermes numbers for boot, J1, J2, J3, J4–J7, and micro-ops.

### Phase 1 — Prove the core beats Hermes (before writing full built-ins)
- Implement:
  - 4 GiB compressed-pointer cage + generational bump-allocated GC (`ibex-heap`)
  - 64-bit NaN-boxed `Value`, hidden classes, 4-entry PICs, frozen ROM intrinsics (`ibex-vm`)
  - Compact register bytecode format + verifier (`ibex-bc`)
  - Assembly/tail-call threaded interpreter (`x86-64` and `arm64`) + portable Rust fallback
  - Minimal assembler/compiler for benchmark kernels
- **Phase 1 Exit Gate:** On the core microkernels, J1 (1/2/4 shapes), minimal object/closure/call/array allocations, and cold boot from `.ibc`, **ibex3 must measure ≤ 1.0× Hermes** on both boot time and execution time, with `IBEX_GC_STRESS=1` passing and zero mismatch against the portable reference backend. Do **not** proceed to Phase 2 until this gate passes.

### Phase 2 — Oxc AOT TS/JS compiler, Contract/Rust seam, and core JS
- Integrate Oxc + build the optimizing register-allocating compiler (`ibex-compile`) targeting `.ibc`.
- Build the zero-copy Exact3 Contract/Rust seam (`ibex-seam`) and prove J2 beats Hermes HostObject (< 1 ms each way at 4,096 rows).
- Implement core ES built-ins (`Object`, `Array`, `String` with SIMD, `Number`, `Math`, `JSON` with SIMD, `Map`, `Set`, `Error`, `Promise`, `TypedArray`/`ArrayBuffer`, generators, `async`/`await`, modules) and wire the Test262 runner.
- **Phase 2 Exit Gate:** J1, J2, J3, J4 (Zod), J5 (Effect), J7 (TypedArray), and J8 (cold boot) all hit **≤ 1.0× Hermes** execution & boot time and **≤ 1.2× Hermes** RSS on Linux x86-64 and Apple arm64.

### Phase 3 — Full ECMAScript spec tail, optional `eval`, snapshots, and Exact3 integration
- Complete remaining ES spec features (`RegExp`, `Proxy`/`Reflect`, `BigInt`, `WeakMap`/`WeakSet`/`WeakRef`/`FinalizationRegistry`, `Date`, `Intl` as link-by-use unit) and push Test262 toward full-spec conformance (explicitly documenting any spec corner cut for performance).
- Wire optional, link-by-use runtime `eval` / `new Function` sharing `ibex-compile`.
- Wire turn-boundary snapshots / build-time launch snapshots and integrate Exact3's capability-grant host layer onto the Phase 1 `HostCap` hooks.

## 8. Open questions for review

1. **Assembly dispatch mechanism on Rust stable:** Should Phase 1's hot dispatch loop use small hand-written `.S` / `global_asm!` stubs (like JSC LLInt), a thin C-compiled `musttail` / computed-goto dispatch kernel linked via `cc`, or Rust nightly `become`? *(Initial lean: `global_asm!` / `.S` for `arm64` & `x86-64` hot loop calling Rust slow paths — zero C toolchain dependency, stable Rust, total register pinning — benchmarked directly against a C `musttail` prototype in Phase 1.)*
2. **Heap slot width (64-bit `Value` vs. 32-bit `SmallValue`):** Start with 64-bit slots in Phase 1 for speed and measure RSS on J4/J5 before paying the complexity of 32-bit boxed-double `SmallValue` slots — or design 32-bit slots in from the start like Hermes?
3. **Bytecode predecoding vs. direct variable-width execution:** Executing Hermes-style variable-width bytecode directly saves load time and RAM (better for cold boot), while predecoding to fixed 64-bit words speeds up inner loops (better for hot execution). Measure both in Phase 1!
4. **Concurrent vs. stop-the-world old-gen GC:** Hermes Hades uses concurrent old-gen marking to minimize mobile UI frame jank. Since Exact3 runs JS data modules off the main UI thread, a simpler stop-the-world generational collector (fast minor nursery + compacting major) may be faster and deterministic — revisit concurrent marking only if real Exact3 workloads show pause-time issues.
5. **RegExp engine:** Write a fast bytecode/NFA+DFA RegExp engine in Rust, or adapt/port a proven JS-compatible engine (e.g., `regress` / QuickJS `libregexp`-style algorithm in Rust with SIMD literal pre-filtering) to hit Hermes's J6 (Marked) bar?
