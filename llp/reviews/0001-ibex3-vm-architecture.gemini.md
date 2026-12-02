**Reviewer family:** Gemini (fresh blind read-only subagent; note: same model family as the drafting session, run in a separate clean conversation with no access to drafting history or other seats)
**Provider / runtime:** antigravity research subagent (`Model: inherit`)
**Date:** 2026-12-02
**Redacted:** no
**Method:** sub-agent (panel pass 1, commit `ca0de1e76b6d993b2adfbf056d574ab20b2d2d19`)

---

### Fundamental Issues (Most Serious First)

#### 1. A per-VM 4 GiB aligned virtual address cage breaks on iOS and conflicts with shared ROM intrinsics
- **The issue:** §3.2 reserves a 4 GiB-aligned virtual address cage per VM/realm group (`cage_base | offset32`), while §3.3/§5.1 put frozen built-in prototypes in shared read-only memory referenced by `holder_ptr32` (`HeapPtr32`).
- **Why it is fundamental:**
  - `aarch64-apple-ios` is a primary target. Standard iOS apps (and app extensions/widgets) have tight total user VA limits (~4–6 GiB), and aligning a 4 GiB `mmap` typically requires probing up to 8 GiB. Per-VM 4 GiB aligned cages will fail with `ENOMEM` on real iOS devices — especially with more than one VM/realm or alongside Metal/UIKit/WebKit. V8 only gets away with a 4 GiB aligned cage because it uses one process-global cage on desktop/Android, not per-VM cages on iOS.
  - A `HeapPtr32` relative to a per-VM `cage_base` cannot address process-global static `.rodata` ROM prototypes. Putting shared ROM inside `HeapPtr32` space requires mapping a pre-relocated ROM image into every cage at a fixed offset (which also interacts with the `[0, NURSERY_END)` write-barrier layout).
- **What to do instead:**
  - Drop 4 GiB alignment and 4 GiB reservations. Use **addition** (`cage_base + offset32`), which is still one instruction on both `arm64` (`add x0, x_base, w1, uxtw`) and `x86-64` (`lea rax, [r_base + rcx]`) with only page alignment, and reserve only the realm's configured `max_heap_size` (e.g., 64–256 MiB, or Hermes-style 4 MiB segments if heaps must grow dynamically).
  - For frozen intrinsics, either `mmap`/`vm_remap` a tiny pre-relocated read-only image at `[0, ROM_END)` (putting nursery at `[ROM_END, NURSERY_END)` with an unsigned `(off - ROM_END) < NURSERY_SIZE` range check) or copy a ~16–32 KiB immutable template into the start of each cage on realm creation (~2–5 µs, trivially supporting Test262 mutable mode and per-realm identity).

#### 2. Frozen built-in prototypes break real JS/TS libraries via the ECMAScript "override mistake"
- **The issue:** §5.1 freezes `Object.prototype`, `Error.prototype`, `Function.prototype`, `Array.prototype`, etc. by default, leaving mutable intrinsics only as a Test262 flag.
- **Why it is fundamental:** Under standard ECMAScript `[[Set]]` semantics (`OrdinarySetWithOwnDescriptor`), inheriting a `writable: false` data property from a frozen prototype causes ordinary assignments on derived objects (`err.name = "ZodError"`, `err.message = ...`, `obj.toString = fn`, `proto.constructor = Sub`) to **throw `TypeError`** in strict mode — and ES modules / TypeScript are always strict. Real libraries in your target corpus (Zod, Effect, TypeScript class helpers) perform these assignments routinely. Standard `Object.freeze` on intrinsics will break real Exact3 modules or force SES-style accessor shims that wreck IC speed.
- **What to do instead:**
  - Decouple prototype immutability from the override mistake in the VM: mark ROM/intrinsic prototypes with an `immutable_prototype` shape flag that rejects all direct mutations/extensions on the prototype itself (preserving 100% of capability security and ROM IC epoch-elision), while allowing `[[Set]]` on **derived objects** to create shadowing own properties as if inherited prototype data properties were writable. Keep standard ECMAScript `writable: false` semantics on user-frozen objects (`Object.freeze`).

#### 3. Zero-copy `RecordView` + in-place COW + per-cell Rust `Arc` contradicts the copying nursery, bump-allocated layout, and `GetById` IC
- **The issue:** §4 models Contract records and strings as nursery-allocated GC cells holding Rust refcounted handles, with `RecordView` hitting "normal `GetById` inline cache on the very first warm access", lazily materializing/caching nested values on read, and cloning into an ordinary mutable JS object "in place, preserving object identity" on mutation.
- **Why it is fundamental:** Three core invariants break simultaneously:
  1. **Copying nursery:** §3.2 relies on Cheney evacuation where dead nursery objects are never visited ("zero work"). Putting Rust `Arc` handles inside nursery-allocated `RecordView`s and external `String`s leaks host memory unless every such cell is tracked in a nursery finalizer list and swept on every minor GC — adding finalizer overhead and atomic refcount churn on every row and string in J2.
  2. **In-place COW mutation:** A thin bump-allocated `RecordView` cell cannot grow in place into an inline-slot JS object while preserving object identity because adjacent cells are packed right behind it.
  3. **Normal `GetById` IC:** Normal `GetById` reads an already-NaN-boxed `Value` from `obj + slot_offset`. A `RecordView` reads out-of-cage Rust `exact_plan::Value` fields (Rust `String`, `Option`, `Vec`, nested `Record`), must convert them to JS `Value`s, and must lazily allocate/cache wrappers on read — meaning a **property read can trigger GC**, which cannot share the normal inline-slot `GetById` fast path.
- **What to do instead:**
  - **Batch/arena-level host ownership:** Hold one refcount per Contract batch/page/window on a single `HostArena` cell (or realm turn scope) so individual `RecordView`s and zero-copy external strings hold plain non-owning pointers/slices with **zero per-cell finalizers and zero atomic refcount ops**.
  - **Materialize small flat rows directly; reserve `RecordView` for wide/lazy structures:** For small flat records (e.g., J2's 4,096 six-field rows ≈ 224 KiB), bump-allocating directly into normal nursery JS objects with pre-built shapes and arena-backed zero-copy strings takes ~50 µs (well under the 1 ms bar) and gets true native `GetById` ICs, ordinary inline-slot mutation, and zero COW machinery. Use lazy `RecordView` (with an explicit GC-safe `RecordView` IC kind and out-of-line overflow slots on COW) only for large, deeply nested, or paged records where most fields go unread.

#### 4. Hand-written dual-arch assembly (`x86-64` + `arm64`) in Phase 1 is premature and fights both iteration velocity and agent-friendliness
- **The issue:** Phase 1 builds three interpreters (`x86-64` `global_asm!`, `arm64` `global_asm!`, and portable Rust) gated on microkernels before building the optimizing compiler, real JS semantics (exceptions, generators for Effect, `RegExp` for Marked), or settling heap slot width (Q2) and bytecode encoding (Q3).
- **Why it is fundamental:**
  - **Hermes itself has zero hand-written assembly in its interpreter** (it uses portable C++ computed goto). LLP 1189 already showed the real gaps were compiler codegen (~4.5×), heap/GC layout, and real SDK workloads (Zod, Effect, Marked), not hand-coded assembly microkernels.
  - Locking in two hand-written assembly interpreters before Phase 2 creates a 3× maintenance and semantic-drift burden across every subsequent ISA, GC-barrier, exception-unwinding, and slot-width change — directly undermining Goal #2 (autonomous coding agent friendliness) while a microkernel-only Phase 1 gate risks a false positive.
- **What to do instead:**
  - Use **one thin C tail-call dispatch kernel compiled with Clang `[[clang::musttail]]` + `preserve_none`** (linked via `cc`, alongside the portable Rust backend for `wasm32`/Miri). `musttail` + `preserve_none` pins `PC`, `frame`, `cage_base`, `ic`, and `vm` in hardware registers on both `x86-64` and `arm64` from a single readable source file, delivering ~95–100% of hand-written assembly dispatch speed (and beating Hermes's C++ computed goto) with 1× maintenance cost.
  - Only rewrite the top ~10–15 hottest opcodes in assembly *after* Phase 2's real benchmarks (Zod, Effect, Marked) prove dispatch itself is still a bottleneck.

#### 5. Treating 32-bit `SmallValue` heap slots as a post-Phase-1 "measured knob" is a rewrite trap
- **The issue:** §3.1 starts with 64-bit `Value` in object/array slots and defers 32-bit `SmallValue` as a Phase 1/2 RSS fallback if J4/J5 exceed `≤ 1.2× Hermes`.
- **Why it is fundamental:**
  - On allocation-heavy object/closure graphs (Zod, Effect), 64-bit heap slots double slot memory vs. Hermes's 32-bit `SmallHermesValue`, hurting both peak RSS and nursery/cache bandwidth.
  - Crucially, `SmallValue` is **not** a localized encoding toggle: storing a non-29-bit-int `f64` into a `SmallValue` slot **allocates a `BoxedDouble` on the GC heap**, turning **every `PutById`, `PutByVal`, and `PutEnv` into a potential GC safepoint**. Discovering in Phase 2 that J4/J5 miss the RSS bar forces retrofitting GC safepoints, rooting, and allocation slow paths into every store across the entire interpreter, IC layer, and compiler.
- **What to do instead:**
  - Make this decision up front rather than deferring it across Phases 1–2. Either design for 32-bit `SmallValue` heap slots from Phase 1 (pairing it with `PackedDouble` unboxed arrays so numeric loops never box doubles), or explicitly commit to 64-bit slots after validating projected RSS on a realistic Zod/Effect object-graph benchmark in Phase 1 before locking the interpreter/GC ABI.

---

### Decisions on §8 Open Questions

1. **Dispatch mechanism:** **Thin C `[[clang::musttail]]` + `preserve_none` kernel via `cc`** (plus portable Rust fallback for `wasm32`/Miri); revisit targeted asm only after Phase 2 real-workload profiling. — **Confidence: 0.85**
2. **Heap slot width:** **32-bit `SmallValue` in heap slots from Phase 1** (with `PackedDouble` unboxed arrays for numeric workloads), rather than retrofitting GC-allocating stores in Phase 2. — **Confidence: 0.75**
3. **Predecoding vs. direct variable-width execution:** **Direct variable-width execution** (Hermes HBC style) by default to protect cold boot and RSS, with optional lazy per-function predecoding only for hot functions if Phase 2 profiling shows decode is a real bottleneck. — **Confidence: 0.80**
4. **Concurrent vs. stop-the-world old-gen GC:** **Stop-the-world generational GC** (Cheney copying nursery + compacting/mark-sweep old gen). Off-UI-thread execution, determinism/snapshots, throughput, and binary size all strongly favor STW over Hades-style concurrent barriers. — **Confidence: 0.90**
5. **RegExp engine:** **Rust port of QuickJS `libregexp`-style bytecode NFA + SIMD (`memchr`/NEON/SSE2) literal/prefix pre-filtering** (with a fast linear/substring bypass for simple patterns without backreferences or lookaround). — **Confidence: 0.85**

---

## Pass 2 — 2026-12-02

**Reviewer family:** Gemini (fresh blind read-only subagent; note: same model family as the drafting session, run in a separate clean conversation with no access to drafting history or other seats)
**Provider / runtime:** antigravity research subagent (`Model: inherit`)
**Date:** 2026-12-02
**Redacted:** no
**Method:** sub-agent (panel pass 2 on revised LLP 0001)

### 1. Heap cage ABI contradiction: `cage_base + offset32` vs. out-of-band large objects and 4 MiB iOS segments (§3.1, §3.2)

- **The issue:** The architecture commits to single-instruction pointer decompression (`cage_base + offset32`) inside a contiguous virtual address reservation sized to `max_heap_size` (64–256 MiB), yet simultaneously specifies (a) an "out-of-band large-object list (> 16 KiB, never copied)" in the heap and (b) a "fallback to Hermes-style 4 MiB segments" if iOS VA limits prevent a single reservation. Neither is compatible with `cage_base + offset32`: out-of-band allocations outside `[cage_base, cage_base + max_heap_size)` cannot be addressed by a 32-bit cage offset, and non-contiguous 4 MiB segments destroy single-instruction decompression (Hermes only gets 32-bit compressed pointers inside a contiguous 4 GiB VA range; non-contiguous 4 MiB segments require either uncompressed 64-bit pointers or a segment-table indirection on every dereference).
- **Why it is fundamental:** Pointer representation and decompression are baked into every `SmallValue` slot, write barrier, GC scanner, snapshot format, and pinned dispatch register. J3 (4 MiB JSON) and J7 (16 MiB `Uint8Array`) immediately hit >16 KiB allocations; leaving this contradictory means either VA fragmentation inside a 64 MiB cage or an ABI rewrite of the entire VM.
- **What to do instead:** Lock one consistent model in Phase 0:
  1. Keep `cage_base + offset32` strictly for GC cell headers and small objects (≤ 16 KiB).
  2. Mandate that all >16 KiB variable payloads (`ArrayBuffer` backing stores, large strings, large `Array`/`Map`/`Set`/dictionary buffers) are small **in-cage GC header cells** holding a 64-bit pointer to an external Rust allocation, tracked on a GC-swept external-payload list (and serialized by content in snapshots). Large buffers then never copy and never fragment the cage.
  3. Drop the incompatible "non-contiguous 4 MiB segment fallback." Validate real single- and multi-realm contiguous VA limits on iOS in Phase 0; if per-realm reservations collide with iOS VA limits, fall back to a **single shared process-wide cage** (or 64-bit pointers on that target), not non-contiguous segments under `cage_base + offset32`.
  - **Decision:** Contiguous cage for headers/small cells + 64-bit external backing pointers for >16 KiB payloads (drop non-contiguous 4 MiB segment fallback). **Confidence: 0.90.**

### 2. Dual-language interpreter (`musttail` C kernel + Rust `match` oracle) duplicates the hardest VM code under a false "no drift" claim (§3.4)

- **The issue:** §3.4 pairs a Clang `[[clang::musttail]]` + `preserve_none` C dispatch kernel with a portable Rust `match` oracle and states that "one opcode table generates both backends so semantics cannot drift." An opcode table generates enums and operand decoders, not handler semantics. Every hot-path handler — 4-entry PIC lookup and epoch validation, `SmallValue` pack/unpack, 4 `ElementsKind` array paths, bump allocation, write barriers, `CallFrame` register windows, and arithmetic — must be hand-maintained in two languages with mirrored Rust/C struct layouts. Worse, running Miri on the Rust oracle does not verify memory safety, aliasing, or GC safepoint correctness of the shipping C kernel.
- **Why it is fundamental:** Maintaining two full fast-path interpreters in two languages directly undercuts ibex3's core premise (agent legibility and avoiding C/C++ dual-stack maintenance) and creates a permanent semantic-drift and ABI-sync surface on the hottest, highest-risk code in the VM.
- **What to do instead:** Maintain **one** C dispatch implementation whose dispatch macro compiles to `[[clang::musttail]]` + `preserve_none` on Clang `arm64`/`x86-64` and to a portable `switch` loop for `wasm32`/reference builds, with `cbindgen` + compile-time `static_assert` offset/size checks enforcing Rust↔C layout identity. Verify the *actual shipping C kernel* directly with Clang ASan/UBSan + `IBEX_GC_STRESS=1` + differential testing against Hermes/Test262 instead of maintaining a parallel Rust shadow interpreter.
  - **Decision:** Single C interpreter source with macro-selected `musttail` vs. `switch` dispatch, sanitized directly with ASan/UBSan. **Confidence: 0.85.**

### 3. Throwing away a non-SSA Phase 1 compiler while gating Phase 1 on beating `hermesc -O` (§3.5, §7)

- **The issue:** Exact3's own prior study (LLP 1189) found that naive AST-to-bytecode codegen lost by ~4.5× on composite workloads against `hermesc -O` (which runs a full SSA pipeline: Mem2Reg, type inference, CSE, DCE, copy propagation, environment promotion, and coalescing register allocation). Yet §3.5 proposes building a direct AST/HIR → bytecode emitter in Phase 1 and deferring SSA IR to Phase 2, while gating Phase 1 on beating `hermesc -O` (`≤ 1.0×`) on J1 and an allocation-heavy schema/validator workload.
- **Why it is fundamental:** Interpreter and GC advantages (~1.3×–2× over Hermes) cannot overcome a 3×–4.5× codegen deficit. Without a CFG/SSA IR in Phase 1, sound loop number specialization (`AddN`/`JLessN`), TDZ elimination, `Mov` elimination, and call-window register coalescing either will fail the Phase 1 exit gate or will bloat a throwaway AST emitter that must be rewritten in Phase 2 (when generators and `async`/`await` also want a CFG IR).
- **What to do instead:** Start `ibex-compile` in Phase 1 with a **minimal, flat CFG/SSA IR** (basic blocks, Mem2Reg, local/loop numeric and TDZ propagation, copy-prop/DCE, linear-scan coalescing regalloc). Keep the Phase 1 pass list small, then layer heavier passes (inlining, LICM, CSE, generator state-machine lowering) onto the same IR in Phase 2A instead of rewriting the middle-end.
  - **Decision:** Minimal CFG/SSA IR from Phase 1 rather than a direct AST-to-bytecode compiler followed by a Phase 2 rewrite. **Confidence: 0.90.**

### 4. `HostArena` cross-turn retention leaves an unresolved UAF vs. whole-arena pinning contradiction (§3.2, §4)

- **The issue:** §4 registers one `HostArena` per Contract call/window and places plain non-owning `(ptr, len)` pointers inside GC cells to avoid per-cell `Arc`s and nursery finalizers, while §3.2 counts `HostArena` bytes against the realm's hard byte cap. JavaScript can freely retain any Contract string or `ArrayBuffer` across turns in closures, caches, or module state. If `HostArena` drops at turn end, retained JS cells suffer **use-after-free**. If `HostArena` remains alive until GC proves zero live cells point into it, arenas still require GC tracking, cannot be reclaimed until Major GC, and retaining a single 8-byte string from a multi-megabyte batch pins the entire `HostArena` indefinitely — causing false `OutOfMemory` failures under the hard byte cap.
- **Why it is fundamental:** Zero-copy Contract sharing with memory safety and bounded memory containment is a defining goal of ibex3. The current design achieves "zero nursery finalizers" only by leaving escaped-reference lifetimes unsound or unboundedly leaky.
- **What to do instead:** Use **copy-on-promotion** for `HostArena`-backed strings: keep them zero-copy `(ptr, len)` with zero finalizers while in the nursery (preserving zero-copy for the short-lived majority), and when minor GC evacuates the nursery (or at turn end before dropping the turn's `HostArena`), copy any *surviving* `HostArena` strings into normal old-gen GC string storage and promote any *surviving* large `ArrayBuffer`s onto the old-gen external-payload list with their own owned handle. This makes `HostArena` release deterministic, memory-safe, free of whole-arena pinning leaks, and still zero-finalizer in the nursery.
  - **Decision:** Zero-copy `HostArena` references in the nursery with copy-on-promotion for surviving strings and owned old-gen handles for surviving large buffers. **Confidence: 0.90.**

### 5. Wrapping raw non-ASCII UTF-8 inside JS string cells adds a third string encoding and an $O(N^2)$ indexing cliff (§3.3, §4)

- **The issue:** §3.3 and §4 wrap immutable Rust UTF-8 strings directly as `HostArena`-backed external JS strings and rely on SIMD for UTF-8↔UTF-16 indexing. ECMAScript defines string length, random indexing (`charCodeAt`, `[]`, `slice`), and `RegExp` offsets in **UTF-16 code units**. Pure ASCII UTF-8 is already valid 1-byte Latin-1/UTF-16 ($O(1)$ indexing), but non-ASCII UTF-8 indexing by UTF-16 offset is $O(N)$ even with SIMD — turning ordinary JS string loops, parsers (e.g., J6 Marked on non-ASCII Markdown), and `RegExp` matching into $O(N^2)$, while forcing every string op, rope, and regex engine (`libregexp` expects Latin-1 or UTF-16) to support a third variable-width encoding.
- **Why it is fundamental:** String encoding touches every built-in, regex engine, rope/slice path, and the Contract seam. Paying VM-wide complexity and $O(N^2)$ performance cliffs to avoid transcoding the non-ASCII minority is the wrong trade.
- **What to do instead:** Keep JS strings strictly **1-byte (ASCII/Latin-1) or 2-byte (UTF-16)**, matching Hermes, V8, and JSC. At the Contract/Rust seam, run one SIMD ASCII scan (~20+ GB/s): wrap pure-ASCII Rust UTF-8 strings **zero-copy** as 1-byte external strings, and transcode only non-ASCII strings to UTF-16 (at the seam or once lazily on first UTF-16 index/regex access).
  - **Decision:** 1-byte ASCII/Latin-1 + 2-byte UTF-16 only inside the VM; zero-copy ASCII Rust strings, transcode non-ASCII UTF-8. **Confidence: 0.90.**
