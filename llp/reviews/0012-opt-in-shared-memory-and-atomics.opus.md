# Panel Review — LLP 0012 (opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh --permission-mode plan`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1, HEAD `2a7afad`; Seat 1 Neon [weight 1] unavailable due to HTTP 429 quota, proceeded short on 4 seats with user approval)

---

I found three fundamental problems. The heap and External Pointer Table (EPT) mechanics hold up against the code:
- Kind 5 is rejected by the allow-list checks in `ept_resolve` and `ept_resolve_buffer_ro`, both in C and in Rust.
- Reusing `ArrayBufferCell` with a header flag works.
- The feature-gated `ExternalBacking` variant works.
- A Cargo feature on `ibex-vm` has precedent: `intl` already does this.

The problems are upstream of all that.

### 1. It contradicts LLP 0007's one safety rule without saying what's left for it to do
**The issue.** LLP 0007 is Active and implemented. Its single rule is "Share only pinned immutable refcounted memory or single-writer ping-pong arenas … Never concurrent shared-mutable JS+native writes without a handoff barrier" (`llp/0007-cross-language-data-seam.rfc.md:17,70`). It assigns audio DSP, GPU, sensor and command buffers to the `FrameBuffer` publish/detach handoff in `crates/ibex-seam/src/frame_buffer.rs`.

LLP 0012 (§1.6, §7, Phase 3) justifies itself with those same cases (Swift/Kotlin audio and GPU ring buffers) and brings back exactly what LLP 0007 forbids. It doesn't amend LLP 0007, and it doesn't name a workload `FrameBuffer` can't handle. ibex3 also has no `Worker`/`postMessage`, and `Vm` is `!Send` (LLP 0014.002 §4). So every SharedArrayBuffer (SAB) reaches JS through a host `import_shared_buffer` call. That is the same shape as a `FrameBuffer` handoff, minus the freedom from races.

**Why it's fundamental.** NOT-DOING says anything not required by Hermes-speed data modules that share buffers with Rust/Contract does not exist. RULES make new scope a trade: name what it unblocks and take something off the doing-list. The RFC does neither, so it may be re-solving a problem the corpus already solved under a stricter rule.

**What I'd do instead.**
- Name the concrete consumer and the measured gap. For example: sub-turn latency for a real-time audio callback that can't wait one JS turn per publish.
- If the gap is cross-thread single-producer/single-consumer, note that today's `RingSlab` is a single-threaded `&mut self` ring (`frame_buffer.rs:395`). The smaller fix lives on the host: a lock-free queue of published `FrameBuffer`s, or atomic head/tail indices with the data still handed off.
- Only proceed with SAB if a JS-to-JS parallel workload (say, across `VmPool`) truly needs concurrent mutation. In that case, amend LLP 0007's rule explicitly and pay the NOT-DOING trade.

### 2. The "zero Rust UB" premise (requirement 3, §4.2) is false
**The issue.** Rust inherits C++'s rule on mixed-size atomics. The `core::sync::atomic` docs say: "every pair of non-synchronized atomic accesses must be either disjoint, access the exact same memory (including using the same access size), or both be reads."

JS SharedArrayBuffer semantics require exactly these races:
- an `Int32Array` and a `Uint8Array` over the same buffer;
- per-byte `DataView` reads racing an `Atomics.store` on an `Int32Array`;
- bulk `set`/`copyWithin`/`TextDecoder` byte copies racing element writes.

The design maps each of these to a different-size `Atomic*::from_ptr`. So "Relaxed atomics everywhere" is undefined behaviour under the very model it relies on. Native peers (the §7 C-ABI helpers, Swift/Kotlin audio threads) will use plain writes or `memcpy`, which are non-atomic races and also undefined behaviour. ThreadSanitizer (§8.3) doesn't model mixed-size races, so the verification plan can't establish the claim.

**Why it's fundamental.** This premise is the stated reason for the whole access design: no slices, a Relaxed slow path in Rust, and keeping the C code out.

**What I'd do instead.** Treat SAB memory as outside the Rust/C memory model, as SpiderMonkey and the wasm engines do. Put every shared access behind one small, audited primitive layer:
- aligned 1/2/4/8-byte loads and stores;
- read-modify-write operations (ARM LSE / x86 `lock`-prefixed);
- a racy `memcpy`/`memmove`;
- implemented with `core::arch::asm!` or equivalent per-architecture C.

Then state the guarantee honestly: no Rust references ever point at shared memory, and every access is defined at the instruction-set level. NOT-DOING already allows "unsafe Rust, assembly … behind narrow, tested boundaries." Verify it with litmus and stress tests of that layer, not ThreadSanitizer.

### 3. Keeping C and AOT out forces all SAB element access onto the slowest path
**The issue.** "Zero changes to `dispatch.c` / `ibex-aot`" works only because kind 5 fails the allow-lists. So every element read or write on a SAB-backed view falls back to Rust:
- the interpreter's `inline_ta_get`/`inline_ta_put` (`dispatch_abi.h:1348,1410`);
- AOT's `SYNTH_SHAPE_TYPED_ARRAY` (`emit_ic.rs:167`);
- AOT `DataView` loop hoisting (`dataview_opt.rs:568`).

The RFC's own example workloads (DSP and GPU staging) are hot loops over elements. LLP 0007 §2.3 explicitly depends on these inline fast paths. §8 only measures regressions on non-shared buffers and sets no throughput target for SAB access.

**Why it's fundamental.** The feature exists for fast zero-copy sharing. A slow-path call per element will probably make it slower than a `FrameBuffer` handoff on the fast paths, so nobody would pick it for its target workloads.

**What I'd do instead.** This follows from fix 2. Relaxed aligned loads and stores compile to plain `LDR`/`STR`/`MOV`. Once the primitive layer exists, add a feature-gated C define that lets `ept_resolve_buffer_ro`/`_rw` accept kind 5 and route element access through the same primitives. That costs zero instructions when the feature is off and keeps the fast path when it's on. Add a SAB throughput target to §8, for example: within X% of a non-shared `Float32Array` loop.

I have no other fundamental concerns. The `waitAsync` bridge into the host's turn loop, failing snapshots closed, memory-cap charging, and per-realm opt-in via `install` are all sound in shape.
