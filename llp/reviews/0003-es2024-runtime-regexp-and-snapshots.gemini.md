# LLP 0003 Blind Review — Gemini (Blind Subagent)

**Date:** 2026-12-02
**Seat:** Blind Gemini subagent (same model family as drafter — noted per LLP 0005)
**Pass:** 1
**Verdict:** Revise

## Key Findings
1. **Snapshot raw pointer rebinding & `HostCap` stripping:** Restore must rebind `data_ptr` on `StringExternalCell`, `ArrayBufferCell`, `TypedArrayCell`, and `BigInt` external limbs from `ext_id`, record `old_in_b`, recompile/restore `RegExp` metadata, and forbid/validate `HostCap` values in snapshots.
2. **`BigInt` external limbs via `Heap::externals`:** Never store a Rust `Vec<u32>` inside a Cheney-collected GC cell (it would leak with no finalizer); allocate arbitrary-precision limbs via `Heap::externals`.
3. **`WeakMap` ephemeron fixpoint in Cheney GC:** Two-space copying GC needs an ephemeron fixpoint loop (trace values whose keys have `FLAG_FORWARDED`, Cheney-scan new evacuees, repeat until convergence, then clear dead entries before `advise_dontneed`); minor GC must not strongly root nursery keys from old-gen `WeakMap`s.
4. **`Map`/`Set` object key hashing:** Moving `HeapPtr32` offsets cannot be hashed directly without a stable object identity hash or GC rehash.
5. **RegExp UTF-16 & ReDoS stack cap:** Operate directly on Latin-1/UTF-16 units; bound backtracking frame stack and charge to `max_heap_bytes`; guard zero-width loops with `AdvanceStringIndex`; store `lastIndex` as `SmallValue`.
6. **`async`/`for..of`/`class`/`Proxy`/`eval` CapSec:** Microtask drain must consume VM fuel; `for..of` fast path must guard `proto_epoch`/iterator override and invoke `IteratorClose`; segregate private fields from `getOwnPropertySymbols`; guard prototype-chain `Proxy` against `PIC_PROTO_INLINE` and enforce `immutablePrototype`; disallow direct `eval` and `(() => {}).constructor` in `lockdown` mode.
