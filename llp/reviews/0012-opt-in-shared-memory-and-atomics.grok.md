# Panel Review — LLP 0012 (grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -p ... -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1, HEAD `2a7afad`; Seat 1 Neon [weight 1] unavailable due to HTTP 429 quota, proceeded short on 4 seats with user approval)

---

I'll review LLP 0012 against the heap, VM, AOT, seam, and Verus sources, and only flag assumptions that do not hold.Two load-bearing claims do not hold. The opt-in boundary, the fixed `ArrayBufferCell`, and kind `5` failing today's `ept_resolve_buffer_ro` / `inline_ta_get` / AOT byte paths are real.

## 1. `Box<[AtomicU64]>` plus mixed-width `Atomic*::from_ptr` is Rust UB

Requirement 3 says shared memory is never aliased as `&[u8]` / `&mut [u8]` and is touched only through atomics, so concurrent mutation has no Rust undefined behavior. Section 4.2 then stores the buffer as `Box<[AtomicU64]>` and reads it back as `AtomicU8` / `U16` / `U32` / `U64` via `from_ptr` (`Relaxed` for ordinary `TypedArray` and `DataView`, `SeqCst` for `Atomics.*`).

That access pattern is undefined under the C++20 model Rust atomics use. Overlapping atomic operations of different widths are a different-sized access to the same location, and `AtomicU8::from_ptr` into memory whose Rust type is `AtomicU64` is exactly that. ECMAScript requires those overlaps: a `DataView` byte access, an `Int32` `Atomics.add`, and a `BigInt64` load can all hit one buffer at once, and the spec defines the result. ThreadSanitizer will not save this. On x86-64 and arm64 the instructions often look fine while LLVM is still allowed to treat each 8-byte slot as a single `AtomicU64`.

`Relaxed` for plain element accesses and `SeqCst` for `Atomics.*` is the right ordering story. The representation is what breaks the safety claim.

Allocate untyped, 8-aligned storage (`alloc` + a pointer wrapper). Do not use `Box<[AtomicU64]>` and do not implement `Deref<Target = [u8]>`. Perform each 1/2/4/8-byte load, store, and RMW with architecture atomic instructions so LLVM never sees a typed atomic object. State the contract as the hardware memory model. `std::sync::atomic::from_ptr` of mixed widths does not meet requirement 3.

## 2. Kind `5` is not a structural barrier, and it is not an atomic slow path

The RFC treats "rejected by the existing buffer resolvers" as both the non-aliasing proof and the dispatch into a Rust atomic path, with no `dispatch.c` or `ibex-aot` edits. The resolvers do not work that way.

`ept_resolve_buffer_ro` and `resolve_buffer_rw` accept only kinds `2` and `4`, so today's C and AOT byte fast paths will not load a kind-`5` pointer. The generic API will. `resolve_slice` / `resolve_subslice` build `&[u8]` for whatever `expected_kind` matches the slot. `ept_validate_mut_kind` returns true for every kind other than `EPT_KIND_BUFFER_RO` and `EPT_KIND_EMPTY`, and `resolve_slice_mut` then builds `&mut [u8]`. `resolve_slice(handle, EPT_KIND_BUFFER_SHARED)` and `resolve_slice_mut(handle, EPT_KIND_BUFFER_SHARED)` succeed. A Verus lemma that kind `5` is not kind `2` or `4` does not prove that no Rust slice is formed.

The heap already assumes every external payload is a byte slice:

- `ExternalBacking` implements `Deref<Target = [u8]>`. An empty deref makes `data.len()` `0`.
- Major GC and snapshot restore recompute `external_bytes` and `shared_external_bytes` from `ext.data.len()` (`gc.rs`), then `charged_bytes()` trusts those counters. After the next major GC a live SAB charges `0` and the `max_heap_bytes` cap is gone.
- `rebind_external_ptrs` retags from `is_shared()`: `Shared` becomes `EPT_KIND_BUFFER_RO`, everything else becomes `EPT_KIND_BUFFER`, and the EPT length is `data.len()`. A kind-`5` payload that ever reaches rebind is published to the C/AOT fast path as a normal buffer.
- Snapshots serialize `&e.data`.

The same predicate is also the detached check. `is_live(handle, EPT_KIND_BUFFER)` is `resolve_buffer_ro`, and `is_typed_array_detached` uses it. Kind `5` is detached, so `typed_array_effective_len` is `0` and `typed_array_get_f64` returns NaN before `ta_resolve_bytes_ro`. C still uses the header length, misses `inline_ta_get`, and drops into that detached slow path. There is no live view waiting for an atomic branch. The obvious repair, teaching `ept_resolve_buffer_ro` to accept kind `5`, turns the fast paths the RFC refuses to touch into non-atomic aliasing.

Keep kind `5` out of the slice API: `ept_validate_mut_kind`, `resolve_slice`, and `resolve_slice_mut` should reject it, and the proof should be about that. Store `Arc<SharedBacking>` as its own payload with an explicit `byte_len`, and point the sweep, the cap, the snapshot reject, and `rebind_external_ptrs` at that length and at kind `5`. Split "detached" from "atomic-shared" in `is_typed_array_detached` so kind `5` stays attached and still fails `ept_resolve_buffer_ro`. C and AOT stay unchanged only if kind `5` never enters those two resolvers.
