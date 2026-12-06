# Panel Review — LLP 0012 (fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model fable --effort xhigh --permission-mode plan`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1, HEAD `2a7afad`; Seat 1 Neon [weight 1] unavailable due to HTTP 429 quota, proceeded short on 4 seats with user approval)

---

**Verdict: not ready.** One headline guarantee is false as designed, nothing in this repo can consume the feature yet, and the integration cost is mis-stated. Four fundamental issues, most serious first.

## 1. The "zero Rust UB" mechanism is itself UB under Rust's atomics model

**Issue.** §4.2 accesses the same bytes at different widths: `AtomicU8` for `DataView` and `Uint8Array`, `AtomicI16/32/64` for other views and `Atomics.*`, over storage typed `Box<[AtomicU64]>`. The `core::sync::atomic` module docs ("Memory model for atomic accesses") forbid this: unsynchronized atomic accesses must be "either disjoint, access the exact same memory (including using the same access size), or both be reads". The docs give a `&AtomicU16`/`&AtomicU8` example labelled UB. I checked this in the local 1.97 std source; the pinned 1.99.1 has no `rust-src` installed.

**Why fundamental.** Guest JS picks the view widths, so two threads racing an `Int32Array` store against a `Uint8Array` store is trivial to produce. Requirement #3 and the whole "Relaxed slow path" rest on this. The §8 plan cannot catch it: TSan does not model the rule, and Miri (CI-enforced for `ibex-heap`, `TCB.md:34`) should reject it.

Two related claims in §4.1 also do not hold:
- **"Structurally impossible" aliasing:** resolvers take a caller-supplied `expected_kind`, and `ept_validate_mut_kind` rejects only RO and EMPTY (`ept_core.rs:435`). So `resolve_slice_mut(h, 5)` and `resolve_slice(h, 5)` would mint slices over shared memory (`ept.rs:289,306`).
- **Present-tense proof:** `EPT_KIND_BUFFER_SHARED` and its Verus proof are absent at HEAD (`ept_core.rs:28-33`; no mention in `ept_proofs.rs`).

**Instead.** Treat shared backing as memory outside the Rust abstract machine. Allocate it raw and access it only through a small `asm!` or out-of-line shim (per-width load/store/RMW plus a racy memcpy). Record it in `TCB.md` as a machine-level assumption and drop the "zero UB" wording. Make every slice-returning resolver reject kind 5 and prove that.

## 2. No consumer exists in this repo, and a much simpler design covers what does

**Issue.** Nothing here can put a second thread on a SAB:
- `Vm` is thread-pinned (`ibex-agent/src/pool.rs:4`), and there is no Worker, `postMessage` or `MessagePort`.
- `structuredClone` is same-realm (`builtins_extra.rs:1269`), so §6.3's "target realm" has no referent.
- The only cross-thread peer is host code, which LLP 0007 §2.3 already serves with `FrameBufferPool`/`PublishedFrame`/`RingSlab` (`ibex-seam/src/frame_buffer.rs:1-13`). Those use ownership transfer, keep the C fast paths, and have no racing memory.
- LLP 0007 line 99 records the project's own measurement that SAB saved 7–40 µs and says to keep it optional.
- Test262 already skips these features citing LLP 0012 (`scripts/test262.mjs:131-134`), and `$262.agent` does not exist.

**Why fundamental.** `NOT-DOING.md` is binding and requires naming what this unblocks and what comes off the doing-list; the RFC does neither. The only phase with a consumer (Phase 3) is marked optional. I cannot see exact3, so a real need may exist there, but the RFC must name and measure it.

**Instead.** Either park it on NOT-DOING with an unblock condition (a measured workload `RingSlab`/`PublishedFrame` cannot meet), or ship only the single-agent ES surface:
- `SharedArrayBuffer` as a brand on ordinary non-detachable owned backing.
- `Atomics.*` as plain operations, with `notify` returning 0 and `wait` throwing or timing out.

An unshared SAB is spec-indistinguishable, and this needs no new EPT kind, atomics or `Condvar`.

## 3. "Fails closed automatically" means "looks detached", and the unified backing breaks cap accounting

**Issue.** `is_live(h, EPT_KIND_BUFFER)` is the detach test (`ept.rs:267`, `typed_array.rs:320`). It has about 80 call sites in 25 files across six crates, plus about 80 slice/pointer resolve sites. Under kind 5, unmodified code sees length 0, reads return NaN, and writes silently no-op (`typed_array.rs:365,504`). There is no slow path to bail out to; each site needs a three-way rewrite or an explicit rejection.

**Why fundamental.** This is not the "small cfg hooks" of §3, and three of the files that must grow sit at the 1,500-line cap (`typed_array.rs` 1497, `builtins_extra.rs` 1457, `gc.rs` 1403). Separately, §4.1's "`Deref` returns `&[]`" defeats requirement #5: major GC recomputes charged bytes from `ext.data.len()` (`gc.rs:962-969`, also `external.rs:312`, `ept.rs:470`). Shared bytes would drop to zero charged after the first major GC.

**Instead.** Land a narrow-waist refactor first, with no SAB:
- One buffer-access resolver returning plain / read-only / shared.
- Explicit `len()` on `ExternalBacking` in place of `Deref`.
- "Detached" split from "not sliceable".

Then add to the RFC an explicit table of which consumers accept shared views.

## 4. The crate boundary in §3 does not typecheck

**Issue.** `SharedBacking` must live in `ibex-heap`, because it is an `ExternalBacking` payload. Yet it embeds `WaiterList` entries holding `Arc<dyn SharedMemWakeup>` and `Condvar`s, which §3 places in `ibex-shared-mem`.

**Why fundamental (lesser).** Either the waiter machinery and its foreign-thread host callbacks move into the proved kernel crate, or the type must be erased. Both contradict the stated boundary.

**Instead.** Keep `SharedBacking` as bytes plus length, and put a process-global futex-style waiter table keyed by (backing, offset) entirely in `ibex-shared-mem`.

## Claims I checked that do hold

- C and AOT fast paths accept only kinds 2 and 4 (`dispatch_abi.h:713-757`), so kind 5 is rejected there as the RFC says.
- Bit 15 is unused on `ArrayBufferCell` (`cell.rs:33-45`).
