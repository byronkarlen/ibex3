# LLP 0012: Opt-In SharedArrayBuffer and Atomics (Zero-Cost When Unused)

**Type:** RFC
**Status:** Active (Panel-reviewed 2026-12-06; implemented in `crates/ibex-heap`, `crates/ibex-vm`, `crates/ibex-shared-mem`)
**Systems:** Heap, VM, Seam, Security, Host, Snapshot
**Author:** Charlie Cheever
**Implementer:** Charlie Cheever / Antigravity
**Date:** 2026-12-05
**Revised:** 2026-12-06 (Post-panel revision addressing 4-seat Pass 1 reviews in `llp/reviews/0012-*.md`: Option A untyped raw memory + audited ISA-level `asm!` 1/2/4/8-byte atomic primitives recorded in `TCB.md`, Verus-proved slice exclusion for `EPT_KIND_BUFFER_SHARED = 5`, removal of `ExternalBacking::Deref`, narrow-waist detach vs sliceable split, futex waiter table in `ibex-shared-mem`, unified lock-atomic `WaiterRegistration::complete_timeout`, feature-gated C fast path, and explicit `LLP 0007` opt-in amendment)
**Related:** LLP 0000, LLP 0001, LLP 0003, LLP 0005.001, LLP 0006.005, LLP 0007, LLP 0007.001, LLP 0010, LLP 0011, LLP 0013, LLP 0015, LLP 0016, LLP 0018

## 1. Summary, Consumers & Scope Boundary

This RFC specifies an **opt-in, strictly pay-for-what-you-use** design for ES2024 `SharedArrayBuffer`, `Atomics`, and `Atomics.waitAsync` in `ibex3`.

### Named consumers & explicit `LLP 0007` relationship

By default, `LLP 0007`'s `SharedBytes`, `TypedSlab`, and single-writer `FrameBuffer` / `RingSlab` handoff remain the recommended primitives for all turn-driven apps and deterministic UI/data modules. `LLP 0012` amends `LLP 0007` with an explicit **opt-in carve-out** for two workloads that turn-level `FrameBuffer` detach/publish handoff cannot serve:

1. **Parallel multi-`Vm` (`VmPool`) numeric compute / shared rings:** Two or more thread-pinned `ibex3` `Vm` instances sharing a lock-free numeric ring or scratchpad imported via `import_shared_buffer` and synchronized with `Atomics.*` without serializing or detaching across turns.
2. **Sub-turn native audio/DSP & GPU command rings:** Real-time Rust/Swift/Kotlin audio callbacks (2.6 ms audio quantum) or GPU staging workers that cannot wait for a JS turn boundary to publish/detach a `FrameBuffer`, paired with turn-driven `Atomics.waitAsync` notifications into the host's turn loop.

`NOT-DOING.md` already permits narrow, audited `unsafe` Rust and assembly behind tested boundaries. Because `shared-memory` is strictly Cargo-feature-gated (OFF by default) and per-realm opt-in, default `ibex3` builds pay **0 bytes, 0 symbols, and 0 instructions**.

Core requirements:

1. **Strict zero-cost when unused (compile-time & runtime):**
   - Gated behind Cargo feature `shared-memory` (OFF by default in `ibex-heap`, `ibex-vm`, `ibex-cli`).
   - Default release `ibex3` binary adds **0 bytes**, **0 `ibex_shared_mem*` / `SharedBacking` / `Atomics` symbols**, **0 new `CellKind`s**, **0 extra fields** on `Vm` or `Heap`, and **0 extra instructions** in `dispatch.c` or non-shared `ArrayBuffer`/`TypedArray` hot paths.
2. **Two-layer capability gating (OCap):**
   - Even when compiled with `--features shared-memory`, `SharedArrayBuffer` and `Atomics` are **never** exposed ambiently on `globalThis`.
   - A host must explicitly opt in per realm (`ibex_shared_mem::install(&mut vm, policy)`), granting a scoped `SharedMemPolicy` (`can_block`, `max_shared_bytes`, `max_async_waiters`, optional `SharedMemWakeup` sink, optional `interrupt` flag).
3. **Honest hardware-level memory contract (zero Rust `&[u8]`/`&mut [u8]` aliasing & zero mixed-size Rust atomic UB):**
   - Shared backing memory is **never** represented as Rust `&[u8]`, `&mut [u8]`, or `Box<[AtomicU64]>` accessed through mixed-width `Atomic*::from_ptr` (which Rust's C++20-derived atomic memory model forbids as UB under concurrent mixed-size JS views).
   - Instead, `SharedBacking` allocates untyped 8-byte-aligned raw storage outside the Rust abstract machine and routes every 1/2/4/8-byte aligned load, store, RMW, and racy byte copy through one narrow, audited ISA-level `core::arch::asm!` primitive layer (`aarch64` & `x86_64`, documented in `TCB.md` §4.11; portable single-granularity `AtomicU64` masked-CAS fallback for `miri` / other targets).
4. **Main-thread deadlock freedom & lock-atomic turn-driven `waitAsync`:**
   - `SharedMemPolicy::can_block` defaults to `false` (matching browsers and turn-driven UI threads). Calling `Atomics.wait` on a non-blocking realm throws `TypeError` per ES2024 §25.4.12.
   - `Atomics.waitAsync` works on non-blocking realms via an opaque `WaiterRegistration` handle whose timeout, `Atomics.notify`, and realm-drop cancellation all share a single critical section under the per-location waiter mutex (preventing timed-out waiters from stealing subsequent `notify` counts per ES2024 `EnqueueAtomicsWaitAsyncTimeoutJob`).
5. **Memory-cap containment, fail-closed snapshots, and deterministic replay isolation:**
   - Every shared backing is charged to `Heap::shared_atomic_bytes` (included in `Heap::charged_bytes() <= max_heap_bytes`) AND bounded by `policy.max_shared_bytes`, preserved across major GC via explicit `ExternalBacking::byte_len()` (no `Deref<Target=[u8]>`).
   - `IBS0` heap snapshots and `RealmTemplate` captures fail closed (`VmError::Verify`) if any live `SharedArrayBuffer` or `ExternalBacking::SharedAtomic` is reachable.
   - Deterministic/replayable sessions (`ibex-agent`, `ibex-verify`, `exact3` replay journals) never install `ibex-shared-mem`.
6. **Zero-copy Rust / native interop:**
   - Hosts mint an `Arc<SharedBacking>` in Rust and import it into one or more `ibex3` realms with zero copies (`alloc_shared_backing`, `import_shared_buffer`, `export_shared_buffer`).

## 2. Non-Goals

- **No multi-threaded shared JS heap.** Each `Vm` remains single-threaded with its own stop-the-world generational cage (`LLP 0001`). Only raw byte buffers (`SharedArrayBuffer`) cross threads.
- **No `SharedArrayBuffer.prototype.grow` (growable SAB) in v1.** Fixed-length ES2024 `SharedArrayBuffer` first; growable SABs can layer cleanly later without changing the `SharedBacking` primitive boundary.
- **No automatic `SharedArrayBuffer` installation in `ibex-web-core` or default `ibex3` CLI.** Always explicit opt-in via `ibex-shared-mem` (or `--enable-shared-memory` when `ibex-cli` is built with `--features shared-memory`).
- **No implicit `SharedArrayBuffer` support inside deterministic replay journals.** Replayable modules continue to use immutable `SharedBytes` / `TypedSlab` / `PublishedFrame` (`LLP 0007`).

## 3. Architecture & Crate Boundary

Following the opt-in crate pattern established by `ibex-intl`, `ibex-web-core`, and `ibex-native-abi`:

```text
ibex-heap  (feature = "shared-memory", OFF by default)
  └── ArrayBufferCell header bit `FLAG_AB_SHARED = 1 << 15` (unused on ArrayBufferCell)
  └── Single-source EPT tag `EPT_KIND_BUFFER_SHARED = 5` in `ept_core.rs`
      + `ept_validate_slice_kind` & `ept_validate_mut_kind` (Verus-proved in `ept_proofs.rs` to reject kind 5)
      + `ept_validate_buffer_any_slot` (`is_buffer_attached` — splits "detached" from "sliceable")
  └── `ExternalBacking`: explicit `byte_len()` / `as_slice()` (no `Deref<Target=[u8]>`)
  └── #[cfg(feature = "shared-memory")] `SharedBacking` (pure untyped 8-aligned bytes + len + monotonic u64 id;
      ZERO WaiterList/Condvar/wakeup types!) + narrow ISA-level `asm!` atomic primitive layer
  └── #[cfg(feature = "shared-memory")] `ExternalBacking::SharedAtomic(Arc<SharedBacking>)` + `Heap::shared_atomic_bytes`

ibex-vm    (feature = "shared-memory", OFF by default; implies ibex-heap/shared-memory)
  └── Narrow-waist detach split (`is_buffer_attached`) in TypedArray / DataView
  └── `ArrayBuffer.prototype.*` & `detach_array_buffer` reject `FLAG_AB_SHARED` per ES2024
  └── #[cfg(feature = "shared-memory")] `typed_array_shared.rs` atomic Relaxed TypedArray / DataView / bulk / structuredClone helpers
  └── #[cfg(feature = "shared-memory")] `#ifdef IBEX_SHARED_MEMORY` inline ISA-level relaxed loads/stores in `dispatch_abi.h` (`inline_ta_get`/`inline_ta_put`; 0 bytes when feature is OFF)
  └── `IBS0` snapshot & `RealmTemplate` rejection for `FLAG_AB_SHARED` / `SharedAtomic`
  └── #[cfg(feature = "shared-memory")] `Vm::shared_mem: Option<SharedMemSlot>`
  └── Uses existing `InvokeExternalNative` hook + non-constructor bit `0x8000` + `take_external_new_target` (0 new opcodes, 0 new BuiltinIds)

crates/ibex-shared-mem  (opt-in crate; depends on ibex-vm with feature = "shared-memory")
  └── Process-global futex-style `WaiterTable` keyed by `(backing.id(), byte_offset)` (100% outside `ibex-heap`)
  └── `SharedArrayBuffer` constructor + `SharedArrayBuffer.prototype.{byteLength, slice, [Symbol.toStringTag]}` + `[Symbol.species]`
  └── `Atomics.{add, and, compareExchange, exchange, isLockFree, load, notify, or, store, sub, wait, waitAsync, xor, [Symbol.toStringTag]}`
  └── Lock-atomic `WaiterRegistration::complete_timeout`, `Condvar` sync waits with interrupt polling, turn-driven `drain_wait_async`
  └── Host Rust API: `SharedMemPolicy`, `SharedMemWakeup`, `WaiterRegistration`, `install`, `alloc_shared_backing`, `import_shared_buffer`, `export_shared_buffer`, `drain_wait_async`
```

## 4. Heap Layout, EPT Segregation, and ISA-Level Atomic Primitives

### 4.1 Reusing `ArrayBufferCell` + Narrow-Waist EPT Segregation

`ArrayBufferCell` (`crates/ibex-heap/src/cell.rs`, 32 bytes) and `TypedArrayCell` (40 bytes) remain unchanged in size:

- **Header bit:** `pub const FLAG_AB_SHARED: u32 = 1 << 15;` (bit 15 is unused on `ArrayBufferCell`; bits 10 and 13 remain `FLAG_IMMUTABLE_PROTO` and `FLAG_AB_RESIZABLE`).
- **EPT kind tag:** `pub const EPT_KIND_BUFFER_SHARED: u32 = 5;` in `crates/ibex-heap/src/ept_core.rs`.
- **Verus-proved slice exclusion (`formal/verus/ept_proofs.rs`):**
  - `ept_validate_slice_kind(k)` requires `k != EPT_KIND_EMPTY && k != EPT_KIND_BUFFER_SHARED` and gates `resolve_slice` and `resolve_subslice`.
  - `ept_validate_mut_kind(k)` requires `k != EPT_KIND_EMPTY && k != EPT_KIND_BUFFER_RO && k != EPT_KIND_BUFFER_SHARED` and gates `resolve_slice_mut` and `resolve_subslice_mut`.
  - `ept_resolve_buffer_ro` and `ept_resolve_buffer_rw` (both Rust and C `dispatch_abi.h`) continue to accept ONLY kinds `2` (`BUFFER`) and `4` (`BUFFER_RO`) — never kind `5`.
  - Consequently, no Rust `&[u8]` or `&mut [u8]` slice can ever be minted over a `SharedBacking`, even if a caller passes `expected_kind = EPT_KIND_BUFFER_SHARED`.
- **Splitting "detached" from "not sliceable":**
  - `ept.is_buffer_attached(handle)` validates `ept_validate_buffer_any_slot` (accepts kinds `2`, `4`, and `5`) and is used strictly for liveness/detach checks in `TypedArray` and `DataView`.
  - `ept.resolve_buffer_shared(handle)` returns raw `Option<(*mut u8, usize)>` strictly for kind `5`, consumed only by the atomic primitive layer.
  - Non-shared consumers (`ibex-seam` `SharedBytes`/`TypedSlab`/`FrameBuffer`, `ibex-web-core` `TextDecoder`/`TextEncoder`, `ibex-agent` `replay`/`artifacts`, `fast_host_desc`) continue calling `resolve_subslice(..., EPT_KIND_BUFFER)` or `resolve_buffer_rw` and therefore fail closed on `SharedArrayBuffer` views (matching WHATWG `TextDecoder`/`TextEncoder` SAB rejection).
- **Explicit `ExternalBacking` accounting (no `Deref<Target=[u8]>`):**
  - `ExternalBacking` drops `impl Deref<Target = [u8]>` in favor of explicit `byte_len(&self) -> usize` and `as_slice(&self) -> Option<&[u8]>` (returning `None` for `SharedAtomic`).
  - Major GC sweep (`gc.rs`), `release_external`, `rebind_external_ptrs`, and `Heap::charged_bytes()` all use `byte_len()` and track `shared_atomic_bytes` explicitly so live SABs never drop to 0 charged bytes after GC.
- **Brand separation:** `ArrayBuffer.prototype.{byteLength, slice, detached, resizable, maxByteLength, resize, transfer, transferToFixedLength}` and `Vm::detach_array_buffer` all reject `FLAG_AB_SHARED` with `TypeError`. `SharedArrayBuffer.prototype.{byteLength, slice}` reject non-`FLAG_AB_SHARED` `ArrayBufferCell`s with `TypeError`.

### 4.2 Untyped Raw `SharedBacking` & Audited ISA-Level Primitive Layer

```rust
pub struct SharedBacking {
    ptr: NonNull<u8>,   // 8-byte aligned raw allocation (size = byte_len.max(1).div_ceil(8) * 8)
    byte_len: usize,
    alloc_size: usize,
    id: u64,            // process-unique monotonic ID for futex WaiterTable keying (ABA-proof)
}
```

- **No Rust abstract-machine typing:** `SharedBacking` is allocated via `std::alloc::alloc_zeroed(Layout::from_size_align(alloc_size, 8))` and never cast to `&[u8]`, `&mut [u8]`, or `&Atomic*` on hardware targets.
- **ISA-level primitives (`crates/ibex-heap/src/shared_mem.rs`, documented in `TCB.md` §4.11):**
  - **`aarch64` (`core::arch::asm!`):**
    - Relaxed 1/2/4/8-byte aligned loads/stores: `ldrb`/`ldrh`/`ldr w`/`ldr x` and `strb`/`strh`/`str w`/`str x` (single-copy atomic on ARMv8).
    - SeqCst 1/2/4/8-byte aligned loads/stores: `ldarb`/`ldarh`/`ldar w`/`ldar x` and `stlrb`/`stlrh`/`stlr w`/`stlr x`.
    - SeqCst RMW (`add`, `sub`, `and`, `or`, `xor`, `xchg`, `cmpxchg`) at 1/2/4/8 bytes: `ldaxr{b,h,,}` + `stlxr{b,h,,}` LL/SC loops (portable across all ARMv8.0+ CPUs).
  - **`x86_64` (`core::arch::asm!`):**
    - Relaxed 1/2/4/8-byte aligned loads/stores: `mov` (naturally aligned 1/2/4/8-byte accesses are single-copy atomic on x86-64).
    - SeqCst loads: `mov` (with compiler barrier); SeqCst stores: `xchg` (implicit `lock` full fence).
    - SeqCst RMW: `lock xadd` (`add`/`sub`), `xchg` (`exchange`), `lock cmpxchg` (`compareExchange` and `and`/`or`/`xor` CAS loops).
  - **Racy byte copies (`read_bytes_relaxed`, `write_bytes_relaxed`, `copy_within_relaxed`, `copy_to_shared_relaxed`, `fill_bytes_relaxed`):** Built strictly over the ISA-level relaxed primitives (handling overlap direction for `copy_within` / overlapping `TypedArray.prototype.set`), never calling Rust/LLVM `ptr::copy` on shared memory.
  - **Portable / Miri fallback (`cfg(miri)` or non-`aarch64`/non-`x86_64`):** Single-granularity `AtomicU64` bit extraction for loads and masked `AtomicU64::compare_exchange_weak` loops for 1/2/4-byte writes/RMWs — 100% UB-free under Miri.
- **Feature-gated C fast path (`#ifdef IBEX_SHARED_MEMORY` in `dispatch_abi.h`):**
  - Compiled ONLY when `ibex-vm` builds with `--features shared-memory` (**0 bytes / 0 instructions** in default builds).
  - `inline_ta_get` and `inline_ta_put` keep the existing non-shared fast path untouched; on kind-5 miss, `ept_resolve_typed_array_shared` verifies EPT kind `5`, generation, bounds, and natural alignment, then executes an inline ISA-level `asm volatile` relaxed load/store so hot SAB `Float32Array`/`Int32Array`/`Uint8Array` loops avoid per-element Rust FFI calls.

## 5. `Atomics.wait`, `Atomics.waitAsync`, and `Atomics.notify`

### 5.1 Global Futex Waiter Table in `crates/ibex-shared-mem`

Waiter management lives **entirely** in `crates/ibex-shared-mem/src/waiter.rs` (zero waiter types in `ibex-heap`), keyed by `(backing.id(), byte_offset)`:

- Buffers used purely for lock-free rings never touch the waiter table (**zero allocation overhead**).
- Each key maps to a FIFO queue of `WaiterEntry` items (`Sync` `Condvar` or `Async` `(waiter_id, realm_id, token, ready_queue, wakeup, deadline)`).

### 5.2 Lock-Atomic Completion Protocol (`notify`, `timeout`, `cancel`)

`Atomics.notify`, `WaiterRegistration::complete_timeout()`, `drain_wait_async` deadline expiry, and realm-drop cancellation **all acquire the same waiter-table mutex** before mutating the queue:

1. **Blocking `Atomics.wait(ta, index, value, timeout)`:**
   - Validates `Int32Array`/`BigInt64Array` backed by `SharedArrayBuffer`, `index`, `value`, `timeout`, then checks `policy.can_block` (`TypeError` if `false`).
   - Under lock: `load_seqcst` slot; if `!= expected` returns `"not-equal"`; if `timeout == 0` returns `"timed-out"`; else enqueues `Sync` waiter and waits on `Condvar` (in 5 ms slices when `policy.interrupt` is attached so shutdown/watchdog never hangs).
   - On timeout or interrupt, re-acquires the waiter-table lock and removes itself before returning `"timed-out"` (or `"ok"` if a racing `notify` already won!).
2. **Non-blocking `Atomics.waitAsync(ta, index, value, timeout)`:**
   - Works even when `policy.can_block == false`.
   - Under lock: if `load_seqcst != expected` returns `{ async: false, value: "not-equal" }`; if `timeout == 0` returns `{ async: false, value: "timed-out" }`.
   - Otherwise enforces `policy.max_async_waiters` (default 256, throwing `RangeError` if exceeded), creates a GC-rooted `HostPromise`, enqueues an `Async` waiter, and if `deadline.is_some()` passes an opaque `WaiterRegistration` to `wakeup.schedule_timeout(reg, deadline)`.
   - When `Atomics.notify` or `reg.complete_timeout()` wins the lock race, it removes the waiter atomically, pushes `(token, WaitResult)` to that realm's `ready_queue`, releases the lock, and calls `wakeup.on_ready()`.
   - Same-realm `Atomics.notify` immediately drains its own `ready_queue` into the VM's microtask queue; cross-thread wakeups are resolved on the target realm's next turn via `ibex_shared_mem::drain_wait_async(&mut vm)`.
   - On `Vm` drop, `SharedMemHostState::drop` removes all pending async waiters for `realm_id` under the waiter-table lock so a torn-down realm never leaks entries or steals wakeups.

## 6. GC, Memory Cap, Snapshots, and Capability Security

- **GC & cap accounting:** Every `new SharedArrayBuffer(n)` or `import_shared_buffer` checks `shared_atomic_bytes + n <= policy.max_shared_bytes` and `heap.charged_bytes() + n <= heap.max_heap_bytes` (triggering major GC first if needed). Major GC retains `shared_atomic_bytes` for marked live `SharedAtomic` slots and drops `Arc<SharedBacking>` + clears EPT slots on sweep.
- **Snapshots & `RealmTemplate`:** `save_snapshot`, `snapshot_validate`, and `capture_template` all explicitly reject `FLAG_AB_SHARED` and `ExternalBacking::SharedAtomic` with `VmError::Verify` (in addition to `live_host_roots > 0` failing closed).
- **`structuredClone`:** Clones `SharedArrayBuffer` (and `TypedArray`/`DataView` views over one) by `Arc::clone` of the underlying `SharedBacking` **only** if `vm.shared_mem.is_some()`; otherwise throws `TypeError`.
- **Consumer compatibility matrix:**

| Consumer | Behavior on `SharedArrayBuffer` / SAB view |
|---|---|
| `TypedArray` / `DataView` | Supported via ISA-level relaxed atomics (+ feature-gated C fast path) |
| `Atomics.*` | Full ES2024 support (`wait`/`waitAsync` require SAB `Int32Array`/`BigInt64Array`) |
| `ArrayBuffer.prototype.*` / `detach` | Throws `TypeError` (brand-checked) |
| `SharedArrayBuffer.prototype.*` | Supported (brand-checked, rejects non-shared `ArrayBuffer`) |
| `structuredClone` | Shares `Arc<SharedBacking>` if realm opted in; throws `TypeError` otherwise |
| `TextDecoder` / `TextEncoder` | Rejects (WHATWG spec; fails closed via `resolve_subslice(..., EPT_KIND_BUFFER)`) |
| `ibex-seam` (`SharedBytes`/`TypedSlab`/`FrameBuffer`) | Rejects (fails closed via EPT kind `2`/`4` checks; use `export_shared_buffer`) |
| `IBS0` snapshot / `RealmTemplate` | Rejects with `VmError::Verify` |

## 7. Host API (`crates/ibex-shared-mem`)

```rust
pub struct SharedMemPolicy {
    pub can_block: bool,                        // default: false
    pub max_shared_bytes: usize,                // default: 8 MiB
    pub max_async_waiters: usize,               // default: 256
    pub wakeup: Option<Arc<dyn SharedMemWakeup>>,
    pub interrupt: Option<Arc<AtomicBool>>,
}

pub trait SharedMemWakeup: Send + Sync {
    fn on_ready(&self);
    fn schedule_timeout(&self, reg: WaiterRegistration, deadline: Instant) {
        let _ = (reg, deadline);
    }
}

pub fn install(vm: &mut Vm, policy: SharedMemPolicy) -> Result<(), VmError>;
pub fn alloc_shared_backing(byte_len: usize) -> Result<Arc<SharedBacking>, OutOfMemory>;
pub fn import_shared_buffer(vm: &mut Vm, backing: Arc<SharedBacking>) -> Result<Value, VmError>;
pub fn export_shared_buffer(vm: &Vm, val: Value) -> Option<Arc<SharedBacking>>;
pub fn drain_wait_async(vm: &mut Vm) -> Result<usize, VmError>;
```

## 8. Verification Plan

1. **Zero-cost gate (default build):**
   - `cargo build --release -p ibex-cli` (default features): `nm` confirms **0** `ibex_shared_mem` / `SharedBacking` / `Atomics` symbols and **0 bytes** stripped size growth.
2. **Formal proofs:**
   - `./scripts/verify-proofs.sh`: Verus proves `EPT_KIND_BUFFER_SHARED` is rejected by `resolve_buffer_ro`, `resolve_buffer_rw`, `resolve_slice_any`, and `resolve_subslice_mut_any`, and cleared cleanly by `clear_gc_entry`.
   - `c_abi_parity.rs` locks `EPT_KIND_BUFFER_SHARED == 5u` and proves C `ept_resolve_buffer_ro`/`_rw` reject kind `5`.
3. **Test262 compliance (`--features shared-memory` + `--enable-shared-memory`):**
   - Run upstream `tc39/test262` `built-ins/SharedArrayBuffer` and `built-ins/Atomics` (single-agent + `waitAsync`).
4. **Concurrency, litmus, timeout-race, cap, and GC stress:**
   - Multi-thread stress tests (4 concurrent JS `Vm` threads hammering `Atomics.add`/`compareExchange`/`wait`/`notify` + mixed-width `Uint8Array`/`Int32Array`/`DataView` concurrent reads/writes) under `IBEX_GC_STRESS=1`.
   - Timeout-vs-notify race tests proving a timed-out async waiter NEVER steals a subsequent `Atomics.notify(..., 1)`.
   - `IBS0` snapshot + `RealmTemplate` rejection tests, major-GC `max_shared_bytes` / `max_heap_bytes` cap accounting tests, and realm-drop waiter cleanup tests.
