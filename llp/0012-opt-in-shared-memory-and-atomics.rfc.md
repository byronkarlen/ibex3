# LLP 0012: Opt-In SharedArrayBuffer and Atomics (Zero-Cost When Unused)

**Type:** RFC
**Status:** Draft (Pending review & implementation)
**Systems:** Heap, VM, Seam, Security, Host, Snapshot
**Author:** Charlie Cheever
**Implementer:** TBD (Charlie Cheever / Antigravity)
**Date:** 2026-12-05
**Related:** LLP 0000, LLP 0001, LLP 0003, LLP 0005.001, LLP 0006.005, LLP 0007, LLP 0010, LLP 0011

## 1. Summary & Goals

This RFC specifies an **opt-in, strictly pay-for-what-you-use** design for ES2024 `SharedArrayBuffer`, `Atomics`, and `Atomics.waitAsync` in `ibex3` (and `exact3` worker/native-audio/GPU-staging hosts).

Core requirements:

1. **Strict zero-cost when unused (compile-time & runtime):**
   - Gated behind Cargo feature `shared-memory` (OFF by default in `ibex-heap`, `ibex-vm`, `ibex-cli`, `ibex-aot-rt`).
   - Default release `ibex3` binary adds **0 bytes**, **0 `ibex_shared_mem*` symbols**, **0 new `CellKind`s**, **0 extra fields** on `Vm` or `Heap`, and **0 extra instructions** in `dispatch.c` or non-shared `ArrayBuffer`/`TypedArray` hot paths.
2. **Two-layer capability gating (OCap):**
   - Even when compiled with `--features shared-memory`, `SharedArrayBuffer` and `Atomics` are **never** exposed ambiently on `globalThis`.
   - A host must explicitly opt in per realm (`ibex_shared_mem::install(&mut vm, policy)`), granting a scoped `SharedMemPolicy` (`can_block`, `max_shared_bytes`, optional `SharedMemWakeup` sink).
3. **Zero Rust Undefined Behavior under concurrent mutation:**
   - Shared backing memory is NEVER aliased as Rust `&[u8]` or `&mut [u8]`. It is stored as 8-byte-aligned `Box<[UnsafeCell<AtomicU8>]>` wrapped in `Arc<SharedBacking>` and accessed exclusively through atomic operations (`SeqCst` for `Atomics.*`, `Relaxed` for non-atomic `TypedArray`/`DataView` reads and writes).
4. **Main-thread deadlock freedom & turn-driven `waitAsync`:**
   - `SharedMemPolicy::can_block` defaults to `false` (matching browsers and Exact3's turn-driven UI thread). Calling `Atomics.wait` on a non-blocking realm immediately throws `TypeError` per ES2024 §25.4.12.
   - `Atomics.waitAsync` works on non-blocking turn-driven realms by posting completion wakeups into a host-provided `Arc<dyn SharedMemWakeup>` (integrating cleanly with `exact3`'s turn scheduler and `LLP 0011`'s `NativeInbox`).
5. **Memory-cap containment, fail-closed snapshots, and deterministic replay isolation:**
   - Every shared backing is charged to each importing/allocating realm's `max_heap_bytes` cap and swept by major GC via `Arc` refcount drop.
   - `IBS0` heap snapshots fail closed (`VmError::Verify`) if any live `SharedArrayBuffer` is reachable, identically to `HostCap`.
   - Deterministic/replayable `DeliveryJournal` sessions refuse `SharedMemoryCap` by default.
6. **Zero-copy Rust / Swift / Kotlin interop:**
   - Hosts can mint an `Arc<SharedBacking>` in Rust (or bridge it to Swift/Kotlin audio/render threads via `LLP 0011`) and import it into one or more `ibex3` realms with zero copies.

## 2. Non-Goals

- **No multi-threaded shared JS heap.** Each `Vm` remains single-threaded with its own stop-the-world generational cage (`LLP 0001`). Only raw byte buffers (`SharedArrayBuffer`) cross threads.
- **No `SharedArrayBuffer.prototype.grow` (growable SAB) in v1.** Fixed-length ES2024 `SharedArrayBuffer` first; `maxByteLength` / `grow()` can be layered later without changing the `SharedBacking` atomic model.
- **No automatic `SharedArrayBuffer` installation in `ibex-web-core` or default `ibex3` CLI.** Always explicit opt-in via `ibex-shared-mem`.
- **No implicit `SharedArrayBuffer` support inside `exact3` deterministic replay journals.** Shared memory is inherently non-deterministic across OS thread schedules; replayable UI/data modules should use immutable `SharedBytes` / `TypedSlab` / `PublishedFrame` (`LLP 0007`) instead.

## 3. Architecture & Crate Boundary

Following the exact opt-in crate pattern established by `ibex-intl`, `ibex-web-core`, and `ibex-native-abi`:

```text
ibex-heap  (feature = "shared-memory", OFF by default)
  └── ArrayBufferCell header bit `FLAG_SHARED` (reuses unused bit 10 on ArrayBufferCell)
  └── #[cfg(feature = "shared-memory")] SharedBacking + Heap::shared_buffers side table

ibex-vm    (feature = "shared-memory", OFF by default; implies ibex-heap/shared-memory)
  └── #[cfg(feature = "shared-memory")] atomic Relaxed path in TypedArray / DataView
  └── #[cfg(feature = "shared-memory")] IBS0 snapshot rejection for FLAG_SHARED cells
  └── #[cfg(feature = "shared-memory")] Vm::shared_mem_state: Option<SharedMemHostState>
  └── Uses existing `ExternalNativeFn` / `Vm::register_external_module` hook (0 new dispatch ops!)

crates/ibex-shared-mem  (opt-in crate; depends on ibex-vm with feature = "shared-memory")
  └── SharedArrayBuffer constructor + SharedArrayBuffer.prototype.{byteLength, slice, [Symbol.toStringTag]}
  └── Atomics.{add, and, compareExchange, exchange, isLockFree, load, notify, or, store, sub, wait, waitAsync, xor, [Symbol.toStringTag]}
  └── Lazy WaiterList (OnceLock<Mutex<WaiterList>>) + Condvar blocking + turn-driven waitAsync bridge
  └── Host Rust API: SharedMemPolicy, SharedMemWakeup, install(), alloc_shared_backing(), import_shared_buffer()
```

### Why a feature flag on `ibex-heap` / `ibex-vm` + separate `ibex-shared-mem` crate?

- `ibex-shared-mem` keeps all `SharedArrayBuffer` / `Atomics` JS builtins, waiter lists, `Condvar` logic, and `waitAsync` promise machinery **completely outside `ibex-vm`**.
- The tiny `#[cfg(feature = "shared-memory")]` hooks inside `ibex-heap` (~60 lines) and `ibex-vm` (~50 lines) are strictly required for:
  1. GC tracing/sweeping of `Arc<SharedBacking>` entries alongside `Heap::externals`.
  2. Atomic `Relaxed` element loads/stores in `TypedArray` and `DataView` when the underlying `ArrayBufferCell` has `FLAG_SHARED` set (eliminating Rust data-race UB).
  3. Distinguishing `ArrayBuffer` vs `SharedArrayBuffer` in `ArrayBuffer.prototype.*`, `ArrayBuffer.isView`, `TypedArray` constructors, `DataView` constructor, `structuredClone`, and `IBS0` snapshot verification.
- When `shared-memory` is OFF (the default), every single `#[cfg(feature = "shared-memory")]` branch compiles out completely: **0 bytes and 0 cycles**.

## 4. Heap Layout, Memory Model, and Rust UB Avoidance

### 4.1 Reusing `ArrayBufferCell` (Zero Cell-Size Growth)

`ArrayBufferCell` (`crates/ibex-heap/src/cell.rs`, 24 bytes) currently has:

```rust
#[repr(C)]
pub struct ArrayBufferCell {
    pub header: CellHeader, // flags & (FLAG_EXTERNAL | FLAG_COW), extra = byte_len
    pub ext_id: u32,
    pub pad: u32,
    pub data_ptr: *mut u8,
}
```

- On `ArrayBufferCell`, header flag bit 10 (`FLAG_TWO_BYTE` on strings, `FLAG_IMMUTABLE_PROTO` on objects) is unused. We define:
  ```rust
  /// Marks an `ArrayBufferCell` as a `SharedArrayBuffer` backed by `Heap::shared_buffers[ext_id]`.
  pub const FLAG_SHARED: u32 = 1 << 10;
  ```
- **Invariant:** A `FLAG_SHARED` `ArrayBufferCell` NEVER has `FLAG_EXTERNAL`, `FLAG_COW`, or `FLAG_HOST_ARENA` set, and is **never detachable** (`detach` / transfer fails with `TypeError`).
- `ArrayBufferCell.data_ptr` caches `backing.as_raw_ptr()` (aligned to 8 bytes) for O(1) access; `ArrayBufferCell.ext_id` indexes `Heap::shared_buffers: Vec<SharedSlot>` (with an O(1) freelist mirroring `Heap::external_free`).
- `ArrayBufferCell` remains **24 bytes**; `TypedArrayCell` remains **32 bytes**; `dispatch.c` requires **zero changes**.

### 4.2 Rust-Safe Concurrent Backing (`SharedBacking`)

Creating a Rust `&[u8]` or `&mut [u8]` slice pointing to memory concurrently written by another thread is immediate Undefined Behavior under Rust's memory model, even for simple reads. Therefore:

```rust
#[repr(C, align(8))]
pub struct AlignedAtomicBlock {
    // Allocated as Box<[AtomicU64]> of len = byte_len.div_ceil(8),
    // ensuring 8-byte alignment for AtomicI64 / AtomicU64 on arm64 & x86-64
    // and interior mutability via UnsafeCell inside AtomicU64.
    words: Box<[AtomicU64]>,
}

pub struct SharedBacking {
    storage: AlignedAtomicBlock,
    byte_len: usize,
    waiters: OnceLock<Mutex<WaiterList>>,
}
```

- **Alignment guarantee:** Backing with `Box<[AtomicU64]>` guarantees 8-byte alignment for every `AtomicI64`/`AtomicU64` (`BigInt64Array`/`BigUint64Array`), 4-byte alignment for `AtomicI32`/`AtomicU32`, and 2-byte alignment for `AtomicI16`/`AtomicU16` (per ES2024 `TypedArray` aligned byte offsets).
- **Non-atomic JS accesses (`TypedArray` / `DataView` on `FLAG_SHARED`):**
  - When `#[cfg(feature = "shared-memory")]` is enabled and `(ab_hdr.flags() & FLAG_SHARED) != 0`:
    - `TypedArray` integer/float element reads and writes use `Atomic{U8,I8,U16,I16,U32,I32,U64,I64}::from_ptr(...)` with `Ordering::Relaxed` (floats convert via `f32::from_bits`/`to_bits` and `f64::from_bits`/`to_bits`).
    - `DataView` unaligned multi-byte reads/writes assemble/disassemble bytes via per-byte `AtomicU8` `Ordering::Relaxed` loads/stores (zero alignment UB, zero data-race UB!).
    - On arm64 and x86-64, `Relaxed` atomic loads/stores compile directly to standard `LDR`/`STR` / `MOV` instructions.
  - Non-shared `ArrayBuffer`s keep the existing direct slice fast path unchanged.
- **`Atomics.*` accesses:**
  - Validate that the argument is an integer `TypedArray` (`Int8Array`, `Uint8Array`, `Int16Array`, `Uint16Array`, `Int32Array`, `Uint32Array`, `BigInt64Array`, `BigUint64Array` — rejecting `Float32Array`, `Float64Array`, `Uint8ClampedArray` with `TypeError` per ES2024 §25.4.2.1 `ValidateIntegerTypedArray`).
  - Note: per ES2024, `Atomics.{load, store, add, sub, and, or, xor, exchange, compareExchange}` ALSO accept non-shared integer `TypedArray`s (throwing on detached buffers), whereas `Atomics.{wait, waitAsync, notify}` require a `SharedArrayBuffer`-backed `Int32Array` or `BigInt64Array` (`TypeError` otherwise).
  - All `Atomics` RMW/load/store operations use `Ordering::SeqCst` via `Atomic{I8,U8,I16,U16,I32,U32,I64,U64}::from_ptr` on the validated in-bounds aligned slot.
  - `Atomics.isLockFree(size)`: returns `true` for `size` in `{1, 2, 4}` (and `8` on 64-bit targets where `cfg!(target_has_atomic = "64")`), `false` otherwise.

## 5. `Atomics.wait`, `Atomics.waitAsync`, and `Atomics.notify`

### 5.1 Lazy Per-Buffer Waiter Table

`SharedBacking::waiters` is a `OnceLock<Mutex<WaiterList>>`, so buffers used purely for lock-free ring buffers or staging pay **zero** waiter-table allocations.

```rust
struct WaiterList {
    entries: Vec<WaiterEntry>, // keyed by byte_offset; FIFO wakeup order per ES2024
}

enum WaiterKind {
    Sync(Arc<(Mutex<WaitState>, Condvar)>),
    Async {
        token: u64,
        wakeup: Arc<dyn SharedMemWakeup>,
        deadline: Option<Instant>,
    },
}
```

### 5.2 Blocking `Atomics.wait(ta, index, value, timeout)`

1. Validate `ta` is a `SharedArrayBuffer`-backed `Int32Array` or `BigInt64Array`, validate `index`, coerce `value` (`ToInt32` or `ToBigInt64`) and `timeout` (`ToNumber`, default `+Infinity`).
2. Check `policy.can_block`: if `false` (default on UI/main/turn-driven threads), immediately throw `TypeError("Atomics.wait cannot be called in this context")` per ES2024 §25.4.12.
3. Lock `backing.waiters()`, atomically load the slot with `Ordering::SeqCst`:
   - If `loaded != expected` → unlock and return `"not-equal"`.
   - If `timeout <= 0.0` → unlock and return `"timed-out"`.
   - Otherwise push a `WaiterKind::Sync` entry, unlock `waiters`, and wait on the per-waiter `Condvar` (in bounded slices if an interrupt/watchdog `Arc<AtomicBool>` is attached so runaway waits still honor realm shutdown/timeout!).
   - On wakeup (`notify`), return `"ok"`; on deadline expiry, remove entry under lock and return `"timed-out"`.

### 5.3 Non-Blocking Turn-Driven `Atomics.waitAsync(ta, index, value, timeout)`

Designed specifically for Exact3's turn-driven single-threaded host model (and browsers):

1. Works even when `policy.can_block == false`!
2. Validate `ta`, `index`, `value`, `timeout` identically to `Atomics.wait`.
3. Under `backing.waiters()` lock, `SeqCst` load the slot:
   - If `loaded != expected` → return `{ async: false, value: "not-equal" }` synchronously (zero Promise allocation!).
   - If `timeout <= 0.0` → return `{ async: false, value: "timed-out" }` synchronously.
   - Otherwise:
     - Allocate a JS `Promise` + `(resolve, reject)` pair rooted in `Vm`'s `SharedMemHostState` table keyed by monotonic `token: u64` (bounded by `policy.max_async_waiters`, default 256, failing with `RangeError` if exceeded to prevent OOM DoS).
     - Register `WaiterKind::Async { token, wakeup, deadline }` in `backing.waiters()`.
     - If `deadline.is_some()`, also register the timer deadline with `wakeup.schedule_timeout(token, deadline)`.
     - Return `{ async: true, value: promise }`.
4. When `Atomics.notify` (from another thread or the same realm) wakes an async waiter, it pops the entry and calls `wakeup.notify_ready(token, WaitResult::Ok)` (or the host timer calls `notify_ready(token, WaitResult::TimedOut)`).
5. On the destination realm's next turn, the host calls `ibex_shared_mem::drain_wait_async(&mut vm)`, which resolves each ready `token`'s `Promise` with `"ok"` or `"timed-out"` and drains microtasks.
6. On realm drop/teardown, `SharedMemHostState::drop` cancels all pending async waiter entries (removing stale `WaiterKind::Async` nodes from their `SharedBacking`s so a dead realm never leaks entries in a long-lived worker/host buffer!).

## 6. GC, Memory Cap, Snapshots, and Capability Security

### 6.1 GC & Memory Accounting

- `Heap::shared_buffers` (feature-gated `#[cfg(feature = "shared-memory")]`) stores `SharedSlot { backing: Option<Arc<SharedBacking>>, marked: bool }`.
- Every `new SharedArrayBuffer(byteLength)` or `import_shared_buffer(&mut vm, backing)`:
  - Checks `byte_len <= policy.max_shared_bytes` and `heap.charged_bytes() + byte_len <= heap.max_heap_bytes` (triggering major GC first if needed, identically to `alloc_external_gc`).
  - Charges `byte_len` to the realm's `shared_bytes` counter (included in `Heap::charged_bytes()`).
- Major GC marks `shared_buffers[ext_id].marked = true` when visiting live `FLAG_SHARED` `ArrayBufferCell`s, and sweeps unmarked slots by dropping `Option<Arc<SharedBacking>>`, returning `ext_id` to `shared_free`, and subtracting `byte_len` from `shared_bytes`.
- **Host / worker safety:** Dropping a realm's `Arc<SharedBacking>` NEVER invalidates another realm or Rust/Swift/Kotlin thread holding its own `Arc<SharedBacking>`.

### 6.2 `IBS0` Snapshots & `RealmTemplate`

- `crates/ibex-vm/src/snapshot.rs`:
  - `save_snapshot` checks for any reachable `ArrayBufferCell` with `FLAG_SHARED` and rejects with `VmError::Verify("cannot save IBS0 snapshot containing live SharedArrayBuffer")` (same fail-closed boundary as `HostCap`).
  - `verify_snapshot` likewise rejects any `ArrayBufferCell` bearing `FLAG_SHARED`.
- Therefore `RealmTemplate` pre-warmed snapshots remain 100% pure, deterministic, and relocatable; hosts import `SharedBacking`s into a session *after* `RealmTemplate` restore (matching `LLP 0011` native module binding).

### 6.3 Security & Spectre Mitigation Posture

- **Explicit OCap grant:** Untrusted realms have no access to `SharedArrayBuffer` or `Atomics` — neither global exists unless `ibex_shared_mem::install` is called for that realm.
- **No cross-realm smuggling:** `structuredClone` only clones a `SharedArrayBuffer` (by `Arc::clone`) if the target realm also has `SharedMemHostState` installed; otherwise it throws a `DataCloneError` `DOMException` / `TypeError`.
- **Spectre timing consideration:** When granting `SharedMemoryCap` to partially trusted code, hosts should enforce `exact3`'s cross-origin / package isolation boundary and coarse `performance.now()` / `Date.now()` resolution (already controlled per-realm via `Vm::host_env.clock`, `LLP 0005.005`), rather than relying on global runtime heuristics.
- **Fuel & watchdog containment:** `Atomics.wait` on blocking worker realms polls an interrupt flag and charges fuel before/after wait so a misbehaving worker cannot wedge teardown.

## 7. Host & Cross-Language Seam API (`ibex-seam` / `LLP 0011`)

```rust
pub struct SharedMemPolicy {
    /// Whether `Atomics.wait` may block the OS thread (default: `false`).
    pub can_block: bool,
    /// Per-realm cap on total shared buffer bytes (default: 8 MiB).
    pub max_shared_bytes: usize,
    /// Maximum concurrent pending `Atomics.waitAsync` promises (default: 256).
    pub max_async_waiters: usize,
    /// Optional wakeup sink for `Atomics.waitAsync` (required to resolve async waits across turns).
    pub wakeup: Option<Arc<dyn SharedMemWakeup>>,
    /// Optional cooperative shutdown/watchdog flag checked by blocking `Atomics.wait`.
    pub interrupt: Option<Arc<AtomicBool>>,
}

pub trait SharedMemWakeup: Send + Sync {
    fn notify_ready(&self, token: u64, result: WaitResult);
    fn schedule_timeout(&self, token: u64, deadline: Instant);
}

// Install `SharedArrayBuffer` and `Atomics` onto an opted-in realm:
pub fn install(vm: &mut Vm, policy: SharedMemPolicy) -> Result<(), VmError>;

// Zero-copy Rust <-> JS sharing:
pub fn alloc_shared_backing(byte_len: usize) -> Result<Arc<SharedBacking>, OutOfMemory>;
pub fn import_shared_buffer(vm: &mut Vm, backing: Arc<SharedBacking>) -> Result<Value, VmError>;
pub fn export_shared_buffer(vm: &Vm, val: Value) -> Option<Arc<SharedBacking>>;

// Turn-driven async waiter resolution:
pub fn drain_wait_async(vm: &mut Vm) -> Result<usize, VmError>;
```

For `LLP 0011` (Swift 6 / Kotlin native modules), `SharedBacking` can optionally be exposed as a 5th `LLP 0007` opaque attachment (`IbexSharedBuffer` with atomic `load`/`store`/`notify` C-ABI helpers), enabling lock-free audio DSP / GPU command ring buffers between JS workers and Swift/Kotlin native code with zero copies and zero Rust glue.

## 8. Test262 & Verification Plan

When implemented, verification requires:

1. **Zero-cost gate (default build):**
   - `cargo build --release -p ibex-cli` (default features, NO `shared-memory`): `nm` verifies **0** `ibex_shared_mem` / `SharedBacking` / `Atomics` symbols and **≤ 0 bytes** stripped binary growth.
   - Non-shared `TypedArray` microbenchmarks show **0% regression** with `shared-memory` disabled and `< 2%` delta with `shared-memory` enabled.
2. **Test262 compliance (`--features shared-memory`):**
   - Run upstream `tc39/test262` `built-ins/SharedArrayBuffer` (216 tests), `built-ins/Atomics` (274 tests), and `Atomics.waitAsync` (101 tests) — target **≥ 95%** pass rate across single-agent tests and multi-thread `Condvar`/`waitAsync` integration tests.
3. **Concurrency, sanitizer, and GC stress:**
   - Multi-thread stress tests (4 Rust/JS threads hammering `Atomics.add`/`compareExchange`/`wait`/`notify` on a shared ring buffer) under `IBEX_GC_STRESS=1` and ThreadSanitizer (`-Z sanitizer=thread`) confirming **0 data races** and **0 use-after-free** across realm teardown and GC cycles.
   - `IBS0` snapshot test proving `save_snapshot` rejects live `SharedArrayBuffer`s with `VmError::Verify`.
   - Memory-cap test proving a realm cannot allocate or import `SharedArrayBuffer`s exceeding `max_shared_bytes` or `max_heap_bytes`.

## 9. Phased Rollout

- **Phase 1 (Heap & VM hooks + `SharedArrayBuffer` + `Atomics` RMW):** `FLAG_SHARED`, `SharedBacking` (`Box<[AtomicU64]>`), `Heap::shared_buffers` GC sweep, `Relaxed` atomic `TypedArray`/`DataView` paths, `IBS0` rejection, `SharedArrayBuffer` constructor/prototype, and all `Atomics.{load, store, add, sub, and, or, xor, exchange, compareExchange, isLockFree}`.
- **Phase 2 (`wait`, `notify`, `waitAsync`):** Lazy `WaiterList`, `can_block` enforcement, blocking `Condvar` wait with interrupt polling, turn-driven `Atomics.waitAsync` + `drain_wait_async`, and `structuredClone` cross-realm sharing.
- **Phase 3 (`exact3` & `LLP 0011` integration):** Optional `SharedMemoryCap` grant in `exact-js-ibex3-session` (denied in replay mode), `NativeInbox` `SharedMemWakeup` wiring, and optional `IbexSharedBuffer` C-ABI attachment for Swift 6 / Kotlin workers.
