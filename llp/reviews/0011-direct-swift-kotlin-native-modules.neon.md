# Neon Panel Review — LLP 0011: Direct JS ↔ Swift / Kotlin Native Module Authoring

## Fundamental Issues (Most Serious First)

### 1. Moving-GC UAF and String-Representation Mismatch on `BorrowedUtf8` / Reentrant Sync Calls
- **The issue:** Section 2 proposes inline `IbexAbiValue` with `BorrowedUtf8` and `WireBuf` pointers valid across a sync C callback, claiming *"VM pins GC roots across the call; foreign code MUST NOT re-enter the VM during a sync call unless explicitly invoking an allowed reentrant callback."* Both load-bearing assumptions are false in `ibex3`:
  1. `ibex-heap` (`crates/ibex-heap/src/gc.rs`) is a **Cheney semi-space copying/evacuating collector** with **no object pinning**. Zero-copy views in `crates/ibex-seam/src/views.rs` are sound *only* because Rust's `&'a Vm` borrow checker statically forbids any allocation, mutation, or GC while a slice into `cage_base` exists. Allowing any "reentrant callback" across FFI while `BorrowedUtf8` points into `cage_base` allows GC relocation and produces a live **use-after-free** — directly violating Invariant #2 (*Zero moving-GC hazards*) and LLP 0007's single safety rule (*Never alias a moving GC heap across languages*).
  2. `ibex3` strings are **not UTF-8** in heap memory (`crates/ibex-heap/src/cell.rs`, `crates/ibex-seam/src/views.rs:58-96`): they are 1-byte Latin-1 (only valid UTF-8 after an `O(N)` `is_all_ascii` scan) or 2-byte UTF-16 (`FLAG_TWO_BYTE`). Non-ASCII strings cannot be borrowed as `BorrowedUtf8` at all and already require transcoding into an out-of-cage scratch buffer.
- **Why it is fundamental:** It breaks memory safety in the core C-ABI contract and undercuts the main performance rationale for the dual `IbexAbiValue` sync representation.
- **What to do instead:**
  - **Forbid VM re-entrancy unconditionally** during synchronous FFI calls (zero exceptions; native-to-JS callbacks are strictly async events/promises drained at `step_turn()`).
  - **Never pass raw `cage_base` pointers across C-ABI.** Copy short strings/args into an out-of-cage caller scratch buffer (`IbexWire`), and pass large immutable buffers/strings exclusively via `LLP 0007` refcounted `SharedBytes` / `TypedSlab` handles.

---

### 2. Inverted Security Trust Boundary, Unjournaled Sync Calls, and Unfenced/Unbounded Inbound Queues
- **The issue:** Sections 5–6 have three coupled security and determinism flaws:
  1. **Trust-boundary inversion (`exact-module-door`):** Section 6 passes `CallContext` across the C-ABI so generated Swift/Kotlin trampolines invoke `exact-module-door` checks. In `exact3`'s threat model (`LLP 0006.005`), capability admission, `package_policy ∩ session_grant` enforcement, `RevocationEpoch` checks, quotas, lease/contention gating, and `DeliveryJournal` record/replay are host-owned security invariants that must run **before** crossing FFI/JNI into platform code — not inside per-module generated Swift/Kotlin glue.
  2. **Replay-determinism hole on sync calls:** Section 5 journals async completions (`NativeInbound`) and events, but leaves synchronous native calls unjournaled. Any sync native call reading OS/hardware state (locale, battery, sensors, handle allocation, permissions) will diverge on `DeliveryJournal` offline replay.
  3. **Unbounded queues & cross-session token aliasing:** `ibex_emit_event` and `ibex_async_resolve` push into an unbounded `Mutex<VecDeque<NativeInbound>>` using a bare `u64` `IbexAsyncToken`. High-rate native emitters (`onFrame` at 120 Hz, BLE, audio) will OOM the host when JS is busy/backgrounded, and late background completions after `RealmTemplate` reset or `RevocationEpoch` bump can alias or resolve into a reused session unless tokens are generation-fenced.
- **Why it is fundamental:** It weakens `exact3`'s OCap and deterministic-replay guarantees and creates an immediate production DoS/UAF/cross-session-leak surface.
- **What to do instead:**
  - Execute **all** door admission, grant/quota/revocation checks, and `DeliveryJournal` record/replay on the **Rust side** (`exact-module-door` + `ibex-session`) before calling across C-ABI/JNI; pass only an already-admitted, read-only `CallContext` snapshot to Swift/Kotlin when OS APIs need host context.
  - Restrict `exact3` door-mediated native modules to **async** for OS/I/O/stateful calls (matching `LLP 0007 §2.5.4`), and require any allowed non-pure sync call to serialize its result through the same journaled wire codec.
  - Fence `IbexAsyncToken` and `ibex_emit_event` with `(session_id, session_gen, revocation_epoch)` so stale completions drop silently, increment `vm.abort_hooks.inc_live_resources()` while any async call is in flight (so snapshots fail closed), and enforce bounded per-module byte/count ring buffers with explicit backpressure/coalescing policies (e.g. drop-oldest for `onFrame`).

---

### 3. Native `SharedObject` GC Finalization Conflicts with `ibex3`'s Copying GC, `OpaqueHandleBrand`, and Deterministic `WeakRef` — and Leaks Under Cross-Language Cycles
- **The issue:** Section 4 proposes representing native classes as ES classes holding an `OpaqueHandleId` and adding a *"lightweight post-GC finalizer queue"* populated when major GC sweeps the JS wrapper. Four load-bearing assumptions fail against the current VM:
  1. **`ibex-heap` has no dead-`ObjectCell` sweep:** Major GC (`crates/ibex-heap/src/gc.rs:785-875`) evacuates live cells into to-space; unreachable `ObjectCell`s are never visited. Today's only GC-reclaimed host table (`CapTable`, `crates/ibex-vm/src/cap_table.rs:187-218`) works via side-table mark/sweep restricted to `CellKind::NativeFn` (`on_live_host_cap`).
  2. **`OpaqueHandleBrand` (`crates/ibex-seam/src/handle.rs:256-269`) is a frozen null-prototype object (`proto = NULL`), not an ES class instance.** ES class instances with prototypes should store handle state in an unforgeable `#private` atom slot (`AtomTable::alloc_private_atom`, `LLP 0010`), not reuse `OpaqueHandleBrand`'s null-proto root shape.
  3. **Allocation-triggered finalization breaks deterministic replay:** `ibex3` explicitly keeps `WeakRef` targets strongly rooted during allocation-triggered GC and clears them *only* at between-turn `vm.clear_weak_refs()` checkpoints (`LLP 0005.005`, `crates/ibex-vm/src/weakref.rs`). Enqueueing native `on_destroy` from allocation-triggered major GC reintroduces GC-timing non-determinism into native teardown (e.g., stopping hardware sensors at non-deterministic points).
  4. **Unbreakable cross-language reference cycles:** A JS listener/closure capturing a `SharedObject` wrapper while Swift/Kotlin's native object retains the emitter/observer registration forms a cycle invisible to both `ibex3`'s GC and Swift ARC / ART GC — leaking hardware handles (camera/audio/SQLite) forever and permanently pinning `live_resources > 0` (wedging snapshots).
- **Why it is fundamental:** It forces invasive changes into the core GC hot path while still leaking under the most common mobile pattern (stateful native object + event listener).
- **What to do instead:**
  - Do **not** add a new VM object-finalizer queue. Use **explicit disposal** (`dispose()` / `[Symbol.dispose]()`), per-module live-handle quotas, and `RevocationEpoch` / `account_partition_epoch` / `Vm::drop` teardown as the primary lifecycle.
  - Reuse **`WeakRef` + between-turn `vm.clear_weak_refs()`** (storing a `WeakRef` to each ES class wrapper in the host `HandleTable` and draining cleared entries right after `clear_weak_refs()`) as a zero-GC-overhead, 100%-deterministic leak backstop.
  - Enforce a **strict ownership DAG**: Swift/Kotlin `SharedObject` instances must never strongly retain JS callbacks/listeners; route events through `(module_id, handle_id, event_name)` in the session's `EventTarget` map and tear down subscriptions automatically on `dispose()`.

---

### 4. Shipping Both Mode 1 (Schema AOT Codegen) and Mode 2 (Expo-Style Runtime DSL) Breaks OCap Static Admission, `IBS0`/`RealmTemplate` Rebinding, and `RULES.md`
- **The issue:** Section 3 commits to building **both** build-time schema codegen (Mode 1) and an Expo-style runtime declarative DSL (`ModuleDefinition` / `IbexConvertible` / `userdata: *mut c_void` closures, Mode 2) behind `IbexModuleDesc`.
- **Why it is fundamental:** Mode 2 directly conflicts with three core `ibex3` + `exact3` invariants:
  1. **Static OCap admission (`LLP 0006.005`):** Exact3 verifies `.ibc` capability manifests, package-policy intersections, and `exact-module-door` policies at **compile/link time**. A Swift/Kotlin runtime DSL has no static schema at TS compile time, cannot emit `.d.ts` or `.ibc` capability manifests, and cannot feed `exact-module-door` descriptors ahead of time.
  2. **Snapshot & template rebinding (`LLP 0010`, `crates/ibex-vm/src/host.rs:373-450`, `realm_template.rs:85-93, 470-508`):** `IBS0` (`collect_snapshot_ext_natives`) and `RealmTemplate` (`prelude_caps`) require deterministic, statically named dispatcher rebinding. Runtime-registered closure `userdata` pointers and registration-order op IDs cannot be rebound safely across `IBS0` restore or pooled `RealmTemplate` resets.
  3. **Scope discipline (`rules/RULES.md` & `NOT-DOING.md`):** *"Nothing is compiled, transpiled, or generated at runtime that could be built ahead of time."* Supporting Mode 2 builds a second parallel runtime marshaling/reflection stack (`IbexConvertible`, Swift closure boxes, Kotlin DSL reflection) and doubles binary size and Swift 6 `Sendable` surface for ergonomics that Mode 1 already covers.
- **What to do instead:** Commit exclusively to **Mode 1 (Schema-First AOT Codegen)** from `exact-module-schema` / `.d.ts`, emitting static named dispatch tables (`register_named_external_native` / static `prelude_caps` compatibility) and zero-reflection `@_cdecl` / Kotlin dispatchers. Cut Mode 2's runtime DSL completely; if native-first authoring is ever needed later, implement it as a **build-time** Swift/Kotlin extractor that generates the exact same static schema at compile time.

---

### 5. Ad-Hoc Dynamic `IbexWire` Duplicates `LLP 0007` Primitives, Omits `TypedSlab`/`FrameBuffer`, and Leaves Android JNI `DirectByteBuffer` Ownership Unsolved
- **The issue:** Section 2 introduces a brand-new dynamic TLV format (`IbexWire` with `Object(u32 len + (Utf8 key, val)*)`) with attachments only for `SharedBytes` and `OpaqueHandle`, and specifies Android JNI passing `(op_id, wire_bytes, handles[], byte_buffers[])` via `DirectByteBuffer`.
  1. **Violates `LLP 0007` consolidation & seam law:** `LLP 0007` (`ibex-seam`, already implemented and benchmarked on M5 Pro, Pixel 5, and Note 9) established four universal primitives — `SharedBytes`, `TypedSlab`, `FrameBuffer`, and `OpaqueHandle` — explicitly to avoid adding a fifth format or eager `O(N)` object-array marshaling. Omitting `TypedSlab` and `PublishedFrame` as first-class native-module attachments means any module returning contact lists, SQLite query results, or 120 Hz sensor/camera frames falls back to eager `IbexWire` `Array(Object((Utf8 key, val)*))` encoding, blowing the frame/memory budget. Meanwhile, for schema-known records in Mode 1, encoding repeated UTF-8 field-name strings per call wastes CPU on both sides when positional field indices are known at codegen time.
  2. **Unsolved Android JNI `DirectByteBuffer` lifetime & overhead:** `NewDirectByteBuffer(ptr, len)` allocates a Java object with ART Cleaner/phantom-ref overhead (making it slower than `byte[]` for small calls) AND has **no JNI native destructor**. Passing `SharedBytes` as bare `byte_buffers[]` without an explicit ownership wrapper means the underlying `IbexSharedBytes` (`Arc<[u8]>`) either **leaks permanently** (never calling `ibex_bytes_release`) or **dangles (UAF)** if Rust releases it on JNI return while Kotlin retains the `ByteBuffer`.
- **Why it is fundamental:** It forks `ibex3`'s cross-language data model away from `LLP 0007` and introduces a guaranteed memory-leak or UAF bug on Android.
- **What to do instead:**
  - Make the wire protocol **schema-positional** for Mode 1 calls (no repeated UTF-8 field keys on the wire) with a small dynamic-value fallback only for explicit `unknown`/JSON-like fields, and support **all four `LLP 0007` primitives** (`SharedBytes`, `TypedSlab`, `PublishedFrame`, `OpaqueHandleId`) as first-class side-table attachments.
  - On Android JNI, pass small wire payloads (`< 4–16 KiB`) via plain `byte[]` (or a single pre-allocated reusable thread-local direct scratch buffer), and wrap every zero-copy `NewDirectByteBuffer` attachment in an explicit `AutoCloseable` Kotlin handle (`IbexBytes` / `IbexSlab` / `IbexFrame`) whose `.close()` calls `ibex_*_release` deterministically (with scoped auto-release for non-escaping sync/async call frames).

---

## Section 7 Directional Recommendations & Confidence

1. **Option C (Hybrid inline `IbexAbiValue` + `IbexWire`) vs. Option B (Always `IbexWire`):**
   - **Direction:** **Option B (Single flat positional wire buffer + `LLP 0007` attachment side-table)** as the universal ABI, with **zero raw GC-heap pointers crossing FFI**. Only add a narrow, non-borrowing, pure-scalar C-ABI fast path (`void`/`bool`/`i32`/`f64`/`OpaqueHandleId` — no `BorrowedUtf8`) later if a real Swift benchmark proves framing overhead matters.
   - **Confidence:** **82**

2. **Mode 1 (Schema Codegen) vs. Mode 2 (Expo-style Native DSL):**
   - **Direction:** **Mode 1 (Schema-First AOT Codegen) only**; cut Mode 2's runtime DSL. (If native-first ergonomics are needed later, do build-time extraction to the same static schema, never runtime DSL registration.)
   - **Confidence:** **92**

3. **GC Finalization of Native `SharedObject` Handles:**
   - **Direction:** **Reuse explicit `dispose()`/`Symbol.dispose` + `RevocationEpoch`/quotas + between-turn `WeakRef` pruning via existing `vm.clear_weak_refs()`** (with `#private` atom branding on ES classes and a strict no-native-to-JS-strong-ref ownership DAG). Do **not** add a new VM major-GC object finalizer queue.
   - **Confidence:** **88**

4. **Android JNI Architecture:**
   - **Direction:** **One generic JNI dispatcher**, using **plain `byte[]` (or a reusable thread-local scratch `DirectByteBuffer`)** for small wire payloads and reserving `NewDirectByteBuffer` **strictly for large `LLP 0007` attachments** wrapped in deterministic `AutoCloseable` handles (`IbexBytes` / `IbexSlab` / `IbexFrame`) that call `ibex_*_release`.
   - **Confidence:** **90**

5. **Door & Snapshot Coupling:**
   - **Direction:** **Yes — resolve load-bearing conflicts up front** by (a) restricting to static named registration (Mode 1) so `IBS0` named `ExternalNative` rebinding and `RealmTemplate` `prelude_caps` work deterministically, (b) enforcing all `exact-module-door` admission, grants, quotas, and `DeliveryJournal` checks in **Rust before crossing FFI/JNI**, and (c) incrementing `vm.abort_hooks.inc_live_resources()` for both live handles and in-flight async calls while fencing async tokens/events with `(session_id, session_gen, revocation_epoch)`.
   - **Confidence:** **91**
