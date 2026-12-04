# LLP 0011: Direct JS ↔ Swift / Kotlin Native Module Authoring (Zero-Rust-Glue ABI & Codegen)

**Type:** RFC
**Status:** Active (Revised from unanimous 4/4 blind panel review in `llp/reviews/0011-direct-swift-kotlin-native-modules.{neon,fable,astra,grok}.md`; implemented in `crates/ibex-native-abi` & `exact-js-ibex-session`)
**Systems:** NativeABI, Seam, VM, Compiler, Host, Codegen, Runtime
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-04
**Revised:** 2026-12-04 (Incorporated unanimous 4/4 blind panel findings: replaced Option C hybrid `BorrowedUtf8` with a single versioned schema-directed positional wire format `IBW1` + all four `LLP 0007` zero-copy attachments `SharedBytes`/`TypedSlab`/`PublishedFrame`/`OpaqueHandleId` with zero raw GC-cage pointers and unconditional non-reentrancy on sync calls; cut Mode 2 runtime DSL in favor of Mode 1 schema-first AOT codegen with `(module_name, schema_hash)` fail-closed verification; moved all `exact-module-door` admission, per-call grant/epoch checks, and `DeliveryJournal` interception strictly onto the Rust side BEFORE crossing C-ABI/JNI; replaced sweep-time GC finalizers with explicit `dispose()`/`[Symbol.dispose]()` + `RevocationEpoch`/teardown + deterministic between-turn `WeakRef` backstop with `#private` hidden-atom branding and strict no-native-to-JS-strong-ref ownership DAG; added closable `Arc<NativeInbox>` outliving `Vm` with bounded ring buffers + coalescing policies and `(session_id, session_gen, revocation_epoch)` token fencing; fixed Android JNI to use plain `byte[]` / reusable scratch for small wire payloads and `AutoCloseable`-wrapped retained `DirectByteBuffer` for large `LLP 0007` attachments; and bound native modules strictly after `RealmTemplate` restore under the destination session's grants.)
**Related:** LLP 0000, LLP 0005.001, LLP 0005.005, LLP 0006.002, LLP 0006.004, LLP 0006.005, LLP 0007, LLP 0010

## 1. Summary & Goals

This RFC specifies how `ibex3` + `exact3` deliver direct **JS/TS ↔ Swift 6 (iOS/macOS)** and **JS/TS ↔ Kotlin (Android)** native module authoring **with zero per-module Rust glue, zero C++, and zero Objective-C++**, while upholding every `ibex3` and `exact3` safety, OCap, determinism, and binary-size invariant:

1. **Zero per-module Rust / C++ / Obj-C++:** Authors declare a typed schema (in `exact-module-schema` / `IbexNativeSchema`) and implement a pure **Swift 6** protocol or pure **Kotlin** interface. One versioned C-ABI (`IBEX_NATIVE_ABI_VERSION = 1`, `ibex_native_abi.h`) and one generic JNI dispatcher ship once in the runtime.
2. **Zero moving-GC hazards:** Raw `ibex-vm` `Value` / `HeapPtr32` / `cage_base` pointers **never** cross C-ABI or JNI. Synchronous native calls are unconditionally non-reentrant.
3. **One schema-directed positional binary wire (`IBW1`) + all four `LLP 0007` zero-copy attachments:** No JSON, no keyed `[String: Any]` dictionaries on the wire. Positional field encoding validated once in Rust gives straight-line generated Swift/Kotlin decoders, packed scalars for primitive signatures, and zero-copy attachments for `SharedBytes`, `TypedSlab`, `PublishedFrame`, and `OpaqueHandleId`.
4. **Host-owned OCap security & deterministic replay:** All `exact-module-door` admission, per-call `package_policy ∩ session_grant` checks, `RevocationEpoch` enforcement, quotas, and `DeliveryJournal` record/replay happen in **Rust before crossing FFI/JNI**. Foreign code receives only an already-admitted, read-only `CallContext` snapshot + `CallbackAuthority`.
5. **Strict "Only Pay For What You Use":** Lives in opt-in crate `crates/ibex-native-abi` (**0 bytes** in bare `ibex-vm` / `ibex-cli`), plus codegen integration in `exact3` (`modules/schema` + `js/ibex-session`).

---

## 2. Panel Decision Record (4-Family Blind Review — 4/4 Unanimous Convergence)

Verbatim reviews recorded in `llp/reviews/0011-direct-swift-kotlin-native-modules.{neon,fable,astra,grok}.md`:

1. **4/4 Agreed — Single Schema-Directed Positional Wire (`IBW1`) + All Four `LLP 0007` Attachments (Cut Option C `BorrowedUtf8` & Keyed TLV):**
   - `ibex-heap` is an evacuating GC with no pinning, and heap strings are Latin-1/UTF-16 (not UTF-8), so `BorrowedUtf8` is unsafe under reentrancy and requires transcoding anyway. Keyed `Object((key, val)*)` TLV forfeits `LLP 0007`'s positional pre-shaped materialization win.
   - **Resolution:** One versioned schema-directed positional wire format (`IBW1`, little-endian) + attachment side-table for `SharedBytes`, `TypedSlab`, `PublishedFrame`, and `OpaqueHandleId`, with a tagged dynamic sub-encoding strictly for explicit `Dynamic` (`unknown`) fields. Zero raw `cage_base` pointers cross FFI; sync calls forbid VM re-entrancy unconditionally.
2. **4/4 Agreed — Schema-First AOT Codegen Only (Mode 1); Cut Runtime DSL (Mode 2):**
   - Runtime DSL registration conflicts with compile-time `.ibc` capability manifests (`LLP 0006.005`), `exact-module-door` static validation, `IBS0` op-id stability, `RealmTemplate` `prelude_caps`, and `rules/RULES.md` (no runtime generation).
   - **Resolution:** Schema-first AOT codegen ONLY, keyed by `(module_name, schema_hash: u64)` with stable schema-derived `op_id`s that fail closed on hash mismatch. If Expo-style native-first ergonomics are desired later, they will be a **build-time** Swift macro / KSP extractor emitting the same static schema.
3. **4/4 Agreed — Rust-Side Door Admission, Per-Call Grants, Closable `Arc<NativeInbox>`, & Complete Journaling:**
   - Enforcing grants only at import time or inside generated foreign glue lets revoked closures bypass OCap checks and lets foreign code forge `CallContext`. Unbounded queues OOM under 120 Hz events, and bare `u64` tokens risk cross-session aliasing or UAF after `Vm` drop.
   - **Resolution:** Every call passes through Rust host admission (grant, `RevocationEpoch`, `exact-module-door`, and `DeliveryJournal` interception — including declared sync ops and attachment payloads) **before** calling C-ABI/JNI. Background workers hold a refcounted, closable `Arc<NativeInbox>` (outliving `Vm`) with `(session_id, session_gen, revocation_epoch)` token fencing, bounded ring buffers with explicit overflow policy (`DropOldest` / `CoalesceLatest` / `Reject`), and deterministic single-settlement cancellation on `AbortSignal`.
4. **4/4 Agreed — Explicit `dispose()` / Teardown + Deterministic Between-Turn `WeakRef` Backstop (No Major-GC Sweep Queue):**
   - `ibex-heap` is a copying GC without unreachable-object sweeps; allocation-triggered finalization breaks replay determinism (`IBEX_GC_STRESS=1`); and native-to-JS strong references create uncollectible cycles.
   - **Resolution:** Native class wrappers store `OpaqueHandleId` in an unforgeable `#private` hidden atom slot (`AtomTable::alloc_private_atom`). Primary lifecycle is explicit `dispose()` / `[Symbol.dispose]()`, per-class handle quotas, declared external memory pressure, and `RevocationEpoch` / `account_partition_epoch` / `Vm::drop` teardown. Active async calls and event observers root their handle. Unreachable wrappers are discovered **only** at the existing between-turn `vm.clear_weak_refs()` checkpoint (0 bytes in bare `ibex-vm`). Strict ownership DAG: native objects never strongly retain JS listeners.
5. **4/4 Agreed — Android JNI & Snapshot Hygiene:**
   - Android uses one generic JNI dispatcher passing small wire payloads via plain `byte[]` (avoiding per-call `NewDirectByteBuffer` Cleaner overhead) and wrapping large `LLP 0007` `DirectByteBuffer` attachments in deterministic `AutoCloseable` Kotlin handles (`IbexBytes` / `IbexSlab` / `IbexFrame`) that call `ibex_*_release`.
   - `RealmTemplate` is captured **before** installing native modules; native modules bind after restore under the destination session's grants; `save_snapshot` / `capture_realm_template` fail closed via `live_resources` / `HostCap` checks whenever native bindings, live handles, or in-flight calls exist.

---

## 3. Architecture & Repo Layering

### Layer A — `ibex3/crates/ibex-native-abi` (Opt-in Mechanism, 0 bytes in bare `ibex-vm`)

1. **Schema IR (`schema.rs`) & Schema Hash (`schema_hash: u64`):**
   - `NativeModuleSchema` (`package_id`, `module_name`, `abi_version = 1`, `schema_hash`, `enums`, `records`, `classes`, `ops`, `events`).
   - `NativeType`: `Unit`, `Bool`, `I32`, `I64`, `F64`, `String`, `Bytes` (`SharedBytes`), `Slab` (`TypedSlab`), `Frame` (`PublishedFrame`), `Handle(class_name)` (`OpaqueHandleId`), `Enum(name)`, `Record(name)`, `Option(Box<NativeType>)`, `Array(Box<NativeType>)`, `Dynamic` (explicit `unknown` escape hatch).
   - `OpDecl`: `op_id: u16` (deterministic from schema order), `name`, `class_id: Option<u16>`, `is_async: bool` (default `true`; `false` only for declared non-main-affinity sync ops), `affinity: Main | Pool | Sync`, `params: Vec<FieldDecl>`, `ret: NativeType`.
   - `EventDecl`: `event_id: u16`, `name`, `payload: NativeType`, `overflow: CoalesceLatest | DropOldest | Reject`, `capacity: u32`.
   - Deterministic 64-bit FNV-1a/SipHash `schema_hash()` computed over the canonical normalized schema so JS bytecode, Rust host, Swift binary, and Kotlin binary fail closed immediately on any schema skew!

2. **Schema-Directed Positional Wire Codec (`wire.rs`, `IBW1`):**
   - `WireWriter` / `WireReader` over a contiguous `Vec<u8>` + `WireAttachments` (`bytes: Vec<SharedBytes>`, `slabs: Vec<TypedSlab>`, `frames: Vec<PublishedFrame>`, `handles: Vec<OpaqueHandleId>`).
   - Positional encoding driven by `&NativeType` & `&NativeModuleSchema`:
     - `Unit`: 0 bytes; `Bool`: 1 byte (`0`/`1`); `I32`: 4B LE; `I64`: 8B LE; `F64`: 8B LE; `String`: `u32 len` + UTF-8 bytes; `Option<T>`: `u8 tag (0|1)` + `[T]`; `Array<T>`: `u32 len` + `T*`; `Record`: fields in schema order (0 field-name bytes!); `Enum`: `u16` discriminant; `Bytes`/`Slab`/`Frame`/`Handle`: `u16` attachment index (zero-copy!).
     - `Dynamic` (only when explicitly typed `Dynamic`): self-describing TLV (`0=Undefined, 1=Null, 2=False, 3=True, 4=I32, 5=F64, 6=Utf8, 7=BytesRef, 8=Array, 9=Object`).
   - Bounded decode budgets (`max_depth = 64`, `max_bytes = 16 MiB` default, `max_attachments = 256`).
   - Direct JS ↔ `IBW1` converters (`encode_js_args_to_wire`, `decode_wire_to_js`) using `ibex-vm` `RootScope` + `ibex-seam` zero-copy `SharedBytes`/`TypedSlab`/`PublishedFrame`/`OpaqueHandleId`!

3. **Versioned C-ABI (`c_abi.rs` + generated/exported `include/ibex_native_abi.h`):**
   - `IBEX_NATIVE_ABI_VERSION = 1`.
   - `IbexCallContextC` (`#[repr(C)]`, read-only snapshot minted by Rust host: `session_id`, `session_gen`, `revocation_epoch`, `request_id`, `origin`, `user_activation`, `foreground`).
   - `IbexWireSlice` (`ptr: *const u8`, `len: usize`, plus attachment arrays `bytes`, `slabs`, `frames`, `handles` with counts) & `IbexWireOut` (caller-owned or `ibex_wire_buf_alloc` output buffer + `err_code`/`err_msg`).
   - `IbexNativeVTable` (`#[repr(C)]`):
     - `abi_version: u32`, `schema_hash: u64`, `module_name_ptr/len`, `userdata: *mut c_void`
     - `invoke_sync: extern "C" fn(userdata, op_id, ctx, args_in, out_buf) -> i32`
     - `invoke_async: extern "C" fn(userdata, op_id, ctx, token, cancel_token, inbox, args_in) -> i32`
     - `cancel_async: extern "C" fn(userdata, cancel_token)`
     - `destroy_handle: extern "C" fn(userdata, class_id, handle_id, generation)`
     - `observe_event: extern "C" fn(userdata, event_id, active: u8)`
   - **Thread-Safe Closable Inbox (`inbox.rs`):**
     - `IbexNativeInbox` wraps `Arc<NativeInboxInner>` (safely outlives `Vm`!).
     - C-ABI entry points callable from ANY Swift/Kotlin thread:
       - `ibex_inbox_retain` / `ibex_inbox_release`
       - `ibex_async_resolve(inbox, token, wire_ptr, wire_len, attachments...) -> u8`
       - `ibex_async_reject(inbox, token, code_ptr, code_len, msg_ptr, msg_len) -> u8`
       - `ibex_emit_event(inbox, module_id, event_id, wire_ptr, wire_len, attachments...) -> u8`
     - Token carries `(session_id, session_gen, revocation_epoch, op_id)`. When `inbox.close()` is called on `Vm::drop` / session retirement, or when `revocation_epoch` advances, late completions drop cleanly with `0` return code and zero UAF!
     - Bounded per-event queues honor `CoalesceLatest` / `DropOldest` / `Reject` so 120 Hz streams never OOM the host.
     - Optional `wake_fn(wake_ctx)` callback notifies the host runloop (`CFRunLoopSourceSignal` / `ALooper` / condvar).

4. **Generic Android JNI Bridge (`jni_bridge.rs`, Cargo feature `jni`):**
   - Single generic JNI entry surface (zero hand-written C/C++ per Kotlin module!):
     - Small `IBW1` wire payloads cross as plain `byte[]` (zero `DirectByteBuffer` Cleaner churn).
     - Large `LLP 0007` attachments (`SharedBytes`, `TypedSlab`, `PublishedFrame`) cross via `NewDirectByteBuffer` wrapped in deterministic `AutoCloseable` Kotlin handles (`IbexBytes`, `IbexSlab`, `IbexFrame`) whose `.close()` invokes `ibex_*_release`.
     - Async Kotlin `suspend fun` results and events call back via one static JNI native method (`IbexNativeBridge.nativeResolve` / `nativeReject` / `nativeEmitEvent`) into the closable `Arc<NativeInbox>`.

5. **Multi-Target AOT Codegen (`codegen.rs` — Pure Swift 6, Pure Kotlin, TypeScript `.d.ts`):**
   - Emits from any `NativeModuleSchema`:
     - **Swift 6 (`-swift-version 6`, zero Obj-C++, zero reflection):** `public protocol <Name>Module: Sendable`, typed structs/enums, `IbexWireReader`/`IbexWireWriter` positional marshaling, `public final class <Name>SwiftAdapter` with `@_cdecl` static vtable trampolines + `Task` async dispatch + `AbortSignal` `Task.cancel()`, and zero-copy `Data(bytesNoCopy:)` / `IbexBytes` wrapper.
     - **Kotlin (zero C++, zero hand-written JNI):** `interface <Name>Module` with `suspend fun` for async ops, typed `data class`/enums, positional `IbexWireReader`/`IbexWireWriter`, `AutoCloseable` `IbexBytes`/`IbexSlab`/`IbexFrame` wrappers, `CoroutineScope` async dispatch + `Job.cancel()`, and generated `IbexKotlinDispatcher` registered into `IbexNativeRegistry`.
     - **TypeScript (`.d.ts`):** Exact module declaration (`declare module "exact:mod/<name>" { ... }`) including classes with `[Symbol.dispose]()` and typed `addListener`/`EventTarget` signatures.

6. **VM Host Runtime Binding (`runtime.rs`):**
   - Binds registered `NativeModuleSchema` + `IbexNativeVTable` into a `Vm` via `NativeModuleHost` (standalone embedders OR `exact3` `SessionCapResolver`):
     - Installs module namespace object (`exact:mod/<name>`) with `HostCap` functions, ES classes with `#private` hidden-atom `OpaqueHandleId` slots, `dispose()` / `[Symbol.dispose]()`, and `EventTarget` listener registration (`on_start_observing`/`on_stop_observing`).
     - Handles `AbortSignal` cancellation on the VM thread (rejecting the `HostPromise` once with `signal.reason`, enqueueing `Cancel(cancel_token)` to native worker, ignoring late completions).
     - Tracks live handles via `WeakRef` + drains unreachable wrappers right after `vm.clear_weak_refs()` between turns (deterministic leak backstop, 0 bytes in bare `ibex-vm`).
     - Increments `vm.abort_hooks.inc_live_resources()` while any native handle is live or any async call is in flight so `save_snapshot` / `capture_realm_template` fail closed.

### Layer B — `exact3` Integration (`js/ibex-session` + `modules/schema`)

1. **`exact-js-ibex-session` (`feature = "native-modules"`, 0 bytes when OFF):**
   - Registers native modules AFTER `RealmTemplate` restore under the session's grants (`SessionConfig` / `IbexSession::with_native_module(...)`).
   - Resolves `import { ... } from "exact:mod/<name>"` through `SessionCapResolver` gated by `package_policy ∩ session_grants` and `RevocationEpoch`.
   - Every invocation checks current grants + `RevocationEpoch` + door admission **in Rust before calling `vtable.invoke_sync` / `invoke_async`**, and intercepts `DeliveryJournal` (`DeliveryKind::NativeModule`) before dispatch (recording both sync & async outcomes + attachment bytes for 100% deterministic offline replay with a panicking/null native vtable!).
   - Drains `NativeInbox` completions, events, and between-turn `WeakRef`-reclaimed handle destructions inside `IbexSession::step_turn()`, and closes the `Arc<NativeInbox>` + destroys all live handles on `revoke_package_caps()` / session retirement.
2. **`exact-module-schema` bridge:**
   - Clean conversion from `exact_module_schema::ModuleSchema` -> `ibex_native_abi::NativeModuleSchema` so all existing Exact3 first-party & app-local module schemas generate direct Swift 6 / Kotlin / TS `ibex3` bindings automatically!

---

## 4. Verification Plan

1. **Real C-ABI End-to-End Test (compiled with `cc`!):** Compile a real C test shared/static library implementing `IbexNativeVTable` against `include/ibex_native_abi.h` (including sync calls, off-thread `pthread`/Rust-thread async calls, `AbortSignal` cancellation, `SharedBytes` zero-copy roundtrip, native class `OpaqueHandleId` `dispose()` + between-turn `WeakRef` backstop, bounded `CoalesceLatest` events, and late completion after `Vm::drop` with zero UAF!) and run under `IBEX_GC_STRESS=1`.
2. **Real JVM / JNI Test (compiled with `javac` + `java`!):** Compile the generated Kotlin/Java wire codec + dispatcher contract test against `IBW1` binary fixtures so the exact byte-level wire format is proven cross-language identical between Rust and JVM!
3. **Codegen Snapshot & Syntax Verification:** Verify generated Swift 6 (`-swift-version 6` strict `Sendable`, zero `[String: Any]`, zero Obj-C++, positional `IBW1` decoding, `@_cdecl` vtable) and Kotlin (`suspend fun`, `AutoCloseable` `IbexBytes`, zero C++) outputs, plus `schema_hash` mismatch fail-closed test.
4. **Exact3 Session Security & Replay Verification:**
   - Revoked capability closure fails in Rust BEFORE invoking native vtable (0 native calls after revocation).
   - Deterministic offline `DeliveryJournal` replay of sync calls, async calls, `SharedBytes` attachments, and events with a panicking vtable.
   - `save_snapshot` fails closed with live handle or in-flight async call, succeeds once settled/disposed.
   - Zero bytes linked into bare `ibex-vm` / `ibex-cli` (`nm target/release/ibex3`).
5. **All Blocking Gates:** `caps.mjs`, `./ref-check`, `issue.mjs check`, `clippy --all-targets --all-features -D warnings`, `IBEX_GC_STRESS=1 cargo test --workspace --all-features`, release `conformance`/`test262-core`/`real-libs`, and `exact3` feature matrix.
