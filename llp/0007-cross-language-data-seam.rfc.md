# LLP 0007: Universal Cross-Language Data Seam (`ibex3` ↔ Rust ↔ Swift ↔ Kotlin ↔ Web)

**Type:** RFC
**Status:** Active (Phases A–C implemented in `ibex-seam` & verified on Linux x86-64, Apple M5 Pro, Google Pixel 5, and Galaxy Note 9; aligned with `exact3` LLP 1208)
**Systems:** Seam, VM, Runtime, Host
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-04
**Related:** LLP 0000, LLP 0001, LLP 0006, LLP 0006.001, LLP 0006.002, LLP 0006.005, LLP 0012

## Summary

App authors should not have to design their data models, pagination, or invalidation protocols around the cost of crossing a language boundary. Today, crossing between TypeScript (`ibex3`), Rust (`exact3`), Swift (`iOS`/`macOS`), Kotlin (`Android`), and Web (`WASM`) still forces unnecessary copies whenever large tables, binary blobs, 60–120 Hz numeric buffers, or rich documents move between runtimes.

This RFC generalizes Exact3's seam law (*data a language does not read costs it nothing*, `exact3` LLP 1198.001) across **six cross-language data archetypes** — not just chat/feed lists — and reduces all of them to **four universal native-memory primitives** (`SharedBytes`, `TypedSlab`, `FrameBuffer`, and `OpaqueHandle`) governed by **one safety rule**:

> **Never alias a moving GC heap across languages.** Share only pinned immutable refcounted memory or single-writer ping-pong arenas living outside every runtime's GC, and let each language project lazy views over the same physical bytes. *(Opt-in carve-out: see [LLP 0012](./0012-opt-in-shared-memory-and-atomics.rfc.md) for explicit Cargo-feature-gated, per-realm opt-in `SharedArrayBuffer`/`Atomics` when parallel `VmPool` compute or sub-turn audio/GPU rings cannot use turn-level `FrameBuffer` handoff.)*

## 1. The Six Cross-Language Use Cases

Designing only for message lists creates brittle one-off bridges. Across Exact3 (`apps/excord`, `apps/caltrain`, `apps/notes`, `apps/forma-workload`, `game/`, and native platform hosts), cross-language data movement falls into six distinct workloads:

| # | Archetype | Concrete Examples | Access Pattern & Pain Today |
|---|---|---|---|
| 1 | **Keyed record tables & windowed feeds** | Excord messages/DMs/channels, issue trackers, feeds, SQLite query results, contacts, search results | Thousands of rows in memory or on disk; UI draws ~15 visible rows; 1 row changes while 299 stay identical. Eagerly marshaling whole arrays forces manual pagination and hand-rolled version counters. |
| 2 | **Opaque bulk byte blobs & media** | Images/thumbnails, file attachments, compressed gateway/HTTP frames (e.g. multi-MB Discord `READY` zlib), PDFs, fonts, audio clips, camera/video frames, ML weights | 10 KiB–100 MiB buffers produced by OS/native code (`URLSession`, `ImageIO`, `AVFoundation`, `CameraX`, `zlib`, `SQLite`) and routed by TS without TS ever inspecting the bytes. |
| 3 | **High-frequency numeric / SoA buffers & command streams** | `game/` physics & entity transforms, `forma/` vector/canvas draw lists, 60–120 Hz scroll/gesture/sensor telemetry, audio PCM/DSP rings, charts, WebGPU vertex/uniform buffers | Fixed-stride `f32`/`f64`/`u32`/`i16` arrays updated every frame (8.3–16.6 ms budget) or audio quantum (2.6 ms). Even a handful of JS or JNI object allocations per frame causes GC jank. |
| 4 | **Rich text, large documents & CRDT state** | `apps/notes`, code/markdown editors, Excord inline message runs, `forma` text layers, Yjs/Automerge/Loro collaborative docs, syntax-highlight spans | Keystroke-latency (<1 ms) small range edits over large text + parallel styled run arrays (`[start, len, styleId]`) consumed by CoreText / `StaticLayout` / Rust `textflow`. Re-serializing whole documents or 500 `Run` objects per edit wastes frames. |
| 5 | **Native OS & hardware streams** | Swift/Kotlin OS APIs (photo library metadata, contacts, BLE/HID/MIDI packets, clipboard/drag payloads, location, background fetch results) | Platform SDKs emit native objects or byte packets; TS filters/routes/transforms them; Rust/UI renders them. Without inbound zero-copy, data is copied OS → Rust → JS → Rust → OS. |
| 6 | **Capability-gated stateful resources** | HTTP/WS streams, DB transactions, GPU textures, canvas surfaces, crypto keys, file handles, audio nodes, native views | Non-serializable host objects that TS composes into native pipelines (`wsFrame → zlib.inflate → decode(Shape) → collection.apply`) where **zero payload bytes** should ever enter the JS heap. |

## 2. Four Universal Primitives

All six archetypes map onto four small, composable primitives owned in native memory outside every language's GC:

### 2.1 `SharedBytes` — Immutable Refcounted Byte Buffer (`Arc<[u8]>` / `mmap`)

- **For:** Archetypes 2 & 5 (media, HTTP/WS bodies, zlib payloads, files, fonts, SQLite blobs).
- **Ownership:** Immutable once published; refcounted (`Arc` / atomic retain-release); optionally `mmap`-backed for large files or byte-store blobs.
- **Per-language projection:**
  - **Rust:** `&[u8]` / `Bytes` (zero copy).
  - **TypeScript (`ibex3`):** Opaque `SharedBytes` handle (0 bytes in JS heap when merely routed) *or* lazy/read-only `Uint8Array` backed by `FLAG_EXTERNAL` (copy-on-write if mutated, or detached on turn exit via `DetachedBufferScope`). Inbound ASCII strings from `SharedBytes` use `HostArena` (`FLAG_HOST_ARENA`, copy-on-promotion only if retained past the turn).
  - **Swift (`iOS`/`macOS`):** `Data(bytesNoCopy:deallocator:)` / `CFDataCreateWithBytesNoCopy` (zero copy; deallocator releases the refcount).
  - **Kotlin (`Android`):** `NewDirectByteBuffer(ptr, len).asReadOnlyBuffer()` (1 JNI call per buffer; zero byte copies).
  - **Web (no COOP/COEP required):** Zero-copy `ArrayBuffer` transfer (`postMessage(buf, [buf])` / `MessageChannel`) between main thread, Worker 1 (app JS), and Worker 2 (WASM store), matching `exact3` LLP 1192 D1.4 & LLP 1177.023 D5. Detaching on transfer gives **identical ownership semantics** to native `DetachedBufferScope` / `publish()`.

### 2.2 `TypedSlab` — Immutable 8-Byte-Aligned Record Table + UTF-8 String Pool + Row Revisions

- **For:** Archetypes 1 & 4 (feeds, Excord windows/DMs/channels, search results, SQLite cursors, contacts, rich-text span tables).
- **Layout:** One immutable refcounted native allocation (or transferred `ArrayBuffer` / `wasmMemory.buffer` slice on Web), described by a compile-time `ContractShape` / `RegisteredRecordShape` descriptor (`ibex-seam`, `exact3` LLP 1172.026.005 §2–4, `exact3` LLP 1208) and bounded by Exact3's single `DecodeBudget` (`max_bytes = 16 MiB`, `max_depth = 64`, `exact3` LLP 1192 D1):
  - **Header (8-byte aligned):** `magic`, `version`, `schema_id`, `row_count`, `slab_id`, `row_stride` (**multiple of 8 bytes**), `rows_offset` (**8-byte aligned**), `dir_offset` (**8-byte aligned**), `string_pool_offset`, `string_pool_len`, `flags` (`ASCII_ONLY`, `STRING_OFFSETS_UTF16_CU`).
  - **Row directory (8-byte aligned):** `(row_key_hash: u64, row_rev: u64, flags: u32, reserved: u32)` per row.
  - **Fixed-stride positional row records (8-byte aligned):** Fixed-offset scalars (`f64`, `i64`, `u32`/`bool`, aligned so `Float64Array` / `Uint32Array` views work directly over `wasmMemory.buffer` or a transferred `ArrayBuffer` with **zero `DataView` per-field overhead**, and directly over `UnsafeRawPointer` on Swift / `DirectByteBuffer` on Android), plus `(offset: u32, len: u32)` string/sub-slice references into the contiguous UTF-8 string pool.
- **Dual string-offset mode (one UTF-8 byte pool serving Native + Web):**
  1. **`Utf8ByteOffsets` (`STRING_OFFSETS_UTF16_CU = 0` — Native + Web JS→Rust):** String fields store UTF-8 `(byte_offset, byte_len)` into the contiguous UTF-8 pool.
     - **Rust** reads `&str` directly with zero copy.
     - **`ibex3`** wraps `ASCII_ONLY` slices zero-copy into 1-byte `HostArena` `StringExternalCell`s and lazily transcodes only touched non-ASCII strings to `FLAG_TWO_BYTE` UTF-16.
     - **Swift** wraps UTF-8 slices zero-copy via `CFStringCreateWithBytesNoCopy(..., kCFStringEncodingUTF8, ...)` all the way to `UILabel`/CoreText.
     - **Kotlin** reads scalars from one `DirectByteBuffer` (ART lowers `getInt`/`getLong`/`getDouble` to single ARM64 `ldr` instructions — zero per-field JNI) and decodes UTF-8 lazily only for the ~15 visible rows (cached by `(slabId, offset)`).
     - **Web JS→Rust** writes UTF-8 byte `(offset, len)` using a `charCodeAt` ASCII fast-path with `TextEncoder.encodeInto` fallback on the first non-ASCII char (measured in Chrome: cut 4,096-row JS→Rust from `1.30 ms` to **`0.920 ms`** vs JSON's `2.655 ms`).
  2. **`Utf8PoolUtf16Offsets` (`STRING_OFFSETS_UTF16_CU = 1` — Web Rust→JS):** The string pool remains contiguous UTF-8 bytes, but string fields store **UTF-16 code-unit `(cu_offset, cu_len)`** pairs (fast-pathed when `s.is_ascii()` so ASCII strings pay zero UTF-16 counting). Web JS runs **one** batched `TextDecoder.decode(pool)` for the whole slab and extracts strings via `poolStr.slice(off, off + len)` with 100% Unicode/emoji correctness and zero per-string FFI (measured in Chrome on 8-field Unicode/emoji `Message`: **`0.004 ms`** for 50 rows / 5.3× faster than JSON; **`0.445 ms`** for 4,096 rows / 4.6× faster than JSON and 2.1× faster than per-field FFI).
- **Two laws enforced structurally (plus ordinary JS semantics on fallback):**
  1. **O(visible) reads:** Crossing the seam passes the `TypedSlab` handle (`len` + `slab_id`), *not* eager copies of all rows. Virtualized lists materialize only the ~15 visible rows.
  2. **O(changed) updates (automatic identity skip):** When TS rebuilds a window/list reusing cached JS row objects (or emits a delta batch), `ibex-seam` compares each row's immutable identity/revision stamp (`row_rev`) against the previous publication and **skips re-encoding and re-diffing unchanged rows** — eliminating manual per-list version counters in app code.
  3. **Ordinary `[[Get]]` / `[[Set]]` semantics on fallback (`exact3` LLP 1208):** Fast direct-slot reads apply **only** when a JS row object matches the plain `RegisteredRecordShape` (no getters, no `Proxy`, no prototype mutation). Any non-matching object falls back to ordinary ECMAScript `[[Get]]` / `[[Set]]` (invoking getters and `Proxy` traps and enforcing safe-integer bounds) so JS semantics are never silently bypassed.

### 2.3 `FrameBuffer` / `RingSlab` — Single-Writer Ping-Pong Numeric & Command Arena

- **For:** Archetypes 3 & 4 (games, Forma canvas/vector command lists, audio DSP, gesture/scroll/sensor streams, charts, WebGPU buffers, rich-text span updates).
- **Ownership:** Explicit **single-writer → immutable-reader handoff** (double-buffered or triple-buffered ping-pong, or lock-free SPSC ring for audio/sensors). Never concurrent shared-mutable JS+native writes without a handoff barrier.
- **Lifecycle:**
  1. Producer acquires writable back buffer (`Float32Array` / `Uint32Array` / `Int16Array` backed by `FLAG_EXTERNAL` in `ibex3`, benefiting directly from `ibex3`'s inline C TypedArray `GET_BY_VAL`/`PUT_BY_VAL` fast paths).
  2. Producer writes flat command opcodes or SoA numeric columns with zero allocations.
  3. Producer calls `publish(usedBytes)`: `ibex3` detaches the writer's `ArrayBuffer` view (zero data race, deterministic memory safety) and hands the read-only slice to Rust / GPU / Swift (`UnsafeBufferPointer<T>`) / Kotlin (`DirectByteBuffer.asFloatBuffer()`).
  4. When the consumer finishes the frame, the buffer returns to the pool for reuse (zero `malloc`/`mmap` churn at 120 Hz).

### 2.4 `OpaqueHandle` — Generational, Capability-Gated Native Resource Handle

- **For:** Archetype 6 (and composing Archetypes 1–5 without touching JS memory).
- **Representation:** `(id: u32, gen: u32, tag: u16, account_partition_epoch: u32)` wrapped in a frozen, brand-checked `ibex3` host object (per `LLP 0006.005` `CapTable`).
- **Safety & Web Door Parity (`exact3` LLP 1192 D1.4 & LLP 1177.023 §2):**
  - Deterministic explicit `.close()` or turn-end RAII scope, with GC finalization as leak backstop only.
  - Sign-out bumps `account_partition_epoch`, instantaneously fencing every outstanding handle across TS, Rust, Swift, Kotlin, and sibling browser tabs (matching `exact3` LLP 1172.026 §1.2 & LLP 1192 D1.1).
  - On the web, raw capabilities never leave the engine door; cross-worker handoff carries `(correlation, grant_id, account_partition_epoch)` alongside transferred `ArrayBuffer` payloads (> 64 KiB payloads stay worker-born or handle-referenced so main-thread encoding stays ≤ 2 ms per `exact3` LLP 1172.005 E7).
- **Pipeline composition win:** Enables TS orchestration with **0 payload bytes in JS**:
  ```ts
  // Example: Excord gateway READY without fflate in JS or 100ms turn slicing
  const inflated: SharedBytes = await nativeZlib.inflate(wsFrameHandle);
  const batch = await nativeDecode.discordReady(inflated, ReadyShape);
  await store.apply(batch);
  ```

## 2.5 Alignment with Exact3's Web Rust ↔ JS Seam (`exact3` LLP 1208)

Real Chrome benchmarks from `exact3` LLP 1208 (64k 8-field Slack/Discord messages across 2k channels) directly validate and constrain this design across iOS, macOS, Android, Windows, and Web:

1. **2-Worker + Transferable `ArrayBuffer` on Web (zero COOP/COEP required):**
   - Direct Main → Store Worker viewport reads (`store/collection-host/collection-worker.mjs` + `view-frame.mjs`) under heavy 1,000-msg gateway bursts (~13.3 ms JS turns) dropped scroll p99 from **13.77 ms** (1-Worker) and **13.66 ms** (2-Worker via App Worker) to **`0.115 ms`** (**120× lower tail latency**) with `crossOriginIsolated = false`.
   - **Do NOT require `SharedArrayBuffer` / COOP+COEP:** SAB (`Atomics.wait`/`waitAsync`) saved only 7–10 µs on 50-row RPCs (`14–17 µs` vs `24 µs`) and 20–40 µs on 2,000-row (~340 KB) transfers (`0.258–0.283 ms` vs `0.299 ms`), while breaking third-party embeds, OAuth popups, Safari `credentialless`, and WHATWG's `TextEncoder`/`TextDecoder` SAB restriction. Keep SAB strictly optional if an origin is already `crossOriginIsolated`.
2. **One binary layout (`TypedSlab` / `SharedBytes`) on Native and Web:** Native shares the buffer in place (`Arc<[u8]>` / `DirectByteBuffer` / `Data(bytesNoCopy:)`); Web transfers the exact same 8-byte-aligned `ArrayBuffer` over `postMessage` / `MessageChannel` or reads directly over `wasmMemory.buffer` (Chrome measured **0.004 ms** Rust→JS / **0.010 ms** JS→Rust for 50 rows; **0.445 ms** / **0.920 ms** for 4,096 rows).
3. **Detach-on-publish is the universal ownership semantics:** `ibex3` detaching a `FLAG_EXTERNAL` `ArrayBuffer` on `publish()` / turn exit behaves identically to a browser `postMessage(buf, [buf])` transfer (`byteLength === 0`), so retained-buffer bugs fail loudly and identically on native and web.
4. **Coarse, async, door-checked app APIs & narrow `js/api` (`exact3` LLP 1208):**
   - App-visible store/collection APIs remain **coarse, async, and door-checked** on both Web and Native (never exposing synchronous user-authored cross-language shared memory).
   - `exact3/js/api` stays narrow over **canonical shape-keyed byte/slab frames** (no per-field `RowSink` traits).
   - `exact_plan::Value` and `exact_collection_api::Value` remain distinct types.
   - Both native and web enforce the same `DecodeBudget` (`max_bytes = 16 MiB`, `max_depth = 64`) and keep > 64 KiB arguments off the UI/main thread (`exact3` LLP 1172.005 E7, LLP 1192 D1.4).

## 3. Architectural Boundaries & Non-Goals

To keep the system simple and avoid recreating a complex cross-language distributed GC:

1. **No raw pointers into moving GC heaps.** Neither Swift, Kotlin, nor Rust may retain pointers into `ibex3`'s nursery/old-gen cage across a turn, and `ibex3` never aliases ART/Swift managed objects directly. All long-lived cross-language sharing goes through the four primitives above.
2. **Do not bypass Exact3's Rust engine for ordinary UI trees.** In Exact3, Rust already owns layout, diffing, virtualized windows (`exact-collection`), and scene snapshots (`exact_scene::Snapshot`). `TypedSlab` and `SharedBytes` flow `ibex3 → Rust` (eliminating boundary [1]) and pass through `exact_scene::Snapshot` to Swift/Kotlin (eliminating duplicate string/media copies on boundary [2]) without duplicating UI logic in Swift/Kotlin.
3. **Standalone `ibex-ffi` stays optional and pay-for-what-you-use.** A thin C/Swift/Kotlin binding crate over the same 4 primitives can expose `ibex3` directly to native SwiftUI/UIKit or Jetpack Compose apps *outside* Exact3's layout engine with zero bytes linked into apps that don't use it.
4. **No transparent cross-language object proxies.** Passing arbitrary cyclic mutable JS graphs across FFI encourages chatty per-field crossings. If data crosses a seam, it crosses as a small scalar/answer, a `SharedBytes`, a `TypedSlab`, a `FrameBuffer`, or an `OpaqueHandle`.

## 4. Mapping Directly to Exact3 Flagship Apps

| App / Subsystem | Pain Without Universal Seam | With LLP 0007 Primitives |
|---|---|---|
| **Excord (Discord client)** | 300-row full re-marshal on every event (10–15 ms on Pixel 5), 100-DM cap workaround, 6 manual list version counters, pure-JS `fflate` on 100 ms turns, nested `Run` view bloat | `OpaqueHandle` + `SharedBytes` for native WS + `zlib` + SQLite cache; `TypedSlab` with `O(visible)` reads + `row_rev` identity skip for windows/DMs/channels; flat `Uint32Array` span slab for markdown runs |
| **Forma (design/vector tool)** | JS scene/selection edits copying vector paths and styles to Rust/GPU every pointer move | `FrameBuffer` ping-pong command/geometry arena for 120 Hz canvas drags; `TypedSlab` for layer inspector tree |
| **Exact3 Games (`game/`)** | Per-tick JS↔Rust entity/transform marshaling blowing the 8.3 ms / 16.6 ms frame budget | Double-buffered `FrameBuffer` SoA transform/input buffers; `OpaqueHandle` for textures/audio clips |
| **Notes / Collaborative Docs** | Full-document string copies on keystrokes; CRDT state trapped on one side of the seam | `SharedBytes` for persisted CRDT snapshots/updates; `TypedSlab` + integer span array for visible-paragraph styled runs |
| **Caltrain / Feeds** | Feed JSON parsed in JS then re-encoded for Rust (`exact3` LLP 1198.001 §1: 2/3 of time spent crossing!) | `SharedBytes` HTTP body → Rust `decode(body, Shape)` → `TypedSlab` / `exact-collection` with 0 unread rows in JS |

## 5. Phased Implementation Plan

1. **Phase A — `ibex-seam` `TypedSlab` + `row_rev` Identity Skip (`ibex3` + `exact3`):**
   - Add immutable `SharedBytes` (`Arc<[u8]>`) and `TypedSlab` (positional layout + string slab + `row_rev` directory) to `ibex-seam`, reusing `RegisteredRecordShape` and `HostArena`.
   - Wire `exact-js-ibex` to accept/return `TypedSlab` and `SharedBytes` handles directly without building intermediate `exact_plan::Value` trees (completing `LLP 0006.001` Phase 2 and `exact3` LLP 1198.001 D1–D3).
   - Gate on real-device Excord + Caltrain benchmarks: 300-row 1-message update crossing drops from `O(300)` to `O(1)` (`< 0.1 ms` on Pixel 5).
2. **Phase B — `FrameBuffer` Ping-Pong + `OpaqueHandle` Native Pipelines:**
   - Add `FrameBuffer` (`FLAG_EXTERNAL` TypedArray + `publish()` detach/recycle) and `OpaqueHandle` (partition-fenced `CapTable` entry) to `ibex-seam` + `ibex-session`.
   - Expose native `zlib` + byte-store (`exact-collection`) pipelines via `OpaqueHandle` + `SharedBytes` so Excord `READY` inflation and SQLite history reads never touch JS memory unless read.
   - Gate on `forma-workload` / `game/` 120 Hz frame-time budget (0 GC allocations per tick on the seam).
3. **Phase C — End-to-End Pass-Through to Swift (`ExactKit`) & Kotlin (`ExactAndroid`):**
   - Let `exact_scene::Snapshot` reference `SharedBytes` / `TypedSlab` string slices directly; bind `CFStringCreateWithBytesNoCopy` / `Data(bytesNoCopy:)` in `apple/swift` and a single per-slab `DirectByteBuffer` reader in Android.
   - Measure copy reduction and frame p99 on iPhone SE, M5 Pro, Nothing Phone 3a Pro, and Pixel 5.

## Acceptance Criteria

- All six archetypes in §1 are served without adding a fifth memory primitive or aliasing a moving GC heap.
- `TypedSlab` 1-row update in a 300-row Excord window crosses `ibex3 ↔ Rust` in `< 0.1 ms` on Pixel 5 with zero allocations for the 299 unchanged rows.
- `FrameBuffer` 60/120 Hz ping-pong swap allocates 0 bytes on both `ibex3` and Rust sides per frame and deterministically detaches the writer view (`byteLength === 0`) on `publish()`.
- `SharedBytes` pass-through (`native → ibex3 → Rust → Swift/Kotlin`) performs 0 byte copies for unread payloads, verified by pointer-identity tests on Apple and `DirectByteBuffer` address tests on Android.
- All `OpaqueHandle`s invalidate immediately on partition sign-out (`account_partition_epoch` bump) with zero dangling dereferences under ASan/Miri/GC stress.

## Implementation Status & Real-Device Measurements (2026-12-04)

Phases A–C are implemented in `crates/ibex-seam/src/{slab.rs,slab_publish.rs,frame_buffer.rs,handle.rs,ffi.rs}` + `crates/ibex-seam/include/ibex_seam.h` with O(1) single-view `ArrayBuffer` detach (`crates/ibex-vm/src/{typed_array.rs,host.rs}`) and dead-slot external-payload reuse (`crates/ibex-heap/src/gc.rs`). All 26 `ibex-seam` tests pass under `IBEX_GC_STRESS=1` and `cc -std=c11 -Wall -Wextra -Werror`.

Measured median wall time (`ms`, release builds, 8-field Unicode/emoji `Message` schema):

| Benchmark | Linux x86-64 | Apple M5 Pro | Google Pixel 5 (SD 765G) | Galaxy Note 9 (SD 845) |
|---|---:|---:|---:|---:|
| `TypedSlab` Rust→JS (50 rows / 1 viewport) | `0.0126` | `0.0105` | `0.0206` | `0.0237` |
| `TypedSlab` JS→Rust (50 rows / 1 viewport) | `0.0088` | `0.0097` | `0.0227` | `0.0255` |
| `TypedSlab` Rust→JS (4,096 rows) | `0.5516` | `0.7208` | `1.5056` | `1.5485` |
| `TypedSlab` JS→Rust (4,096 rows) | `1.5037` | `0.6145` | `2.7000` | `3.3719` |
| **Excord 300-row 1-row update (`row_rev` skip)** | **`0.0200`** | **`0.0164`** | **`0.0494`** (`< 0.1 ms`) | **`0.0563`** (`< 0.1 ms`) |
| **120 Hz `FrameBuffer` 256× `f32` ping-pong** | **`0.0039`** | **`0.0025`** | **`0.0092`** (`9.2 µs`) | **`0.0105`** (`10.5 µs`) |
| `FrameBuffer` OS allocs / 240 frames | `1` (239 recycles) | `1` (239 recycles) | `1` (239 recycles) | `1` (239 recycles) |
