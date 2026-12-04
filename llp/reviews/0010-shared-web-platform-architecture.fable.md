# LLP 0010 review: five fundamental issues

All findings come from reading the RFC and the listed sources; nothing was executed.

## 1. `#private` on brand WeakMaps is O(live instances) per access

**Issue.** Every `#field` access lowers to `PrivateBrandGet(wm, obj)`, which calls `map_get` (`class.rs:910`, `modules_rt.rs:575`). `hash_collection_key` returns `None` for object keys, and weak `map_set` never inserts into the hash index, so every lookup is a linear scan of the entries array (`collection_hash.rs:33`, `collections.rs:271,300`). `PrivateBrandInit` does two full miss-scans per construction (`modules_rt.rs:547`).

**Why fundamental.** Layer 0 item 1 fixes the GC leak but not this. After compaction, each access still scans live instances plus everything allocated since the last minor GC. Constructing K `Event`/`MessageEvent`/stream objects between GCs is O(K²). The whole Layer 2 class library, plus `is_signal_aborted` via `web_slots[0]`, sits on this path.

**Instead.** Lower privates to in-object hidden slots keyed by non-interned atoms (never returned by any string-to-atom lookup, skipped by `ownKeys` and Proxy), with a per-evaluation brand token in one slot. That gives PIC'd O(1) access and no ephemeron work, and it is already covered by template and snapshot. WeakMap compaction then stops being load-bearing and `web_slots[0]` disappears.

## 2. Rust-side handle tables keyed by IDs in the JS heap have two lifetimes

**Issue.** `Blob`/`File`/`FormData`/`Headers`/`WebSocket` state and abort hooks live in a per-VM Rust table. The JS heap holds only IDs.

**Why fundamental.**
- **No reclamation.** Nothing tells the table a JS wrapper died. Only `CapTable` has GC mark/sweep (`cap_table.rs:38`), and the RFC bypasses it, so entries leak for the session.
- **No cap accounting.** `SharedBytes` bodies are never charged to `max_heap_bytes`, so guest JS can exhaust native memory with `new Blob([...])` in a loop. LLP 0006.002 requires reserving against the cap before buffering.
- **Template/snapshot desync.** Module-warmed templates and IBS0 capture heap IDs, but the Rust table is cleared on reset and never serialized. A module-level `new Headers()`, `new Blob()` or `new AbortController()` then dangles, or aliases another object once IDs are reused. For abort, that means the wrong host operation is cancelled.
- **Related snapshot hole.** External-native `mod_id` is process registration order, persisted unvalidated in IBS0 (`builtins.rs:31`, `snapshot.rs:244`). More `install_*` entry points make cross-process misbinding likelier, and the snapshot records no profile bits.

**Instead.** Keep data in the heap: Headers and FormData entries as heap objects, Blob bytes as a GC-owned external payload. Make `ibex-web-data` borrowed-slice validators and codecs. Reserve Rust-owned state for live I/O, held through `CapTable` so capture and snapshot refuse it. Record profile bits and a stable dispatcher identity in IBS0.

## 3. Profile bits do not identify installed surfaces

**Issue.** `PROFILE_FETCH` (`manifest.rs:21`) is set by `install_fetch_headers` (Headers only), implied by `fetch-full`, and already means the `+fetch` host bridge.

**Why fundamental.**
- A `.ibc` requiring `PROFILE_FETCH` passes the load-time check on a VM with only `Headers`.
- `FETCH|STREAMS|BLOB` is satisfied without `install_fetch_types` ever running.
- Per-method conditionals break property 3 in most flag combinations: `Blob.stream()` only with streams, WebSocket `binaryType="blob"` without `blob`, and `fetch()` returning a non-`Response` in Phase 1.
- Six independent flags contradict LLP 0006.002 §1's coarse OTA-safe profiles, and the acceptance list builds four of the combinations.

**Instead.** Use a few spec-closed tiers, one bit per tier: `core`, then web-data (headers, blob, streams and fetch types together), then `+websocket`. Give host bridges their own bits. This is still 0 bytes when unused.

## 4. The zero-copy property does not hold with `Arc<[u8]>`

**Issue.** Property 1 promises zero byte copies across language boundaries on `SharedBytes { Arc<[u8]>, offset, len }`.

**Why fundamental.**
- `from_vec` goes through `Arc::from(Box<[u8]>)`, which allocates and memcpys (`slab.rs:104`).
- `Arc<[u8]>` cannot wrap `NSData`, a JNI direct buffer or mmap, so every carrier body is copied in.
- JS-visible bytes copy again because `ExternalPayload` is `Box<[u8]>` (`gc.rs:40`, `direct.rs:81`).
- The common path (`await res.arrayBuffer()`) gets worse than today: `alloc_external` can take the carrier's buffer by move (`gc.rs:462`), but the RFC adds one or two full-body copies and doubles peak memory.
- The representation would be frozen across two repos, in a crate named "web-data" that `ibex-seam` must then depend on.

**Instead.** Put an owner-erased representation (pointer, length, `Arc<dyn Owner>`) in a leaf bytes crate. Add a shared read-only/COW external-payload variant in the heap. State the claim as zero-copy when routed, one copy when JS reads or writes.

## 5. The lazy clock reset rule breaks replay

**Issue.** `time_origin` resets "whenever `set_host_clock` is called", but `HostClock::Fixed(i64)` is a value, so advancing it means replacing it.

**Why fundamental.** Through the setter, every tick re-latches the origin, so `performance.now()` stays at 0, `timeOrigin` drifts, and the monotonic clamp is lost. The documented advance path is `host_env_mut()` or the public field (`vm.rs:470,1085`), which bypasses the reset entirely and therefore leaks across tenants. The state is also not snapshotted, so `now()` goes backwards after restore.

**Instead.** Make the time origin an explicit, journaled `HostEnv` input set by the session driver. Never infer it from first observation or reset it on clock mutation. Make `host_env` private.

## Confidence

- **Issues 1 and 4:** high; confirmed in code.
- **Issues 2 and 3:** high; they follow from the RFC's own stated rules.
- **Issue 5:** medium-high; it depends on how session drivers advance the clock.

I have no fundamental objection to `web_slots` rooting, the class `[[Call]]` guard, true `argc`, or `build.rs` AOT.
