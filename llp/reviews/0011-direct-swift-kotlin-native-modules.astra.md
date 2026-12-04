## Fundamental issues, most serious first

1. **Authorize each invocation at the Exact3 door (§§3, 6).** A caller can retain `impact`, lose its grant, and then invoke the saved function. Import-time authorization has nothing to say about that later call. The RFC describes door mediation for generated trampolines but leaves the equivalent check unspecified for DSL methods. Route both through one host-owned dispatcher that checks the operation against the current grant and epoch, derives `CallContext`, and binds callbacks to door-issued `CallbackAuthority` before invoking native code.

2. **Give borrowed bytes an address and lifetime guarantee (§2).** A moving collector can relocate a rooted string during an allowed reentrant callback. On Android, Kotlin can retain a `DirectByteBuffer` after the callback returns. In both cases the foreign code can still hold an address after the backing storage has moved or been released. Use stable, caller-owned storage for synchronous wire data. Allow zero-copy attachments when the backing is immutable or ownership has been transferred, and keep an owner alive for every escaping view.

3. **Define what survives cancellation and teardown (§§4–5).** The proposed abort path drops late completions but gives the pending JS promise no specified rejection path. A worker also needs a valid `host` before the runtime can check whether its token is stale. Let the VM thread settle each call exactly once, including rejection on an accepted abort. Give producers a reference to a closable inbox that can outlive the VM, and keep the native receiver alive until admitted work releases it.

4. **An idle module can still prevent a portable snapshot (§§3–4, 6).** A realm can retain an exported function backed by Swift closure `userdata` while both the live-handle and in-flight-call counts are zero. Restoring that function requires an implementation binding and a fresh authority decision. For v1, capture templates before installing native modules, install them per restored session, and reject full snapshots with reachable native bindings or outstanding native work. Supporting those snapshots later requires stable operation identities and checked rebinding.

5. **The proposed journal boundary misses effects and attachment data (§§2, 5).** Synchronous `impact()` bypasses the inbound journal entirely. An `onFrame` delivery containing `BytesRef(0)` records an index from which replay cannot reconstruct the frame. Intercept replay before native dispatch so it can return recorded outcomes without repeating effects. Persist attachment bytes or durable content references, and give replayed handles logical identities. Operations outside that contract should fail explicitly during replay.

## Section 7 decisions

| Question | Direction | Confidence (0–100) |
|---|---|---:|
| 1. Hybrid or flat wire | **B for v1.** Use one wire convention with attachments. Add a scalar fast path if end-to-end device measurements demonstrate a material gain. | 92 |
| 2. Codegen or native DSL | **Schema-first.** Generate both platform adapters from one operation manifest. Defer the DSL until it can produce or validate that same manifest. | 95 |
| 3. GC finalization | **Drain GC notices between turns as a fallback.** Explicit disposal and session teardown own cleanup. A native subscription that roots a listener capturing its wrapper can prevent the sweep from ever discovering it. | 98 |
| 4. Android JNI | **One generic dispatcher.** Start with `byte[]` for small payloads and retained direct buffers for large attachments. Measure allocation and marshaling as part of the full call. | 90 |
| 5. Door and snapshots | **Bind modules after restore under the destination session’s grants.** Keep native bindings out of v1 snapshots and mediate every invocation through the door. | 96 |

This review uses the supplied RFC. The local sandbox failed before opening repository files, so I could not independently verify the current seam or VM implementations.