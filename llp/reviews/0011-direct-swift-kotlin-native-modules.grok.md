I'll review the RFC against the existing seam, handle, and related LLP documents, and only flag issues that would break the design.The RFC is loaded. Next I’ll check the seam, handle, and capability rules it depends on.The proposal builds a second native-module runtime beside the one Exact3 already has. The JS gap is a single capability into that door, not a new ABI.

## 1. The door already owns admission; a Swift-passed `CallContext` cannot

LLP 1172.008 and `modules/door` already generate the Swift 6 / Kotlin / Rust surface from one Contract schema, and `ModuleDoor::admit_call` mints the immutable `CallContext` only after declared-support, grant, argument, activation, and globally ordered lease checks. Platform code runs after that. `CallbackAuthority` is `(session, generation, owner, request, lease)`.

This RFC assumes the generated trampoline passes `CallContext` across the C-ABI and the door checks happen on the far side. That context is also the wrong value: it drops `owner`, `parent_lease`, `presentation_id`, and `cancelToken`, which are what `SyncMainCallRefused`, the four-way reentrancy rule, and stale-callback rejection use. Native code that can fill those fields can forge `origin`, `user_activation`, and `foreground`.

Put one generic `HostCap` on the session side of `exact:mod/<package>`. It calls `admit_call`, then the existing generated stub. Swift and Kotlin only receive a door-minted context. They never construct one.

## 2. The sync inline ABI violates the threading rule and the moving heap

`admit_call` returns `SyncMainCallRefused` when the owner thread makes a synchronous call to a `Main`-affinity operation. UI work is `later` on main. Everything else runs on the module executor. A synchronous body on the JS/session thread either deadlocks against main or touches UIKit / Android UI off the main actor, which Swift 6 rejects.

`BorrowedUtf8` is also not a representation this VM has. Heap strings are one-byte or UTF-16 inside the evacuating cage (`string_parts` in `crates/ibex-vm/src/string.rs`). `HostRoot` relocates a `Value`; it does not freeze a byte address across a reentrant callback. LLP 0007 forbids raw pointers into that cage. The 15–30 ns scalar path is not available for the values it claims to borrow.

Make every JS-visible operation async through the door. Copy or transcode into an owned buffer, or pass `SharedBytes` / `OpaqueHandle`. Keep no cage pointer live across the foreign call.

## 3. Dynamic registration cannot live in the snapshotted heap, and the journal shape is wrong

`capture_realm_template` and `save_snapshot` reject live `HostCap`s, live `HostRoot`s, pending microtasks, and a non-empty `AbortHookTable` (`is_empty` includes `live_resources`). Prelude caps are inert placeholders rebound on reset. An `IbexModuleDesc` installed into the realm before lockdown or template capture fails that capture. One installed into the post-restore heap and then snapshotted fails `IBS0` for the same reason.

`DeliveryJournal` records one host completion per `(turn_id, op_id)`. LLP 1172.008 streams are `latest-value`, `lossless`, or `loss-tolerant`, and view commands are `once`, `replay-safe`, or `coalesce-latest`. A `NativeInbound` queue that journals every `ibex_emit_event` and replays it as a `HostPromise` settlement will re-fire one-shot device work and drop or reorder sensor streams.

Install nothing native into the template image. Bind prelude `HostCap` slots to the door after restore. Keep handles, leases, and in-flight calls in the door session. Fail `save_snapshot` / `capture_realm_template` through the existing `live_resources` and `HostRoot` checks. Replay door trace and stream policy, not a second inbound queue.

## 4. Sweep-time finalizers make teardown nondeterministic

LLP 0005.005 clears `WeakRef`s only at the between-turn `clear_weak_refs()` checkpoint. Allocation GC, including `IBEX_GC_STRESS=1`, treats weak targets as strong so snapshots and AOT stay bit-identical. LLP 0007's handle rule is explicit `.close()` or turn-end release, with GC only as a leak backstop. `FinalizationRegistry` stays deferred.

A finalizer queue filled during major sweep runs `on_destroy` at different times under stress than under normal allocation. That closes cameras and databases mid-turn, changes later results, and makes snapshot eligibility depend on the collector. `AbortHookTable::fire` calling Swift `on_cancel` synchronously has the same reentry problem on the abort path.

Destroy on `dispose`, on session generation bump, and on door teardown. Discover unreachable wrappers only inside the existing `clear_weak_refs` checkpoint, and enqueue the native release onto the session thread. Do not add a sweep callback or a `FinalizationRegistry`.

## 5. An untyped object wire and a runtime DSL are a second data and capability model

LLP 0007 allows four cross-language values: `SharedBytes`, `TypedSlab`, `FrameBuffer`, `OpaqueHandle`. LLP 1172.008 requires one schema, build failure when a binding is missing, and no process-global module singletons. `IbexWire`'s `Object` / `Array` TLV is an untyped dictionary with a 16 MiB budget, which is the `[String: Any]` path that schema codegen was built to remove. Mode 2 registers that dictionary under a name chosen in Swift or Kotlin at process start, so `exact:mod/<name>` is no longer a compile-time grant. `RULES.md` also forbids doing at runtime what the build can emit.

Keep a single schema-generated record layout, with bytes and handles as attachments. Ship Mode 1 only, as the existing `exact-module-schema` output. Leave the Expo-style DSL out.

## Section 7

1. **Single flat convention (B), confidence 86.** One owned record layout for sync and async, shared with the journal. The layout is the schema's typed record plus `SharedBytes` / `OpaqueHandle` attachments. A scalar fast path does not pay for itself once main-affinity calls are refused and strings are transcoded.

2. **Schema codegen only, confidence 93.** Mode 2 fights the door, Swift 6, link-time reachability, and capability grants. Do not build a second TS-to-Swift codegen; extend `exact-module-schema`.

3. **Checkpoint backstop only, confidence 90.** Explicit dispose and session teardown are the lifecycle. The between-turn weak checkpoint is the only GC-driven release. A sweep queue and `FinalizationRegistry` both move destroy off the deterministic clock.

4. **One JNI entry, no per-call `DirectByteBuffer`, confidence 84.** One generic JNI method is the right Kotlin dispatcher. Small arguments go as primitive `jvalue`s. A direct buffer is only for large `SharedBytes`, recycled, after door admission, on the module executor.

5. **They conflict until registration stays outside the image, confidence 92.** `IbexModuleDesc` in the GC heap breaks `RealmTemplate` and `IBS0`. The door mints `CallContext` and `CallbackAuthority`. Live native state stays in the door and fails closed through `HostRoot` and `abort_hooks.live_resources`.
