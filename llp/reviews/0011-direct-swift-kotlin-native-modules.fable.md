**Verdict:** the mechanism is sound for async calls, but four load-bearing assumptions do not hold against the repo as built, and a fifth is a layering problem. I checked the claims against the `ibex3` code and LLPs 0000, 0006.002, 0006.005, 0007 and 0010. `exact-module-door`, `exact-module-schema` and `DeliveryJournal` are not in this repo, so anything about their internals is unverified. I did not open the existing `llp/reviews/0011-…fable.md`, to stay blind.

## Fundamental issues

### 1. Sync native calls have no replay story, and the fast path exists only for them

- **Issue:** the RFC journals async completions and events only. A sync return such as `getBatteryLevel()` or `createEngine()` is a nondeterministic host input delivered mid-turn, and on replay there is no native code to answer it.
- **Why fundamental:** LLP 0006.002 defines the journal as host-to-JS deliveries "at the exact turn boundary" and settled async-only `exact-fs` for this reason (`llp/0006.002-unified-host-io-fetch-and-fs.rfc.md:60`). LLP 0007 says app-visible APIs stay "coarse, async, and door-checked" (`llp/0007-cross-language-data-seam.rfc.md:103`). The RFC claims to preserve every invariant, and Option C's whole justification is this path.
- **Instead:** make async the default. Allow sync only for ops the schema declares, and record each result in a per-turn sync log that replay answers from. Every sync result is then serialized once anyway, which removes the case for a separate inline representation.

### 2. Runtime registration conflicts with link-time capability binding and snapshot identity

- **Issue:** Mode 2 defines a module's surface when Swift/Kotlin code runs on device, and both modes register dynamically.
- **Why fundamental:**
  - `exact:*` imports are bound per `PackageId` at link time, and the `.ibc` capability table fails closed before any bytecode runs (`llp/0006.005-capability-security-model.rfc.md:54`, `:71`). A surface that exists only after registration cannot be linked or policy-checked.
  - `rules/RULES.md:58` bans generating at runtime what could be built ahead.
  - IBS0 stores `(mod_id << 16) | op_id` in each native function cell and remaps only `mod_id` by name on restore (`crates/ibex-vm/src/host.rs:484`). If op ids follow registration order, a restored snapshot silently binds JS functions to the wrong native ops.
  - `capture_realm_template` refuses any live `HostCap` except pre-declared prelude caps (`crates/ibex-vm/src/realm_template.rs:268`), so the cap set must be fixed before capture.
- **Instead:** make the schema the only source of truth. Derive op ids from it, store `(module name, schema hash)` in the snapshot, and fail closed on mismatch.

### 3. GC finalization is specified as a primary lifecycle path, but the VM only supports it as a backstop

- **Issue:** "automatic GC reclamation" is presented alongside `dispose()` as a normal path.
- **Why fundamental:**
  - Host-table reclamation runs only at major GC (`crates/ibex-vm/src/vm.rs:380`). Native memory is not charged to `max_heap_bytes`, so a 40-byte wrapper pinning a camera session never triggers one.
  - LLP 0010's panel rejected Rust-side handle tables for this reason (`llp/0010-shared-web-platform-architecture.rfc.md:30`), and LLP 0007 says "GC finalization as leak backstop only" (`:82`).
  - `save_snapshot` runs its fail-closed check before its own major GC (`crates/ibex-vm/src/snapshot.rs:268`), so garbage wrappers make snapshot success depend on GC timing.
  - Nothing roots a handle during an in-flight async call or while events flow, so `on_destroy` can fire mid-use.
- **Instead:** make explicit disposal (`using`, turn-end scope) the contract. Add a declared external size per class that feeds GC pressure. Keep a handle rooted while it has in-flight ops or observers. Collect and drain before the snapshot check.

### 4. `IbexWire` is a keyed, self-describing format that gives up the seam's main win

- **Issue:** `Object(u32 len + (Utf8 key, val)*)` is binary JSON. It is a second record encoding beside `TypedSlab`, against LLP 0007's "no fifth primitive" criterion (`:143`).
- **Why fundamental:** the seam's measured numbers come from positional, pre-shaped materialization via `RegisteredRecordShape`. A keyed format pays per-key lookup and shape transitions on every object. It also puts validation in three decoders (Rust, generated Swift, generated Kotlin) instead of one.
- **Instead:** use one schema-directed positional encoding. `IbexModuleDesc` carries per-op type descriptors, Rust validates once, and generated readers are straight-line. An all-scalar signature degenerates to packed scalars with no tags, which is close to Option C's speed with one representation. Keep a self-describing sub-encoding only for explicitly `unknown`-typed fields.

### 5. Door enforcement and repo ownership are on the wrong side

- **Issue:** §6 has the generated Swift/Kotlin trampoline carry `CallContext` so calls reach the door. Enforcement initiated by generated foreign code sits in the module's own trust domain. Mode 2 and `install_modules` have no door at all, yet share the registry.
- **Why fundamental:** whether an op is checked would depend on how its module was authored. LLP 0000 also keeps the policy and grant layer in Exact3's host (`llp/0000-ibex3.explainer.md:31`).
- **Instead:** `ibex3` ships only the mechanism: codec, one generic dispatcher, handle lifecycle. Door checks run in Rust before the C call. Schema, codegen and the Swift/Kotlin kits live in `exact3` beside `exact-module-schema`. Do not freeze the ABI before 1.0; use a version field and fail closed.

## Section 7 directions

1. **Hybrid vs always-wire: one representation (B's direction), schema-directed rather than TLV — confidence 75.**
   - Android cannot use the inline path, so C means two paths on iOS and one on Android.
   - `BorrowedUtf8` is zero-copy only for ASCII one-byte strings (strings are Latin-1 or UTF-16, `crates/ibex-vm/src/string.rs:1`) and bends "never alias a moving GC heap" if any reentrancy is allowed.
   - The nanosecond figures are estimates; measure before adding a fast path.
2. **Schema vs DSL: Mode 1 strictly primary, Mode 2 deferred — confidence 88.** If Expo-style ergonomics are wanted later, build a compile-time extractor (Swift macro, KSP) that emits the same schema, not a runtime registration path.
3. **GC finalization: deferred drain between turns is the right mechanism, but insufficient as specified — confidence 80.**
   - Do not use `WeakRef`/`FinalizationRegistry`: the latter is not implemented, and `WeakRef` targets are strong outside the explicit `clear_weak_refs()` checkpoint (`crates/ibex-heap/src/gc.rs:787`).
   - Reuse the existing `CapTable` major-GC sweep instead of a new VM finalizer queue; that also keeps the "0 bytes in bare `ibex-vm`" claim true.
   - Module-scoped events avoid cross-heap cycles today; per-object events would reintroduce them.
4. **Android JNI: one generic bridge, yes — confidence 80.** Avoid per-call `DirectByteBuffer`/`byte[]` and array allocation: "one transition" undercounts the JNIEnv calls needed to build and tear down arguments, and it creates ART garbage at event rates. Use a preallocated per-session direct buffer with a primitive-only upcall, and `NewDirectByteBuffer` only for `SharedBytes` attachments. Confidence that this is necessary rather than merely better is 65, pending a Pixel 5 measurement.
5. **Door and snapshot coupling: yes, there are load-bearing conflicts — confidence 85.** They are op-id stability across IBS0, prelude-cap declaration before template capture, the check-before-GC ordering, and the door enforcement side. Static, schema-hashed registration fixed before capture resolves the first two.
