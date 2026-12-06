# Panel Review — LLP 0012 (astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -s read-only -m gpt-6-astra -c model_reasoning_effort="max"`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1, HEAD `2a7afad`; Seat 1 Neon [weight 1] unavailable due to HTTP 429 quota, proceeded short on 4 seats with user approval)

---

1. **The proposed mixed-width atomics permit Rust UB (§4.2).** Concurrent writes through overlapping `Uint8Array` and `Int32Array` views are legal JavaScript, but the proposed implementation performs overlapping atomic accesses of different sizes. Rust explicitly forbids such unsynchronized conflicting accesses—even when both are atomic. Alignment and `UnsafeCell` do not solve this. Per-byte `DataView` access creates the same problem. This defeats the central memory-safety guarantee. ([Rust atomic memory model](https://doc.rust-lang.org/std/sync/atomic/index.html#memory-model-for-atomic-accesses))

   **Instead:** Access shared storage exclusively through one atomic granularity, such as `AtomicU64`, using extraction for reads and masked CAS operations for narrower writes/RMWs. Require JS, DataView, and native helpers to use that same abstraction, and reassess the claimed access costs.

2. **The EPT does not enforce the claimed prohibition on shared-memory slices (§4.1).** At this checkout, [`resolve_slice`](/Users/ccheever/.gemini/antigravity-cli/brain/ebf047e3-88b0-40d3-a123-7958d24adb04/scratch/ibex3-0012/crates/ibex-heap/src/ept.rs:289) accepts a caller-supplied kind, while [`ept_validate_mut_kind`](/Users/ccheever/.gemini/antigravity-cli/brain/ebf047e3-88b0-40d3-a123-7958d24adb04/scratch/ibex3-0012/crates/ibex-heap/src/ept_core.rs:435) rejects only kinds `0` and `4`. Passing the proposed kind `5` would therefore allow both immutable and mutable slices over shared storage. Existing C buffer paths reject it, but proving that `5` differs from `2` and `4` does not establish the broader non-aliasing guarantee.

   **Instead:** Explicitly reject shared storage in every slice-producing resolver, expose a separate atomic-access interface, and prove that separation.

3. **Timeouts bypass the waiter-removal protocol (§5.3, §7).** A host timer directly posts `"timed-out"`, while only `Atomics.notify` removes the waiter. Consequently, an already timed-out waiter can consume a later `notify(..., 1)`, leaving the next legitimate waiter asleep. Repeated timeouts can also retain entries after their promises settle. Ignoring duplicate promise completions cannot repair this synchronization failure. ECMAScript’s timeout operation checks membership and removes the waiter within the same critical section used by notification. ([ES2024 timeout algorithm](https://tc39.es/ecma262/2024/multipage/structured-data.html#sec-enqueueatomicswaitasynctimeoutjob))

   **Instead:** Give notification, timeout, and cancellation one runtime-owned completion operation that selects the outcome and removes the waiter atomically before posting completion. The host timer should invoke that operation through an opaque registration handle; the wakeup sink should only arrange delivery.
