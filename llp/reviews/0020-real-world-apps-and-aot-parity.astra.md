# LLP 0020 Blind Review — Astra (Seat 3, weight 3)

- **Date:** 2026-12-06
- **Command:** `codex exec -s read-only -m gpt-6-astra -c model_reasoning_effort=max`
- **Reviewed:** `llp/0020-real-world-apps-and-aot-parity.research.md` + `llp/0020.000`–`0020.004`

---

1. **0020.003: the append guard does not establish permission to write the resolved buffer.**  
   The [proposed guard]( /Users/ccheever/projects/ibex3/llp/0020.003-zero-ffi-c-string-append-and-int-concat.rfc.md:32) checks the watermark using `a_ext_id`, but obtains the destination independently from `a_ept_handle`. Those need not identify the same allocation. Moreover, [`ept_resolve`]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch_abi.h:670) accepts arena handles, including [borrowed `*const u8` storage]( /Users/ccheever/projects/ibex3/crates/ibex-heap/src/ept.rs:163). A forged cage header can clear `FLAG_HOST_ARENA`, supply an unrelated matching watermark, and make `memcpy` write into borrowed host memory. That violates the explicitly supported [arbitrary-cage-bytes threat model]( /Users/ccheever/projects/ibex3/llp/0015-end-to-end-formal-verification.rfc.md:66).

   **Instead:** introduce an owned-string write resolver. Reject arena handles, validate generation/kind, and derive both destination and watermark from the same validated slot. Preserve the existing [`try_append_external_tail` invariant]( /Users/ccheever/projects/ibex3/crates/ibex-heap/src/gc.rs:505), which obtains ownership, capacity, watermark, and destination from one `ExternalPayload`.

2. **0020.000: separating minor GC from `proto_epoch` removes an existing cache-publication safety condition.**  
   [The proposal]( /Users/ccheever/projects/ibex3/llp/0020.000-unified-gc-resilient-property-and-length-caches.rfc.md:35) clears by-value caches during minor GC but leaves `proto_epoch` unchanged. However, [`ibex_slow_put_by_val`]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/slow.rs:775) saves `key_ptr` before the property write and publishes it afterward if that epoch is unchanged. The write can [allocate while boxing a number]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/object.rs:243), moving the key. Clearing the cache during collection does not prevent the returning slow path from repopulating it with the stale pointer. The proposed content comparison subsequently dereferences that pointer.

   **Instead:** retain separate structural and relocation generations. Reject cache publication across any intervening collection, or root the key and reacquire its current pointer before publication. Audit all existing uses of `proto_epoch` as evidence that no GC occurred before removing minor-GC bumps.

3. **0020.004: the proposed “non-reentrant leaf” boundary excludes operations that await and resolution must perform.**  
   [`AsyncResolve` and `AsyncAwait`]( /Users/ccheever/projects/ibex3/llp/0020.004-native-async-await-and-packed-array-map.rfc.md:41) cannot generally be leaf builtins: [`resolve_promise`]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/promise.rs:189) reads `.then`, and [getters invoke JavaScript]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/descriptor.rs:99). The proposed native-Promise shortcut also skips the observable `.constructor` lookup and equality test already implemented by [`PromiseResolve`]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/promise_es2024.rs:169). An own throwing constructor getter, or a Promise subclass, therefore defeats the stated guard even with pristine `Promise.prototype.then`.

   This matters structurally: [nested Rust calls disable resumable pausing]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/vm.rs:1343), use [bounded overdraw]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/fuel.rs:246), and [native microtask exhaustion becomes `BudgetExceeded`]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/promise.rs:483). Calling `vm.call_value` does not establish the claimed resumability, including for packed `map`.

   **Instead:** retain VM-managed driver/reaction frames; make only allocation, settlement, and proven-safe attachment leaf operations. Specify resumable continuations for observable constructor/then lookups and user calls, preserving PromiseResolve semantics. Cut the native-driver alternative until that continuation design exists.

4. **0020.002: the “preserved incoming-arg region” does not exist.**  
   [`GetFrameArg`]( /Users/ccheever/projects/ibex3/llp/0020.002-class-fields-constructor-slack-forin-and-arguments.rfc.md:51) assumes `fp->regs[idx]` retains incoming arguments whenever named parameters are unmodified. But [local allocation starts at `num_params`]( /Users/ccheever/projects/ibex3/crates/ibex-compile/src/lower.rs:139), overlapping extra arguments. The existing compiler explicitly [captures arguments before local/spill initialization overwrites them]( /Users/ccheever/projects/ibex3/crates/ibex-compile/src/spill.rs:339). Ordinary temporaries therefore invalidate the optimization without any parameter assignment—the extra-argument workload motivating this section is precisely the vulnerable case.

   **Instead:** initially scalarize `.length` and retain the existing captured argument array for indexed reads, eliminating `TagArgumentsObj` only where property semantics permit. Removing that capture requires a separately preserved, GC-traced argument area and corresponding interpreter/AOT frame support.

5. **0020.001: moving helpers into the runtime makes the existing budget measurement omit their cost.**  
   [Section 2.1]( /Users/ccheever/projects/ibex3/llp/0020.001-compact-two-tier-aot-and-density-packing.rfc.md:25) moves previously charged generated helpers into `libibex_aot_rt.a`. But [`measure_aot_object_text`]( /Users/ccheever/projects/ibex3/crates/ibex-aot/src/select.rs:505) measures only the generated object; the runtime archive is [linked afterward]( /Users/ccheever/projects/ibex3/crates/ibex-aot/src/lib.rs:448). Even the [final packing remeasurement]( /Users/ccheever/projects/ibex3/crates/ibex-aot/src/select.rs:969) cannot see those helpers. Consequently, “within 128 KiB” can mean moving executable bytes outside the accounting boundary rather than meeting the established [absolute added-text constraint]( /Users/ccheever/projects/ibex3/llp/0005.006-selective-aot-and-code-verification.rfc.md:26).

   **Instead:** count incremental linked executable text against a defined interpreter-only baseline, charging newly retained shared helpers once. Preserve exact remeasurement after selection because changing the selected set changes generated calls/helpers. Sharing helpers remains sensible; treating their bytes as free does not.

| RFC | Verdict |
|---|---|
| 0020.000 | **REVISE** — separate relocation safety from prototype invalidation |
| 0020.001 | **REVISE** — include runtime helpers in added-text accounting |
| 0020.002 | **REVISE** — redesign or narrow argument scalarization |
| 0020.003 | **REVISE** — establish owned-buffer write authority |
| 0020.004 | **REVISE** — specify semantic and resumable continuation boundaries |
tokens used
311,153
1. **0020.003: the append guard does not establish permission to write the resolved buffer.**  
   The [proposed guard]( /Users/ccheever/projects/ibex3/llp/0020.003-zero-ffi-c-string-append-and-int-concat.rfc.md:32) checks the watermark using `a_ext_id`, but obtains the destination independently from `a_ept_handle`. Those need not identify the same allocation. Moreover, [`ept_resolve`]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch_abi.h:670) accepts arena handles, including [borrowed `*const u8` storage]( /Users/ccheever/projects/ibex3/crates/ibex-heap/src/ept.rs:163). A forged cage header can clear `FLAG_HOST_ARENA`, supply an unrelated matching watermark, and make `memcpy` write into borrowed host memory. That violates the explicitly supported [arbitrary-cage-bytes threat model]( /Users/ccheever/projects/ibex3/llp/0015-end-to-end-formal-verification.rfc.md:66).

   **Instead:** introduce an owned-string write resolver. Reject arena handles, validate generation/kind, and derive both destination and watermark from the same validated slot. Preserve the existing [`try_append_external_tail` invariant]( /Users/ccheever/projects/ibex3/crates/ibex-heap/src/gc.rs:505), which obtains ownership, capacity, watermark, and destination from one `ExternalPayload`.

2. **0020.000: separating minor GC from `proto_epoch` removes an existing cache-publication safety condition.**  
   [The proposal]( /Users/ccheever/projects/ibex3/llp/0020.000-unified-gc-resilient-property-and-length-caches.rfc.md:35) clears by-value caches during minor GC but leaves `proto_epoch` unchanged. However, [`ibex_slow_put_by_val`]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/slow.rs:775) saves `key_ptr` before the property write and publishes it afterward if that epoch is unchanged. The write can [allocate while boxing a number]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/object.rs:243), moving the key. Clearing the cache during collection does not prevent the returning slow path from repopulating it with the stale pointer. The proposed content comparison subsequently dereferences that pointer.

   **Instead:** retain separate structural and relocation generations. Reject cache publication across any intervening collection, or root the key and reacquire its current pointer before publication. Audit all existing uses of `proto_epoch` as evidence that no GC occurred before removing minor-GC bumps.

3. **0020.004: the proposed “non-reentrant leaf” boundary excludes operations that await and resolution must perform.**  
   [`AsyncResolve` and `AsyncAwait`]( /Users/ccheever/projects/ibex3/llp/0020.004-native-async-await-and-packed-array-map.rfc.md:41) cannot generally be leaf builtins: [`resolve_promise`]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/promise.rs:189) reads `.then`, and [getters invoke JavaScript]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/descriptor.rs:99). The proposed native-Promise shortcut also skips the observable `.constructor` lookup and equality test already implemented by [`PromiseResolve`]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/promise_es2024.rs:169). An own throwing constructor getter, or a Promise subclass, therefore defeats the stated guard even with pristine `Promise.prototype.then`.

   This matters structurally: [nested Rust calls disable resumable pausing]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/vm.rs:1343), use [bounded overdraw]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/fuel.rs:246), and [native microtask exhaustion becomes `BudgetExceeded`]( /Users/ccheever/projects/ibex3/crates/ibex-vm/src/promise.rs:483). Calling `vm.call_value` does not establish the claimed resumability, including for packed `map`.

   **Instead:** retain VM-managed driver/reaction frames; make only allocation, settlement, and proven-safe attachment leaf operations. Specify resumable continuations for observable constructor/then lookups and user calls, preserving PromiseResolve semantics. Cut the native-driver alternative until that continuation design exists.

4. **0020.002: the “preserved incoming-arg region” does not exist.**  
   [`GetFrameArg`]( /Users/ccheever/projects/ibex3/llp/0020.002-class-fields-constructor-slack-forin-and-arguments.rfc.md:51) assumes `fp->regs[idx]` retains incoming arguments whenever named parameters are unmodified. But [local allocation starts at `num_params`]( /Users/ccheever/projects/ibex3/crates/ibex-compile/src/lower.rs:139), overlapping extra arguments. The existing compiler explicitly [captures arguments before local/spill initialization overwrites them]( /Users/ccheever/projects/ibex3/crates/ibex-compile/src/spill.rs:339). Ordinary temporaries therefore invalidate the optimization without any parameter assignment—the extra-argument workload motivating this section is precisely the vulnerable case.

   **Instead:** initially scalarize `.length` and retain the existing captured argument array for indexed reads, eliminating `TagArgumentsObj` only where property semantics permit. Removing that capture requires a separately preserved, GC-traced argument area and corresponding interpreter/AOT frame support.

5. **0020.001: moving helpers into the runtime makes the existing budget measurement omit their cost.**  
   [Section 2.1]( /Users/ccheever/projects/ibex3/llp/0020.001-compact-two-tier-aot-and-density-packing.rfc.md:25) moves previously charged generated helpers into `libibex_aot_rt.a`. But [`measure_aot_object_text`]( /Users/ccheever/projects/ibex3/crates/ibex-aot/src/select.rs:505) measures only the generated object; the runtime archive is [linked afterward]( /Users/ccheever/projects/ibex3/crates/ibex-aot/src/lib.rs:448). Even the [final packing remeasurement]( /Users/ccheever/projects/ibex3/crates/ibex-aot/src/select.rs:969) cannot see those helpers. Consequently, “within 128 KiB” can mean moving executable bytes outside the accounting boundary rather than meeting the established [absolute added-text constraint]( /Users/ccheever/projects/ibex3/llp/0005.006-selective-aot-and-code-verification.rfc.md:26).

   **Instead:** count incremental linked executable text against a defined interpreter-only baseline, charging newly retained shared helpers once. Preserve exact remeasurement after selection because changing the selected set changes generated calls/helpers. Sharing helpers remains sensible; treating their bytes as free does not.

| RFC | Verdict |
|---|---|
| 0020.000 | **REVISE** — separate relocation safety from prototype invalidation |
| 0020.001 | **REVISE** — include runtime helpers in added-text accounting |
| 0020.002 | **REVISE** — redesign or narrow argument scalarization |
| 0020.003 | **REVISE** — establish owned-buffer write authority |
| 0020.004 | **REVISE** — specify semantic and resumable continuation boundaries |
