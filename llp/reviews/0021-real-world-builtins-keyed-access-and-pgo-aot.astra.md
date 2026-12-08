# LLP 0021 Blind Review — Astra (Seat 3, weight 3)

- **Date:** 2026-12-06
- **Command:** `codex exec -s read-only -m gpt-6-astra -c model_reasoning_effort=max`
- **Reviewed:** `llp/0021-real-world-builtins-keyed-access-and-pgo-aot.research.md` + `llp/0021.000`–`0021.003`

I found five fundamental concerns. This was a read-only code review; I did not rerun the benchmarks.

1. **The proposed function-name fast path has insufficient guards for T1b.**  
   [0021.000:50](/Users/ccheever/projects/ibex3/llp/0021.000-symbol-int-proto-byval-and-length-closure-caches.rfc.md:50) proposes indexing `vm->funcs[fn_id]` after checking the closure’s module. But `fn_id` comes from attacker-mutable cage bytes—[cell.rs:252](/Users/ccheever/projects/ibex3/crates/ibex-heap/src/cell.rs:252)—and indexes host memory outside the cage. The existing closure-length optimization explicitly checks `fn_id < vm->num_funcs`, alongside module, auxiliary-property, and deleted-property guards: [dispatch_ic.c:454](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch_ic.c:454).

   **Instead:** follow that checked lookup pattern, using normalized, GC-traced name strings. Also guard `FLAG_FN_NAME_DELETED`: deleting `fn.name` changes a header bit without changing `props` or the synthetic shape ([descriptor.rs:1153](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/descriptor.rs:1153)). A shared synthetic shape alone cannot distinguish an implicit own name from an inherited name.

2. **The proposed RegExp fuel charge both changes accounting and targets the wrong budget location.**  
   [0021.001:49](/Users/ccheever/projects/ibex3/llp/0021.001-zero-ffi-c-object-array-reflect-and-regexp-builtins.rfc.md:49) proposes `1 + (slen >> 6)`. The live matcher charges one step for its single-atom fast path, and actual executed steps otherwise ([regexp_exec.rs:387](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/regexp_exec.rs:387)); the builtin charges that returned count ([regexp_js.rs:621](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/regexp_js.rs:621)). Thus C versus Rust fallback would consume different fuel for identical work.

   Moreover, native C fast paths run with the interpreter’s budget in a local variable; their successful return neither publishes nor reloads it ([dispatch.c:599](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch.c:599)). Subtracting from `vm->fuel_budget_left` does not reliably charge the running interpreter.

   **Instead:** preserve the matcher’s exact charging contract and explicitly pass/update the active dispatch budget. Keep bounded-fuel execution on the existing path until this is implemented. Falling back at small budgets does not establish `--step-fuel 1` parity.

3. **Copying `fast_array_map` is insufficient for the proposed callback iterators.**  
   [0021.002:48](/Users/ccheever/projects/ibex3/llp/0021.002-object-rest-spread-super-and-packed-array-iterators.rfc.md:48) lists roots for the array, output, callback, and `thisArg`, but `filter` and `find` must retain the **original element** across the callback. The callback may replace that array slot and trigger copying GC. Reloading the array cannot recover the original value. The generic implementation deliberately roots `elem` before calling JS and reloads it afterward ([array_generic.rs:865](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/array_generic.rs:865)); `reduce` similarly roots its accumulator ([array_generic.rs:960](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/array_generic.rs:960)).

   The unconditional `SV_EMPTY → continue` rule is also incorrect when an inherited indexed property exists. Existing fast `map` falls back to `elem_has`/`elem_get` for holes ([async_fast.rs:259](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/async_fast.rs:259)).

   **Instead:** retain the generic iteration/rooting contract and optimize its element retrieval. Recheck storage after every callback; resolve holes through the prototype-aware fallback unless current cleanliness is proven.

4. **Clearing `ShapeKeysCache` in `on_gc_after_alloc` does not cover every GC.**  
   The proposed untraced `sv_arr_ptr` relies on that hook for safety ([0021.001:29](/Users/ccheever/projects/ibex3/llp/0021.001-zero-ffi-c-object-array-reflect-and-regexp-builtins.rfc.md:29)). However, snapshot saving directly invokes major collection ([snapshot.rs:386](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/snapshot.rs:386)), as does explicit WeakRef clearing ([vm.rs:1040](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/vm.rs:1040)). Neither goes through `on_gc_after_alloc`. A warmed cache can therefore retain reclaimed or relocated backing storage after an `IBS0` checkpoint.

   **Instead:** choose clearing over an old-generation pool initially, but cover allocation-triggered collections, explicit collections, and realm resets. Integrate with the common ephemeral-cache invalidation path ([ic_cache.rs:96](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/ic_cache.rs:96)), plus minor-GC invalidation. “Old generation” alone does not make an untraced pointer safe across major GC.

5. **The cleanliness assumptions are not mutation-complete under `--no-lockdown`.**  
   The assertion that every prototype Symbol overwrite invalidates the epoch ([0021.000:32](/Users/ccheever/projects/ibex3/llp/0021.000-symbol-int-proto-byval-and-length-closure-caches.rfc.md:32)) does not hold across all write routes. `defineProperty` writes the slot, but an existing data property with unchanged attributes does not bump the epoch ([descriptor.rs:831](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/descriptor.rs:831)). Cached own-slot C stores likewise perform no epoch update ([dispatch_ic.c:222](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch_ic.c:222)). Adding Symbol put caches extends this bypass.

   Consequently, a warmed iterator/species guard can survive replacement of the behavior it supposedly validates. Bulk spread also needs the iterator protocol guard, including `next`; checking `Array.prototype[Symbol.iterator]` alone is insufficient. The existing guard checks both ([iter_ops.rs:609](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/iter_ops.rs:609)).

   **Instead:** retain live descriptor/value checks for species, and retain the complete iterator guard for spread. Epoch-only specialization requires invalidation across descriptor writes and every cached interpreter/AOT store, not merely additional cases in the Rust setter.

For the remaining §3 forks:

- **0021.000:** sharing the Symbol/integer table is reasonable: Symbol IDs are limited to 28 bits ([value/lib.rs:346](/Users/ccheever/projects/ibex3/crates/ibex-value/src/lib.rs:346)). Dictionary shapes are freshly allocated ([shape.rs:753](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/shape.rs:753)); additions append slots ([object.rs:411](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/object.rs:411)), so existing own-slot hits need not invalidate on ordinary additions.
- **0021.001:** prefer clearing the keys cache and live species checks; the proposed RegExp fuel formula is incompatible, as above.
- **0021.002:** one unconditional container remembrance is sufficient for a bulk store: minor GC scans remembered containers ([gc.rs:678](/Users/ccheever/projects/ibex3/crates/ibex-heap/src/gc.rs:678)). Keep `CallSuper` in Rust initially; its ordinary form already borrows the argument slice ([modules_rt.rs:887](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/modules_rt.rs:887)).
- **0021.003:** no fundamental objection to the direct C seam. `enter_c_dispatch` only refreshes the VM back-pointer ([aux_budget.rs:174](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/aux_budget.rs:174)); preserve unconditional `entry_fp` restoration, including budget returns ([aot_rt.rs:413](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/aot_rt.rs:413)). I would measure hot-loop promotion to the existing Full tier before adding another tier. Callee bonuses should follow observed hot edges and measured text cost; static call-site counts do not establish boundary frequency.
tokens used
227,678
I found five fundamental concerns. This was a read-only code review; I did not rerun the benchmarks.

1. **The proposed function-name fast path has insufficient guards for T1b.**  
   [0021.000:50](/Users/ccheever/projects/ibex3/llp/0021.000-symbol-int-proto-byval-and-length-closure-caches.rfc.md:50) proposes indexing `vm->funcs[fn_id]` after checking the closure’s module. But `fn_id` comes from attacker-mutable cage bytes—[cell.rs:252](/Users/ccheever/projects/ibex3/crates/ibex-heap/src/cell.rs:252)—and indexes host memory outside the cage. The existing closure-length optimization explicitly checks `fn_id < vm->num_funcs`, alongside module, auxiliary-property, and deleted-property guards: [dispatch_ic.c:454](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch_ic.c:454).

   **Instead:** follow that checked lookup pattern, using normalized, GC-traced name strings. Also guard `FLAG_FN_NAME_DELETED`: deleting `fn.name` changes a header bit without changing `props` or the synthetic shape ([descriptor.rs:1153](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/descriptor.rs:1153)). A shared synthetic shape alone cannot distinguish an implicit own name from an inherited name.

2. **The proposed RegExp fuel charge both changes accounting and targets the wrong budget location.**  
   [0021.001:49](/Users/ccheever/projects/ibex3/llp/0021.001-zero-ffi-c-object-array-reflect-and-regexp-builtins.rfc.md:49) proposes `1 + (slen >> 6)`. The live matcher charges one step for its single-atom fast path, and actual executed steps otherwise ([regexp_exec.rs:387](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/regexp_exec.rs:387)); the builtin charges that returned count ([regexp_js.rs:621](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/regexp_js.rs:621)). Thus C versus Rust fallback would consume different fuel for identical work.

   Moreover, native C fast paths run with the interpreter’s budget in a local variable; their successful return neither publishes nor reloads it ([dispatch.c:599](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch.c:599)). Subtracting from `vm->fuel_budget_left` does not reliably charge the running interpreter.

   **Instead:** preserve the matcher’s exact charging contract and explicitly pass/update the active dispatch budget. Keep bounded-fuel execution on the existing path until this is implemented. Falling back at small budgets does not establish `--step-fuel 1` parity.

3. **Copying `fast_array_map` is insufficient for the proposed callback iterators.**  
   [0021.002:48](/Users/ccheever/projects/ibex3/llp/0021.002-object-rest-spread-super-and-packed-array-iterators.rfc.md:48) lists roots for the array, output, callback, and `thisArg`, but `filter` and `find` must retain the **original element** across the callback. The callback may replace that array slot and trigger copying GC. Reloading the array cannot recover the original value. The generic implementation deliberately roots `elem` before calling JS and reloads it afterward ([array_generic.rs:865](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/array_generic.rs:865)); `reduce` similarly roots its accumulator ([array_generic.rs:960](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/array_generic.rs:960)).

   The unconditional `SV_EMPTY → continue` rule is also incorrect when an inherited indexed property exists. Existing fast `map` falls back to `elem_has`/`elem_get` for holes ([async_fast.rs:259](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/async_fast.rs:259)).

   **Instead:** retain the generic iteration/rooting contract and optimize its element retrieval. Recheck storage after every callback; resolve holes through the prototype-aware fallback unless current cleanliness is proven.

4. **Clearing `ShapeKeysCache` in `on_gc_after_alloc` does not cover every GC.**  
   The proposed untraced `sv_arr_ptr` relies on that hook for safety ([0021.001:29](/Users/ccheever/projects/ibex3/llp/0021.001-zero-ffi-c-object-array-reflect-and-regexp-builtins.rfc.md:29)). However, snapshot saving directly invokes major collection ([snapshot.rs:386](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/snapshot.rs:386)), as does explicit WeakRef clearing ([vm.rs:1040](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/vm.rs:1040)). Neither goes through `on_gc_after_alloc`. A warmed cache can therefore retain reclaimed or relocated backing storage after an `IBS0` checkpoint.

   **Instead:** choose clearing over an old-generation pool initially, but cover allocation-triggered collections, explicit collections, and realm resets. Integrate with the common ephemeral-cache invalidation path ([ic_cache.rs:96](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/ic_cache.rs:96)), plus minor-GC invalidation. “Old generation” alone does not make an untraced pointer safe across major GC.

5. **The cleanliness assumptions are not mutation-complete under `--no-lockdown`.**  
   The assertion that every prototype Symbol overwrite invalidates the epoch ([0021.000:32](/Users/ccheever/projects/ibex3/llp/0021.000-symbol-int-proto-byval-and-length-closure-caches.rfc.md:32)) does not hold across all write routes. `defineProperty` writes the slot, but an existing data property with unchanged attributes does not bump the epoch ([descriptor.rs:831](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/descriptor.rs:831)). Cached own-slot C stores likewise perform no epoch update ([dispatch_ic.c:222](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch_ic.c:222)). Adding Symbol put caches extends this bypass.

   Consequently, a warmed iterator/species guard can survive replacement of the behavior it supposedly validates. Bulk spread also needs the iterator protocol guard, including `next`; checking `Array.prototype[Symbol.iterator]` alone is insufficient. The existing guard checks both ([iter_ops.rs:609](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/iter_ops.rs:609)).

   **Instead:** retain live descriptor/value checks for species, and retain the complete iterator guard for spread. Epoch-only specialization requires invalidation across descriptor writes and every cached interpreter/AOT store, not merely additional cases in the Rust setter.

For the remaining §3 forks:

- **0021.000:** sharing the Symbol/integer table is reasonable: Symbol IDs are limited to 28 bits ([value/lib.rs:346](/Users/ccheever/projects/ibex3/crates/ibex-value/src/lib.rs:346)). Dictionary shapes are freshly allocated ([shape.rs:753](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/shape.rs:753)); additions append slots ([object.rs:411](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/object.rs:411)), so existing own-slot hits need not invalidate on ordinary additions.
- **0021.001:** prefer clearing the keys cache and live species checks; the proposed RegExp fuel formula is incompatible, as above.
- **0021.002:** one unconditional container remembrance is sufficient for a bulk store: minor GC scans remembered containers ([gc.rs:678](/Users/ccheever/projects/ibex3/crates/ibex-heap/src/gc.rs:678)). Keep `CallSuper` in Rust initially; its ordinary form already borrows the argument slice ([modules_rt.rs:887](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/modules_rt.rs:887)).
- **0021.003:** no fundamental objection to the direct C seam. `enter_c_dispatch` only refreshes the VM back-pointer ([aux_budget.rs:174](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/aux_budget.rs:174)); preserve unconditional `entry_fp` restoration, including budget returns ([aot_rt.rs:413](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/aot_rt.rs:413)). I would measure hot-loop promotion to the existing Full tier before adding another tier. Callee bonuses should follow observed hot edges and measured text cost; static call-site counts do not establish boundary frequency.
