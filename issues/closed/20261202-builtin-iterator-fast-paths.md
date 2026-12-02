# Array.from and collection constructors bypass iterable inputs or custom iterators

**Status:** Closed
**Resolution:** Updated Array.from and Map/Set/WeakMap/WeakSet constructors to consult [Symbol.iterator] first, taking dense fast paths only for unmodified intrinsics.
**Systems:** VM, Arrays, Collections, Iterators
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `Array.from(new Set([1,2])).join(',')`, which gives an empty string in ibex and `1,2` in Node. With `const a=[1,2]; a[Symbol.iterator]=function*(){yield 7}; console.log(new Set(a).has(7));`, ibex prints false and Node prints true.

`crates/ibex-vm/src/builtins.rs:302` copies elements only for an actual array. `crates/ibex-vm/src/collections.rs:711` chooses a storage fast path before consulting an overridden iterator. Apply iterator lookup and iteration in the constructors and guard storage shortcuts on the original iterator method. Verify inherited, own and default methods, plus the array-like fallback for `Array.from`.

Reviewed at `ce00904`.
