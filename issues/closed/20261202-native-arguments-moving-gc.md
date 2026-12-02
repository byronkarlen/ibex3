# Native builtins read stale arguments after moving GC

**Status:** Closed
**Resolution:** Rooted native callee, this, and arguments across slow paths, builtins, and collection constructors; 39/39 conformance passes under IBEX_GC_STRESS=1.
**Systems:** VM, Heap, Collections
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by running the existing `tests/conformance.mjs` with debug binaries and `IBEX_GC_STRESS=1`. Four cases fail out of 39. In `map-set-samevaluezero`, the Set line becomes `0 false false 0` instead of `3 true true 2`. `for-of-iterables` sums the Set to `0` instead of `18`. `object-es2024` loses the key list and `array-es2024` throws while calling a method. All four pass with stress disabled.

The native bridge copies arguments into ordinary Rust vectors at `crates/ibex-vm/src/slow.rs:899` and `slow.rs:946`. GC rewrites the VM roots, while these copies retain the old offsets. The Set constructor allocates before reading its initializer at `crates/ibex-vm/src/collections.rs:874`. Object enumeration allocates before rooting `arg0` at `crates/ibex-vm/src/builtins.rs:104`. `toSorted` forwards its original comparator slice after allocating a clone at `crates/ibex-vm/src/builtins_extra.rs:577`.

Keep native inputs in traced storage and reload them after allocation, including in sibling constructors and internal builtin calls. Run all four cases under collection at every allocation.

Reviewed at `ce00904`.
