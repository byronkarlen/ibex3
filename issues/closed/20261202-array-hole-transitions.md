# Growing a truncated packed array resurrects values and sparse holes count as present

**Status:** Closed
**Resolution:** Enforced PackedDouble length/storage invariant by transitioning to HoleyValues on growth or deletion, and updated in, hasOwnProperty, Object.hasOwn, and array methods to distinguish holes from stored undefined.
**Systems:** VM, Arrays
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified with `const a=[1,2]; a.length=1; a.length=3; a[2]=6; console.log(a[1],1 in a)`. ibex reports `2 true`. Node reports `undefined false`. Starting with `const a=[]; a.length=3`, ibex calls a `map` callback three times and reports `1 in a` as true. Node calls it zero times and reports false.

`crates/ibex-vm/src/object.rs:1073` extends packed-double backing storage using the logical length, and the length setter at line 1207 can leave removed bytes there. `crates/ibex-vm/src/slow.rs:270` uses an in-range index as a presence test. Represent holes through truncation, regrowth and indexed writes, and make presence-sensitive operations use the same representation. Cover explicitly stored `undefined` as a present element.

Reviewed at `ce00904`.
