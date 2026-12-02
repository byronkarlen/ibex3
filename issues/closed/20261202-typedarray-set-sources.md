# TypedArray.set silently discards writes from ordinary arrays and non-byte views

**Status:** Closed
**Resolution:** Implemented TypedArray.prototype.set for TypedArrays (all element types and overlapping same-buffer views), ordinary JS arrays, and array-like sources with range checks.
**Systems:** VM, Typed arrays
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `const a=new Int32Array(2); a.set([4,5]); console.log(a[0],a[1]);`. ibex prints `0 0`. Node prints `4 5`.

`crates/ibex-vm/src/builtins.rs:1131` copies only when both the destination and the source take its Uint8 path, then returns success for the other cases. Implement typed and array-like source handling with element conversion and range checks. Include overlapping views, an offset, and an out-of-range write in the regression cases.

Reviewed at `ce00904`.
