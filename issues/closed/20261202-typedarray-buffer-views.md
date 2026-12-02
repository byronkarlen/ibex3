# TypedArray construction and subarray lose the requested shared buffer window

**Status:** Closed
**Resolution:** Implemented shared ArrayBuffer window views in TypedArray constructors and TypedArray.prototype.subarray preserving buffer aliasing, alignment/bounds checks, byteOffset, byteLength, and length.
**Systems:** VM, Typed arrays, Data seam
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified with `const b=new ArrayBuffer(8); const a=new Uint8Array(b,2,2); a[0]=33; console.log(a.length,a.byteOffset,new Uint8Array(b)[2])`. ibex reports `0 0 undefined`, Node `2 2 33`. With `const a=new Uint8Array([10,20,30]); const v=a.subarray(1,2); v[0]=5;`, ibex produces `v.length=3, a[0]=5, a[1]=20`. Node produces `1, 10, 5`.

The constructor in `crates/ibex-vm/src/builtins_extra.rs:874` treats the buffer form as having zero elements. `crates/ibex-vm/src/builtins.rs:1130` returns the original receiver from `subarray`. Preserve the owning buffer, checked byte offset and element length in each view, including views derived from an existing view. Writes must alias exactly the selected bytes.

Reviewed at `ce00904`.
