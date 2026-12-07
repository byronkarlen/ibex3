# The C fast path treats fractional indices between −1 and 0 as the array length

**Status:** Closed
**Resolution:** Truncated finite negative fractional indices before comparing < 0.0 in C array slice/fill, TypedArray fill, and Rust array indexOf/includes.
**Systems:** VM, Arrays, AOT
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

With `const a = [1, 2, 3]; a.slice();`, ibex3 prints `0 3` for `console.log(a.slice(-0.5).length, a.slice(0, -0.5).length)`. Node prints `3 0`. The same helper causes a warmed `[1, 2, 3].fill(9, -0.5)` to leave the array untouched.

`clamp_slice_rel` tests the sign before truncating. For `-0.5`, it takes the negative branch, truncates to negative zero, and adds the array length. The Rust implementation truncates first. [C index conversion](../crates/ibex-vm/src/dispatch_fast_extra.c#L273) · [Rust index conversion](../crates/ibex-vm/src/array_generic.rs#L311)

Use the truncated index to choose the branch. Run both start and end cases on warm `slice` and `fill` call sites in interpreter and AOT modes.

Reviewed at `9bce902`.
