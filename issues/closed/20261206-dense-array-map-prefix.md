# Array.map drops the first 65,536 results on longer dense arrays

**Status:** Closed
**Resolution:** Fixed try_fast_array_iter to bail on Dictionary arrays and advance SmallValueArrayCell.len across preallocated prefix writes for Array.prototype.map (>65536).
**Systems:** VM, Arrays, GC
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06

A dense input made by pushing the number `1` 65,537 times produces a mapped array with the correct length and final value. After `const out = input.map(x => x + 1)`, the interpreter and UBSan-enabled AOT executable both print `65537 undefined undefined 2` for the length and indices 0, 65,535 and 65,536. Node prints `65537 2 2 2`.

`try_fast_array_iter` reserves 65,536 slots. For longer inputs it sets the public array length, leaves the backing store's initialized length at zero, and then writes the prefix directly without advancing that length. The next storage growth copies only the initialized prefix. [Map allocation and writes](../crates/ibex-vm/src/fast_paths.rs#L752) · [Array growth](../crates/ibex-vm/src/array.rs#L512)

Keep the backing store's initialized length consistent with direct writes, or use the ordinary element-write path for large results. Check the values and holes immediately below, at, and above 65,536.

Reviewed at `9bce902`.
