# Array.prototype.copyWithin is missing from the installed array methods

**Status:** Closed
**Resolution:** Implemented and installed Array.prototype.copyWithin with bidirectional overlap handling, hole preservation, and receiver return.
**Systems:** VM, Array intrinsics
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified `typeof [].copyWithin` is `undefined` in ibex. `const a=[1,2,3]; a.copyWithin(1,0,2); console.log(a.join(','))` exits with `TypeError: value is not a function`. Node prints `1,1,2`.

`crates/ibex-vm/src/intrinsics.rs:126` installs array prototype methods without `copyWithin`. The omission is observable on ordinary arrays within the ES2024 runtime scope of LLP 0003. Cover overlapping moves in both directions, holes and the returned receiver.

Reviewed at `ce00904`.
