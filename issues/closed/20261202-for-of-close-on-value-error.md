# for-of closes the iterator when fetching the next value throws

**Status:** Closed
**Resolution:** Read IteratorResult.value before marking for-of iteration active so throwing value getters do not close the iterator
**Systems:** Compiler, Iterators, Exceptions
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with an iterator whose `next()` returns `new Proxy({done:false},{get(t,k){if(k==='value')throw 1;return t[k]}})` and whose `return()` increments a counter and returns `{}`. Catch the exception from `for(const n of i){body++;break;}`. Both engines catch `1` before entering the body. ibex calls `return()` once and Node leaves the close counter at zero.

`crates/ibex-compile/src/iter_lower.rs:72` makes the close-on-exit path active before reading `IteratorResult.value`. The loop owns a live value only after that read succeeds. Cover a throwing value getter, a throwing assignment/body and an ordinary `break` so close happens at the correct transition.

Reviewed at `ce00904`.
