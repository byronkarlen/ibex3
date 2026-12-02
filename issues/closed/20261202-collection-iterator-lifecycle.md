# Collection iterators can restart after exhaustion or miss insertions after clear

**Status:** Closed
**Resolution:** Marked exhausted built-in iterators permanently done and tracked CollectionCell.clear_epoch so live Map/Set iterators and forEach observe post-clear insertions.
**Systems:** VM, Collections, Iterators
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with the compiler and CLI against Node. Start an iterator over `[1]`, consume `1`, and call `next()` until it returns `done: true`. Append `2`. The next call in ibex returns `done: false`. A Set iterator behaves the same. In the opposite direction, take `1` from `new Set([1,2]).values()`, call `clear()` and `add(3)` before exhaustion, and the next value is `undefined`. Node returns `3`.

`crates/ibex-vm/src/collections.rs:524` determines completion from the cursor and the target’s current size on every call. Line 668 records just the index. `collection_clear` at line 485 resets the entry length underneath live cursors. Preserve the active/exhausted distinction and the order of post-clear additions for live Map and Set iterators. Cover both mutation sequences.

Reviewed at `ce00904`.
