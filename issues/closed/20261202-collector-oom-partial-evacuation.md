# Failed evacuation discards source state before reporting out of memory

**Status:** Closed
**Resolution:** preserve source state and terminally poison Heap on aborted major evacuation; fix aborted minor-GC forwarding chains and add fault-injection tests
**Systems:** Heap, Seam, VM
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by reading the collection and promotion paths. An ordinary seam turn may hold live arena strings which need fresh storage on promotion. `crates/ibex-heap/src/gc.rs:930` can return `OutOfMemory` while evacuating one of those strings. By this point a major collection has already flipped spaces and forwarded earlier roots. The visitor at `gc.rs:1225` stops processing further roots after the first failure. The collector still sweeps externals, releases from-space pages and resets the nursery at `gc.rs:867` before returning the error at `gc.rs:888`. This leaves a mixture of relocated and unrelocated state behind a recoverable `Result`.

Reserve the resources needed to complete evacuation, preserve a consistent recoverable state, or make failure terminal before the VM can perform another access. Verify with allocator fault injection during promotion, including the minor collector’s remembered-set cleanup.

Reviewed at `ce00904`.
