# spawnSync can deadlock while streaming input and output

**Status:** Closed
**Resolution:** Drained piped stdout/stderr on concurrent reader threads while writing and closing stdin in spawnSync to eliminate pipe deadlocks.
**Systems:** Standalone, Child processes
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

The piped `spawnSync` path writes the entire input on the calling thread before it starts draining stdout or stderr. A streaming filter can fill its stdout pipe while the parent is still writing stdin. Each then waits for the other to read, so the standalone CLI never receives the result. This follows from the pipe ordering in the implementation. [Piped spawn and wait](../crates/ibex-standalone/src/host/proc_ops.rs#L323)

Drain the child's output concurrently with writing stdin, close stdin on completion, and propagate relevant I/O errors. Use a bounded regression test with an ordinary echo filter and input larger than a pipe buffer, checking the complete returned bytes.

Reviewed at `9bce902`.
