# An uncaught standalone CLI error leaves the terminal in raw mode

**Status:** Closed
**Resolution:** Restored stdin termios via RAII TtyRestoreGuard and exit_with_restore across all bytecode, snapshot, and error exit paths in ibex-stub.
**Systems:** Standalone, CLI, Terminal
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

I ran a bytecode standalone containing `process.stdin.setRawMode(true); throw new Error("review fixture");` with stdin attached to a private pseudo-terminal. The process exited 1. Both echo and canonical input were enabled before the run and disabled afterward. A user returning to their shell can no longer see typed commands or edit input normally.

The stub restores terminal attributes on the successful path through `finish_cli_turn`. Uncaught exceptions and unhandled rejections return before that call. Put restoration at a common exit point covering bytecode and snapshot execution. Add a private-PTY test that compares the terminal attributes on failure. [Stub exit handling](../crates/ibex-standalone/src/bin/ibex-stub.rs#L18) · [Terminal restoration](../crates/ibex-standalone/src/host/proc_ops.rs#L49)

Reviewed at `9bce902`.
