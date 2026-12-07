# Killing a child with inherited stdio blocks until it exits on its own

**Status:** Closed
**Resolution:** Separated Unix child wait (waitid WNOWAIT unlocked) from reaping/signaling under a short reaped lock so child.kill() cancels inherited-stdio children immediately.
**Systems:** Standalone, Child processes, Event loop
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06

In a CLI built with the native bundler, spawn `/bin/sleep 1` with `{stdio:"inherit"}` and call its `kill()` from a timer after 100 ms. The call returned true after 901 ms. The same program under Node returned true in under a millisecond. A long-running child can keep both cancellation and the JavaScript event loop blocked.

The background waiter holds the child mutex across the blocking OS wait. With inherited stdio there are no reader threads to join first. The event-loop thread needs the same mutex to signal the child. Separate waiting from the signal operation so both can make progress. Check that a timer can cancel a child before its natural exit. [Background wait](../crates/ibex-standalone/src/host/proc_ops.rs#L473) · [Child cancellation](../crates/ibex-standalone/src/host/proc_ops.rs#L531)

Reviewed at `9bce902`.
