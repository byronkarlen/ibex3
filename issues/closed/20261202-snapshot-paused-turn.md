# Saving a fuel-paused VM silently drops the suspended turn

**Status:** Closed
**Resolution:** Reject save_snapshot when call frames or fuel-paused state are active before compaction, leaving continuation resumable.
**Systems:** Snapshots, VM, Fuel
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by running the embedding API. Set the budget to zero, then run `globalThis.finished=1` with `run_module_stepped`. It returns `OutOfFuel`. `save_snapshot` succeeds. In the restored VM `finished` is undefined and `resume_with_fuel(5)` reports `no paused execution to resume`. The original VM resumes with the same grant and sets `finished` to `1`.

`crates/ibex-vm/src/snapshot.rs:160` checks only the microtask queue. An empty queue is possible while bytecode frames are suspended. The snapshot format omits the continuation. Enforce the empty-call-stack turn boundary specified in LLP 0003 §5 before compaction or serialization. Confirm that a refused save leaves the original continuation resumable.

Reviewed at `ce00904`.
