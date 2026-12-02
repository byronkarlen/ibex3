# Launch snapshots discard the state of bound functions and iterator callbacks

**Status:** Closed
**Resolution:** Persist and validate VmRoots bound_callbacks, promise_settled, and combinator_remaining across IBS0 save/restore.
**Systems:** Snapshots, VM, Collections
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by running `ibex3` on `globalThis.saved=(function(x){return x+1}).bind(null,7);`. Calling `saved` prints `8` before saving. `ibex3 --load-snapshot saved.ibs --call saved --print-result` exits with `TypeError: Invalid internal callback`.

`crates/ibex-vm/src/builtins_extra.rs:328` stores the target, receiver and arguments in `VmRoots::bound_callbacks`. The native function cell holds an index. `crates/ibex-vm/src/snapshot.rs:263` finishes serialization after the module string cache. Restore creates an empty callback table, which lookup at `builtins_extra.rs:37` then consults. Iterator positions, promise resolvers and proxy revokers use the same representation.

Preserve reachable callback records and their associated state through save/restore, or explicitly refuse the save for unsupported live records. Compare a bound call and a partially consumed iterator before and after restoring.

Reviewed at `ce00904`.
