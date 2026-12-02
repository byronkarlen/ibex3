# The snapshot capability check omits persisted value-bearing cell fields

**Status:** Closed
**Resolution:** Exhaustively scan all value-bearing GC cell kinds and bound callbacks for HostCap before snapshot save.
**Systems:** Snapshots, Heap, Capabilities
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by reading the public `save_snapshot` path and comparing the pre-save walk with the collector’s layout visitor. `crates/ibex-vm/src/snapshot.rs:100` promises rejection on any reachable HostCap, but its match enumerates ordinary object storage, value arrays and native functions. It does not inspect every value slot represented in the image. `crates/ibex-heap/src/gc.rs:1295` onward identifies additional persisted value-bearing fields, including closure captures and promise results.

Use a common exhaustive layout walk for admission and heap traversal, with capability validation applied to every serialized value slot. Exercise every value-bearing cell family in isolation and require saving to fail before an image is returned when one contains a capability. This finding comes from source inspection.

Reviewed at `ce00904`.
