# Snapshot restore installs heap data before validating the complete image

**Status:** Closed
**Resolution:** Emit FNV-1a checksum in IBS0 v3 and validate all cell extents, kinds, view ranges, and roots before heap install.
**Systems:** Snapshots, Heap, Verification
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by reading `restore_snapshot` in `crates/ibex-vm/src/snapshot.rs:280` and `restore_snapshot_regions` in `crates/ibex-heap/src/gc.rs:1059`. The public `.ibs` loader checks magic, version and section extents. It then installs the serialized heap and follows cell metadata to rebind external storage. The writer emits no checksum at `snapshot.rs:173`, and restore lacks a complete validation of cell extents, referenced cell kinds, root offsets and view ranges before that walk. A damaged persisted image can reach heap access instead of producing a load error. LLP 0003 §5 explicitly requires integrity verification.

Validate the complete bounded representation before using it as a live heap. Test rejection of corrupted images at the validation boundary, alongside round trips for each supported external payload.

Reviewed at `ce00904`.
