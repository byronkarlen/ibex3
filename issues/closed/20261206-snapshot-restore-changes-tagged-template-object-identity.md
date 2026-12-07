# Restoring a snapshot breaks template-object identity at an existing call site

**Status:** Closed
**Resolution:** Persisted, validated, and restored vm.roots.template_cache in snapshot format v12 across crates/ibex-vm/src/snapshot.rs, snapshot_restore.rs, and snapshot_validate.rs.
**Systems:** VM snapshots, Tagged templates
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Asymmetric pairs · Under-keyed caches and unstable identity
**Verification:** Saved a live template object to an IBS snapshot and called the same site after restoring through the CLI.

Define an identity tag, return its template object from a function, and keep the first result. Comparing that result with a second call at the same literal site returned true before saving. Calling the same comparison using `ibex3 --load-snapshot state.ibs --call check --print-result` returned false.

The VM roots its per-site template cache during garbage collection and uses it to preserve JavaScript identity. Snapshot restoration starts with an empty cache even when the old object is still reachable. Restore the association to the existing object and cover it through a CLI save/load round trip. [VM cache](../../crates/ibex-vm/src/vm.rs) · [Template lookup, lines 1318–1321](../../crates/ibex-vm/src/object_es2024.rs) · [Snapshot restore](../../crates/ibex-vm/src/snapshot_restore.rs)
