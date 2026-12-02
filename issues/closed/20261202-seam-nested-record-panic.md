# Materializing a nested Contract record panics in the embedding process

**Status:** Closed
**Resolution:** thread field ContractShape through materialize_record_row for direct, optional, and list-contained nested records and return typed SeamError instead of panicking
**Systems:** Contract seam, Error handling
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified using the public Rust API. Register `Record([("nested", Record([("n", Number)]))])`, then pass the matching row containing `Record([Number(3)])` to `materialize_record_row`. The call panics at `record_shape required for ContractValue::Record` instead of returning a value or `SeamError`.

`crates/ibex-seam/src/lib.rs:679` converts each field with `record_shape=None`, and line 663 requires a shape for any record value. Lists and `Some` also recurse without a shape. Thread the declared child schema where supported, or return a typed field-path error for unsupported shapes before mutating the row. Exercise direct, optional and list-contained records through the safe entry point.

Reviewed at `ce00904`.
