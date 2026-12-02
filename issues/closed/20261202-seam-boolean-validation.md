# The fast Contract record reader accepts numbers as booleans

**Status:** Closed
**Resolution:** enforce strict boolean tag validation and row.<field> error paths in read_record_row to match read_contract_value
**Systems:** Contract seam, Type validation
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified through the public Rust APIs. Register a record with one Boolean field `ok`, materialize `{ok:false}`, expose it to JS and execute `row.ok=1`. For the same value `read_record_row` returns `Ok([Bool(true)])` while `read_contract_value` with the same record schema returns `TypeMismatch { path: "row.ok", expected: "boolean" }`. The embedding can receive silently changed data depending on the extraction API it uses.

`crates/ibex-seam/src/lib.rs:880` falls back to general JS truthiness. The Boolean branch at line 778 validates the tag. Give the fast path the same schema check and field-path reporting, and cover a JS mutation that changes the type while preserving the shape.

Reviewed at `ce00904`.
