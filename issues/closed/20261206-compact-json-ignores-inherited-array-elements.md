# Compact JSON serialization loses inherited values in sparse arrays

**Status:** Closed
**Resolution:** Fell through to prototype-chain property lookup when dense array slots are holes in crates/ibex-vm/src/json_stringify.rs so compact and indented JSON agree.
**Systems:** VM, JSON, Arrays
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Compared compact and indented JSON in the built runtime and Node.

Create `const a=[2,,4]` and call `Object.setPrototypeOf(a,{1:7})`. Reading `a[1]` yields 7. Ibex serializes the array as `[2,null,4]` with compact JSON, but includes 7 when asked for indentation. Node includes 7 in both forms. Changing whitespace thus changes the stored data.

The compact serializer at lines 866–874 bypasses ordinary property lookup for a hole in an array without its own property side table. Resolve through the prototype when a dense slot is missing. Check that the two formatting paths represent the same values. [JSON serializer](../../crates/ibex-vm/src/json_stringify.rs)
