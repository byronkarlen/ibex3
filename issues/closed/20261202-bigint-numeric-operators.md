# BigInt arithmetic loses its type and mixed comparisons lose precision

**Status:** Closed
**Resolution:** Implemented full BigInt arithmetic, bitwise shifts, spec TypeError/RangeError guards, and exact mixed BigInt/Number relational and == comparisons across 2^53.
**Systems:** VM, BigInt, Numeric operators
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified with `console.log(String(3n*4n), typeof (5n-3n))`. ibex prints `NaN number` and Node prints `12 bigint`. For `console.log(1n<2,1n===1,9007199254740993n==9007199254740992)`, ibex prints `false false true` and Node prints `true false false`.

The arithmetic handlers in `crates/ibex-vm/src/dispatch.c:309` enter a Number conversion path for these operands. Mixed relational comparison in `crates/ibex-vm/src/slow.rs:161` and equality in `crates/ibex-vm/src/object.rs:1408` do not preserve integer precision. Dispatch arithmetic by numeric type, implement exact mixed comparisons and exercise both operand orders around the Number precision boundary.

Reviewed at `ce00904`.
