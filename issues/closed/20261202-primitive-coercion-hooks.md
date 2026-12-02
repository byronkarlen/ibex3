# Arithmetic on objects skips valueOf and returns NaN

**Status:** Closed
**Resolution:** Added ECMAScript ToPrimitive/ToNumber/ToNumeric/ToString in coerce.rs with [Symbol.toPrimitive], valueOf, and toString hint order wired across operators and builtins.
**Systems:** VM, Numeric operators, Objects
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `let t=0; const x={valueOf(){t++;return 5}}; console.log(x+1,+x,t)`. ibex prints `NaN NaN 0`. Node prints `6 5 2`. Observable user code is skipped as well as the conversion result.

`crates/ibex-vm/src/object.rs:1358` converts values to numbers without the object-to-primitive protocol. Addition at `crates/ibex-vm/src/slow.rs:132` also decides between strings and arithmetic before applying the required conversion. Respect conversion hints, method order, user exceptions and string results. Cover unary conversion and both operands of binary addition.

Reviewed at `ce00904`.
