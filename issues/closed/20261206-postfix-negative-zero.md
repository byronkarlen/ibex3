# Postfix increment loses the sign of its old value

**Status:** Closed
**Resolution:** Lowered postfix ++/-- ToNumeric conversion via double Opcode::Neg so -0, '-0', and BigInt preserve sign and single valueOf in interpreter and AOT.
**Systems:** Compiler, Numeric operators, AOT
**Severity:** P3
**Author:** Codex
**Date:** 2026-12-06

With `function post(x) { return x++; }`, both `Object.is(post(-0), -0)` and `Object.is(post("-0"), -0)` print false in ibex3. Both print true in Node. Callers using the previous value can observe the difference through `Object.is` or reciprocation.

The postfix lowering obtains the previous numeric value by calling the increment builtin with a delta of positive zero. Adding that delta turns negative zero into positive zero. Use a conversion that preserves signed zero, keeping the old value separate from the updated value. Cover both postfix operators, string coercion and the AOT path. [Update lowering](../crates/ibex-compile/src/expr.rs#L908) · [Interpreter addition](../crates/ibex-vm/src/dispatch_call.inc.c#L208) · [AOT addition](../crates/ibex-aot/src/emit.rs#L816)

Reviewed at `9bce902`.
