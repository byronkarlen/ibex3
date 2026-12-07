# The compiler reuses property reads that can call user code

**Status:** Closed
**Resolution:** Replaced source-text effectful_properties heuristic with per-GetById PlainDataShape receiver proofs and strict side-effect-free opcode whitelist in property_cse.
**Systems:** Compiler, VM, AOT
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06

This program prints `2 1` in both the ibex3 interpreter and a UBSan-enabled AOT executable. Node prints `3 2`. The getter must run once for each read.

```js
let count = 0;
const obj = Object.create(null, { x: { get() { return ++count; } } });
function sum(o) { return o.x + o.x; }
console.log(sum(obj), count);
```

The compiler decides whether reads can have side effects by scanning the source for selected names and accessor syntax. The descriptor above uses an ordinary method named `get`. A receiver supplied by a host or another module also falls outside that scan. The optimization replaces the second read with a register move in the bytecode. [Effect detection](../crates/ibex-compile/src/scope.rs#L567) · [Property read elimination](../crates/ibex-compile/src/opt.rs#L14)

Require proof about the receiver's data property and intervening operations before eliminating a read. Cover a getter and a `valueOf` callback that changes a data property between reads.

Reviewed at `9bce902`.
