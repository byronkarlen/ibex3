# Replacing Math.pow changes the result of the exponentiation operator

**Status:** Closed
**Resolution:** Lowered numeric ** via allowlisted CallBuiltin(MathPow=98) and BigInt literals/constants via CallBuiltin(BigIntCtor=180), independent of mutable Math/BigInt globals.
**Systems:** Compiler, Numeric operators
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

With `--no-lockdown`, the script below prints `99` in ibex3 and `9` in Node.

```js
Math.pow = () => 99;
function square(x) { return x ** 2; }
console.log(square(3));
```

The compiler lowers numeric exponentiation to a property lookup and call on the public `Math` object. The BigInt branch also obtains internal constants by calling the public `BigInt` binding. Use intrinsic operator semantics independent of application changes to those bindings. Add coverage in a mutable realm with nonconstant operands. [Exponentiation lowering](../crates/ibex-compile/src/power.rs#L30)

Reviewed at `9bce902`.
