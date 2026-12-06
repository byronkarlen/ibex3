# test262: Built-in micro-edge cases (JSON, String, BigInt, Symbol, Boolean, Math, Promise)

**Status:** Closed
**Resolution:** All 16 tracked micro-edge cases now pass (Promise, JSON, String, BigInt, Symbol, Boolean, Math all 100.00% on Test262); fixed BigInt/Symbol [[Construct]] + syntax parsing, template ToString PrimHint::String, strict delete, JSON reviver array descriptor migration, BigInt toJSON primitive receiver, Promise executor ordering, RegExp.prototype.flags getter lookup, and String.prototype.replaceAll Symbol.replace=undefined fallback.
**Systems:** ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining isolated ES2024 micro-edge cases across JSON.parse/stringify (non-configurable reviver targets, BigInt toJSON receiver), String.prototype.replaceAll/padStart/padEnd edge cases, BigInt string parsing/wrapper ToPrimitive, Symbol/Boolean prototype edge cases, Math.round(-0.5) edge, and Promise constructor GetPrototypeFromConstructor ordering.

Tracked deferred upstream `tc39/test262` cases: **20** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests

- `built-ins/BigInt/constructor-from-string-syntax-errors.js` — `ibex3: uncaught exception: Test262Error: Expected a SyntaxError to be thrown but no exception was thrown at al`
- `built-ins/BigInt/is-a-constructor.js` — `ibex3: uncaught exception: Test262Error: isConstructor(BigInt) must return true Expected SameValue(«false», «t`
- `built-ins/BigInt/wrapper-object-ordinary-toprimitive.js` — `ibex3: uncaught exception: Test262Error: hint: string Expected SameValue(«"1"», «"1foo"») to be true`
- `built-ins/Boolean/prototype/S15.6.3.1_A3.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/JSON/parse/reviver-array-non-configurable-prop-create.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«undefined», «2») to be true`
- `built-ins/JSON/parse/reviver-array-non-configurable-prop-delete.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«undefined», «2») to be true`
- `built-ins/JSON/stringify/value-bigint-tojson-receiver.js` — `ibex3: uncaught exception: Test262Error: BigInt toJSON method called with value as receiver Expected SameValue`
- `built-ins/JSON/stringify/value-string-escape-unicode.js` — `ibex3: uncaught exception: Test262Error: JSON.stringify("\uD834") Expected SameValue(«"\"�\""», «"\"\\ud834\""`
- `built-ins/JSON/stringify/value-tojson-array-circular.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/JSON/stringify/value-tojson-result.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«"[true]"», «undefined») to be true`
- `built-ins/Math/round/S15.8.2.15_A7.js` — `ibex3: uncaught exception: Test262Error: The result of evaluating (1 / Math.round(x)) is expected to be 1 / 0 `
- `built-ins/Promise/get-prototype-abrupt-executor-not-callable.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError but got a Test262Error`

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 20 cases pass.
