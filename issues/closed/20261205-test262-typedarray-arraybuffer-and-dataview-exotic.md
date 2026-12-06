# test262: TypedArray, ArrayBuffer, and DataView exotic integer-index edge cases

**Status:** Closed
**Resolution:** All 33 tracked test262 TypedArray, ArrayBuffer, and DataView exotic index, BigInt, receiver, and iterator-guard cases pass (0 remaining).
**Systems:** ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 edge cases in TypedArray [[Set]]/[[DefineOwnProperty]] canonical numeric index exotic semantics with Proxy prototypes, TypedArray.from length/iterator error ordering, ToIndex edge cases, and DataView byteOffset validation against detached/shrunk buffers.

Tracked deferred upstream `tc39/test262` cases: **33** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests

- `built-ins/ArrayBuffer/toindex-length.js` — `ibex3: uncaught exception: RangeError: Invalid array buffer length`
- `built-ins/DataView/byteOffset-validated-against-initial-buffer-length.js` — `ibex3: uncaught exception: Test262Error: Expected a RangeError but got a Test262Error`
- `built-ins/TypedArray/from/arylk-get-length-error.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error but got a TypeError`
- `built-ins/TypedArray/from/arylk-to-length-error.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error but got a TypeError`
- `built-ins/TypedArray/from/iter-access-error.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error but got a TypeError`
- `built-ins/TypedArray/from/iter-invoke-error.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error but got a TypeError`
- `built-ins/TypedArray/from/iter-next-error.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error but got a TypeError`
- `built-ins/TypedArray/from/iter-next-value-error.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error but got a TypeError`
- `built-ins/TypedArray/prototype/set/BigInt/array-arg-primitive-toobject.js` — `ibex3: uncaught exception: Test262Error: Actual [1, 2, 3, 4] and expected [5, 6, 7, 4] should have the same co`
- `built-ins/TypedArray/prototype/sort/BigInt/comparefn-calls.js` — `ibex3: uncaught exception: Test262Error: x is a listed value Expected SameValue(«NaN», «42n») to be true (Test`
- `built-ins/TypedArray/prototype/sort/BigInt/comparefn-is-undefined.js` — `ibex3: uncaught exception: Test262Error: Actual [42, 44, 46, 43, 45] and expected [42, 43, 44, 45, 46] should `
- `built-ins/TypedArray/prototype/sort/BigInt/sortcompare-with-no-tostring.js` — `ibex3: uncaught exception: Test262Error: Expected true but got false (Testing with BigInt64Array and makePasst`

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 33 cases pass.
