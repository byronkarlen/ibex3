# test262: Array exotic length, sort mutation, and sparse concat edge cases

**Status:** Closed
**Resolution:** All 17 tracked test262 array exotic length, fast-push epoch guard, inherited setter, and Array.prototype cases pass (0 remaining).
**Systems:** ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 edge cases in Array.prototype.sort when getters/setters mutate length or neighbor elements mid-sort, ArraySetLength coercion-order edge cases, sparse concat with TypedArrays, and exotic Array.prototype descriptor checks.

Tracked deferred upstream `tc39/test262` cases: **36** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests

- `built-ins/Array/length/define-own-prop-length-coercion-order-set.js` — `ibex3: uncaught exception: Test262Error: "use strict"; array.length = length throws a TypeError exception Expe`
- `built-ins/Array/length/define-own-prop-length-error.js` — `ibex3: uncaught exception: Test262Error: Expected a RangeError but got a TypeError`
- `built-ins/Array/length/define-own-prop-length-overflow-order.js` — `ibex3: uncaught exception: Test262Error: Object.defineProperty([], "length", {value: -1, configurable: true}) `
- `built-ins/Array/prototype/concat/Array.prototype.concat_large-typed-array.js` — `ibex3: uncaught exception: Test262Error: Actual [0] and expected [0, , , , , , , , , , , , , , , , , , , , , ,`
- `built-ins/Array/prototype/concat/Array.prototype.concat_small-typed-array.js` — `ibex3: uncaught exception: Test262Error: Actual [0] and expected [0, , , , , , , , , , , , , , , , , , , , , ,`
- `built-ins/Array/prototype/concat/Array.prototype.concat_spreadable-string-wrapper.js` — `ibex3: uncaught exception: Test262Error: Actual [y, u, c, k, �, �] and expected [y, u, c, k, �, �] should have`
- `built-ins/Array/prototype/exotic-array.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«0», «3») to be true`
- `built-ins/Array/prototype/push/set-length-array-is-frozen.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Array/prototype/push/set-length-array-length-is-non-writable.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Array/prototype/reverse/get_if_present_with_delete.js` — `ibex3: uncaught exception: Test262Error: Indexed property '0' not present Expected SameValue(«true», «false») `

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 36 cases pass.
