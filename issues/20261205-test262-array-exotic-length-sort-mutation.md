# test262: Array exotic length, sort mutation, and sparse concat edge cases

**Status:** Open
**Systems:** ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 edge cases in Array.prototype.sort when getters/setters mutate length or neighbor elements mid-sort, ArraySetLength coercion-order edge cases, sparse concat with TypedArrays, and exotic Array.prototype descriptor checks.

Tracked deferred upstream `tc39/test262` cases: **38** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests

- `built-ins/Array/length/define-own-prop-length-coercion-order-set.js` — `ibex3: uncaught exception: Test262Error: "use strict"; array.length = length throws a TypeError exception Expe`
- `built-ins/Array/length/define-own-prop-length-error.js` — `ibex3: uncaught exception: Test262Error: Expected a RangeError but got a TypeError`
- `built-ins/Array/length/define-own-prop-length-overflow-order.js` — `ibex3: uncaught exception: Test262Error: Object.defineProperty([], "length", {value: -1, configurable: true}) `
- `built-ins/Array/prototype/concat/Array.prototype.concat_large-typed-array.js` — `ibex3: uncaught exception: Test262Error: Actual [0] and expected [0, , , , , , , , , , , , , , , , , , , , , ,`
- `built-ins/Array/prototype/concat/Array.prototype.concat_small-typed-array.js` — `ibex3: uncaught exception: Test262Error: Actual [0] and expected [0, , , , , , , , , , , , , , , , , , , , , ,`
- `built-ins/Array/prototype/concat/Array.prototype.concat_spreadable-string-wrapper.js` — `ibex3: uncaught exception: Test262Error: Actual [y, u, c, k, �, �] and expected [y, u, c, k, �, �] should have`
- `built-ins/Array/prototype/exotic-array.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«0», «3») to be true`
- `built-ins/Array/prototype/flatMap/this-value-ctor-object-species-custom-ctor-poisoned-throws.js` — `ibex3: uncaught exception: Test262Error: called custom ctor once Expected SameValue(«0», «1») to be true`
- `built-ins/Array/prototype/flatMap/this-value-ctor-object-species-custom-ctor.js` — `ibex3: uncaught exception: Test262Error: new target is defined Expected SameValue(«undefined», «function ctor(`
- `built-ins/Array/prototype/push/set-length-array-is-frozen.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Array/prototype/push/set-length-array-length-is-non-writable.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Array/prototype/reverse/get_if_present_with_delete.js` — `ibex3: uncaught exception: Test262Error: Indexed property '0' not present Expected SameValue(«true», «false») `

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 38 cases pass.
