# test262: class elements, computed property names, and super/new.target edge cases

**Status:** Open
**Systems:** ibex-compile, ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 edge cases in class element evaluation order, computed property key ToPropertyKey timing on accessors/methods, derived constructor new.target propagation across super(), and built-in subclassing edge cases.

Tracked deferred upstream `tc39/test262` cases: **131** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests

- `language/computed-property-names/class/static/generator-prototype.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `language/computed-property-names/class/static/getter-prototype.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `language/computed-property-names/class/static/method-number-order.js` — `ibex3: uncaught exception: Test262Error: Actual [length, name, 1, 2, prototype, a, c] and expected [1, 2, leng`
- `language/computed-property-names/class/static/method-prototype.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `language/computed-property-names/class/static/setter-prototype.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `language/computed-property-names/object/property/number-duplicates.js` — `ibex3: uncaught exception: Test262Error: The value of object['1e+55'] is 'B'. Defined as [1e55]: 'B' Expected `
- `language/computed-property-names/to-name-side-effects/numbers-class.js` — `ibex3: uncaught exception: Test262Error: Actual [] and expected [0] should have the same contents. order set f`
- `language/expressions/class/accessor-name-inst/computed-err-to-prop-key.js` — `ibex3: uncaught exception: Test262Error: get accessor Expected a TypeError to be thrown but no exception was t`
- `language/expressions/class/accessor-name-inst/literal-numeric-non-canonical.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«undefined», «"get string"») to be true`
- `language/expressions/class/accessor-name-static/computed-err-to-prop-key.js` — `ibex3: uncaught exception: Test262Error: get accessor Expected a TypeError to be thrown but no exception was t`
- `language/expressions/class/accessor-name-static/literal-numeric-non-canonical.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«undefined», «"get string"») to be true`
- `language/expressions/class/cpn-class-expr-accessors-computed-property-name-from-arrow-function-expression.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«undefined», «1») to be true`

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 131 cases pass.
