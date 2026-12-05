# test262: language destructuring, for-of, assignment, delete, and optional-chaining edge cases

**Status:** Open
**Systems:** ibex-compile, ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 compiler/runtime edge cases in destructuring IteratorClose abrupt-completion precedence, for-of/for-await-of destructuring, strict-mode delete/assignment edge cases, optional chaining call/super forms, tagged template realm site caching, and arrow function restricted properties.

Tracked deferred upstream `tc39/test262` cases: **119** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests

- `language/expressions/arrow-function/ArrowFunction_restricted-properties.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `language/expressions/arrow-function/lexical-new.target-closure-returned.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«2», «1») to be true`
- `language/expressions/arrow-function/lexical-new.target.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«0», «1») to be true`
- `language/expressions/arrow-function/throw-new.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `language/expressions/assignment/8.14.4-8-b_2.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `language/expressions/assignment/destructuring/keyed-destructuring-property-reference-target-evaluation-order.js` — `ibex3: uncaught exception: Test262Error: Actual [source, source-key, source-key-tostring, get, target, target-`
- `language/expressions/assignment/dstr/array-elem-iter-rtrn-close-err.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error to be thrown but no exception was thrown at a`
- `language/expressions/assignment/dstr/array-elem-iter-rtrn-close-null.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `language/expressions/assignment/dstr/array-elem-iter-rtrn-close.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«0», «1») to be true`
- `language/expressions/assignment/dstr/array-elem-put-unresolvable-strict.js` — `ibex3: uncaught exception: Test262Error: Expected a ReferenceError to be thrown but no exception was thrown at`
- `language/expressions/assignment/dstr/array-elem-trlg-iter-list-rtrn-close-err.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error to be thrown but no exception was thrown at a`
- `language/expressions/assignment/dstr/array-elem-trlg-iter-list-rtrn-close-null.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 119 cases pass.
