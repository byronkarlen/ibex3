# test262: RegExp dotAll, lookahead, unicode-literal, and prototype coercion edge cases

**Status:** Open
**Systems:** ibex-vm, ibex-compile
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 RegExp edge cases in dotAll /s matching of Unicode line terminators, lookahead quantifier capture clearing, unicode surrogate-pair char classes, RegExp.prototype[Symbol.match/replace] global coercion, and RegExpStringIteratorPrototype ancestry.

Tracked deferred upstream `tc39/test262` cases: **33** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests

- `built-ins/RegExp/15.10.2.5-3-1.js` — `ibex3: uncaught exception: Test262Error: Expected a SyntaxError to be thrown but no exception was thrown at al`
- `built-ins/RegExp/lookahead-quantifier-match-groups.js` — `ibex3: uncaught exception: Test262Error: Actual [a, abc] and expected [a, undefined] should have the same cont`
- `built-ins/RegExp/prototype/Symbol.match/builtin-success-g-set-lastindex.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«0», «2») to be true`
- `built-ins/RegExp/prototype/Symbol.match/coerce-global.js` — `ibex3: uncaught exception: Test262Error: value: undefined Expected SameValue(«2», «1») to be true`
- `built-ins/RegExp/prototype/Symbol.match/get-global-err.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error to be thrown but no exception was thrown at a`
- `built-ins/RegExp/prototype/Symbol.match/get-unicode-error.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error to be thrown but no exception was thrown at a`
- `built-ins/RegExp/prototype/Symbol.replace/coerce-global.js` — `ibex3: uncaught exception: Test262Error: value: undefined Expected SameValue(«"bb"», «"ba"») to be true`
- `built-ins/RegExp/prototype/Symbol.replace/coerce-unicode.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«"XXX�XXX"», «"XXX𝌆"») to be true`
- `built-ins/RegExp/prototype/Symbol.replace/get-global-err.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error to be thrown but no exception was thrown at a`
- `built-ins/RegExp/prototype/Symbol.replace/get-unicode-error.js` — `ibex3: uncaught exception: Test262Error: Expected a Test262Error to be thrown but no exception was thrown at a`
- `built-ins/RegExp/prototype/Symbol.replace/named-groups.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«"adac"», «"adbac"») to be true`
- `built-ins/RegExp/prototype/test/S15.10.6.3_A1_T8.js` — `ibex3: uncaught exception: Test262Error: The value of e is expected to be "invalof" Expected SameValue(«Test26`

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 33 cases pass.
