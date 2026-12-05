# test262: Function, Generator, AsyncGenerator, and AsyncFromSyncIterator edge cases

**Status:** Open
**Systems:** ibex-compile, ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 edge cases in bound constructor new.target chains, Function.prototype callability/prototype descriptors, Generator/AsyncGenerator prototype descriptors and broken-promise return() state transitions, and AsyncFromSyncIteratorPrototype abrupt wrapper closing.

Tracked deferred upstream `tc39/test262` cases: **38** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests

- `built-ins/AsyncFromSyncIteratorPrototype/next/for-await-iterator-next-rejected-promise-close.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: Expected SameValue(«0», «1») to be true`
- `built-ins/AsyncFromSyncIteratorPrototype/next/for-await-next-rejected-promise-close.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: Expected SameValue(«0», «1») to be true`
- `built-ins/AsyncFromSyncIteratorPrototype/next/iterator-result-poisoned-wrapper.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: iterator closed properly Expected SameValue(«0», «1») to `
- `built-ins/AsyncFromSyncIteratorPrototype/next/next-result-poisoned-wrapper.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: iterator closed properly Expected SameValue(«0», «1») to `
- `built-ins/AsyncFromSyncIteratorPrototype/next/yield-iterator-next-rejected-promise-close.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: Expected SameValue(«0», «1») to be true`
- `built-ins/AsyncFromSyncIteratorPrototype/next/yield-next-rejected-promise-close.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: Expected SameValue(«0», «1») to be true`
- `built-ins/AsyncFromSyncIteratorPrototype/return/iterator-result-unwrap-promise.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: Result.value should be unwrapped, got: [object Promise] E`
- `built-ins/AsyncFromSyncIteratorPrototype/throw/iterator-result-rejected-promise-close.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: Expected SameValue(«0», «1») to be true`
- `built-ins/AsyncFromSyncIteratorPrototype/throw/iterator-result-unwrap-promise.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: Result.value should be unwrapped, got: [object Promise] E`
- `built-ins/AsyncFromSyncIteratorPrototype/throw/throw-result-poisoned-wrapper.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: iterator closed properly Expected SameValue(«0», «1») to `
- `built-ins/AsyncGeneratorPrototype/constructor.js` — `ibex3: uncaught exception: Test262Error: constructor should be an own property`
- `built-ins/AsyncGeneratorPrototype/return/return-state-completed-broken-promise.js` — `Test262:AsyncTestFailure:Test262Error: Test262Error: Expected rejection`

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 38 cases pass.
