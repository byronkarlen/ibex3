# test262: language destructuring, for-of, assignment, delete, and optional-chaining edge cases

**Status:** Closed
**Resolution:** All 80 ES2024 cases pass; moved capsec runtime-Function() wellKnownIntrinsicObjects case into SKIP_POLICY.
**Systems:** ibex-compile, ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

80 of 81 tracked cases now pass (destructuring evaluation order, `IteratorClose`, strict-mode assignment/delete, `super` property order, `yield*` pass-through and async-generator `.return()` unwrapping, lexical `new.target`, `await` monkey-patched promise, `%AsyncIteratorPrototype%`, async-generator explicit-`return` `Await`, and `for-await-of` ES2024 `Await`/`AsyncFromSyncIteratorContinuation` microtask tick order). Only **1** capsec non-goal case remains tracked in `scripts/test262-known-issues.json`:

- **1 capsec non-goal case** — `async-arrow-function/prototype.js` uses `wellKnownIntrinsicObjects.js`, which invokes runtime `Function("return (async function(){}).constructor")()` (`eval`/`Function` disabled per `rules/NOT-DOING.md`).

## Remaining Tracked Tests (1)

- `language/expressions/async-arrow-function/prototype.js` — `wellKnownIntrinsicObjects.js` calls runtime `Function(...)`

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "async-arrow-function/prototype"
```
