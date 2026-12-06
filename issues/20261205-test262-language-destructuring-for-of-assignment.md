# test262: language destructuring, for-of, assignment, delete, and optional-chaining edge cases

**Status:** Open
**Systems:** ibex-compile, ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

75 of 81 tracked cases now pass (destructuring evaluation order, `IteratorClose`, strict-mode assignment/delete, `super` property order, `yield*` pass-through, lexical `new.target`, `await` monkey-patched promise, and `%AsyncIteratorPrototype%`). Only **6** cases remain tracked in `scripts/test262-known-issues.json`:

- **5 async-generator / `for-await-of` microtask tick-order cases** — subtle ES2024 `PromiseResolve` / microtask interleaving counts.
- **1 capsec non-goal case** — `async-arrow-function/prototype.js` uses `wellKnownIntrinsicObjects.js`, which invokes runtime `Function("return (async function(){}).constructor")()` (`eval`/`Function` disabled per `rules/NOT-DOING.md`).

## Remaining Tracked Tests (6)

- `language/expressions/async-arrow-function/prototype.js` — `wellKnownIntrinsicObjects.js` calls runtime `Function(...)`
- `language/statements/async-generator/return-undefined-implicit-and-explicit.js` — microtask tick count on implicit vs explicit `return undefined`
- `language/statements/async-generator/yield-star-return-then-getter-ticks.js` — microtask tick order for `yield*` `.return()` thenable getter
- `language/statements/for-await-of/ticks-with-async-iter-resolved-promise-and-constructor-lookup.js` — `for await` resolved-promise tick count / constructor lookup
- `language/statements/for-await-of/ticks-with-async-iter-resolved-promise-and-constructor-lookup-two.js` — `for await` resolved-promise tick count / constructor lookup
- `language/statements/for-await-of/ticks-with-sync-iter-resolved-promise-and-constructor-lookup.js` — `for await` sync-iter resolved-promise tick count / constructor lookup

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "for-await-of/ticks"
```
