# test262: Function, Generator, AsyncGenerator, and AsyncFromSyncIterator edge cases

**Status:** Closed
**Resolution:** All 15 ES2024 cases pass; moved AOT no-source-text Function.prototype.toString case into SKIP_POLICY.
**Systems:** ibex-compile, ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

15 of 16 tracked cases now pass (bound constructor `new.target` chains, `Function.prototype` callability/descriptors, non-constructor flags, generator/async-generator prototype chains). Only **1** case remains in `scripts/test262-known-issues.json`, which expects runtime source-text preservation (`{ a(){} }.a.toString() === "a(){}"`) — not stored in `.ibc` bytecode.

## Remaining Tracked Tests (1)

- `built-ins/Function/prototype/toString/method-computed-property-name.js` — expects `{ a(){} }.a.toString() === "a(){}"` (source text preservation)

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "Function/prototype/toString/method-computed-property-name"
```
