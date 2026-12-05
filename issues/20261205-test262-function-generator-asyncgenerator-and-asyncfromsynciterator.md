# test262: Function, Generator, AsyncGenerator, and AsyncFromSyncIterator edge cases

**Status:** Open
**Systems:** ibex-compile, ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 edge cases in bound constructor new.target chains, Function.prototype callability/prototype descriptors, Generator/AsyncGenerator prototype descriptors and broken-promise return() state transitions, and AsyncFromSyncIteratorPrototype abrupt wrapper closing.

Tracked deferred upstream `tc39/test262` cases: **16** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests


## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 16 cases pass.
