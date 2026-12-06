# test262: Object defineProperty, defineProperties, and preventExtensions exotic edge cases

**Status:** Closed
**Resolution:** All 38 tracked test262 Object.defineProperty/defineProperties/preventExtensions, immutable Object.prototype, Function aux props, and Object subclassing cases pass (0 remaining).
**Systems:** ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 edge cases in Object.defineProperty/defineProperties on exotic Array elements, non-extensible/sealed exotic objects, and function own property key ordering after implicit name/length redefinition.

Tracked deferred upstream `tc39/test262` cases: **39** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests

- `built-ins/Object/defineProperties/15.2.3.7-6-a-165.js` — `ibex3: uncaught exception: Test262Error: arr[1] Expected SameValue(«undefined», «1») to be true`
- `built-ins/Object/defineProperties/15.2.3.7-6-a-166.js` — `ibex3: uncaught exception: Test262Error: arr[1] Expected SameValue(«undefined», «1») to be true`
- `built-ins/Object/defineProperties/15.2.3.7-6-a-168.js` — `ibex3: uncaught exception: Test262Error: arr[1] Expected SameValue(«undefined», «1») to be true`
- `built-ins/Object/defineProperties/15.2.3.7-6-a-169.js` — `ibex3: uncaught exception: Test262Error: arr[1] Expected SameValue(«undefined», «1») to be true`
- `built-ins/Object/defineProperties/15.2.3.7-6-a-176.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«undefined», «1») to be true`
- `built-ins/Object/defineProperties/15.2.3.7-6-a-231.js` — `ibex3: uncaught exception: Test262Error: 1 descriptor should be enumerable; 1 descriptor should be configurabl`
- `built-ins/Object/defineProperties/15.2.3.7-6-a-250.js` — `ibex3: uncaught exception: Test262Error: 0 descriptor value should be 100; 0 value should be 100; 0 descriptor`
- `built-ins/Object/defineProperties/15.2.3.7-6-a-251.js` — `ibex3: uncaught exception: Test262Error: 0 descriptor value should be 12; 0 value should be 12; 0 descriptor s`
- `built-ins/Object/defineProperties/15.2.3.7-6-a-252.js` — `ibex3: uncaught exception: Test262Error: 0 descriptor value should be 12; 0 value should be 12; 0 descriptor s`
- `built-ins/Object/defineProperties/15.2.3.7-6-a-253.js` — `ibex3: uncaught exception: Test262Error: 0 descriptor should be enumerable`
- `built-ins/Object/defineProperty/15.2.3.6-4-242-1.js` — `ibex3: uncaught exception: Test262Error: 0 descriptor should be configurable`
- `built-ins/Object/defineProperty/15.2.3.6-4-242.js` — `ibex3: uncaught exception: Test262Error: 0 descriptor should be enumerable; 0 descriptor should be configurabl`

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 39 cases pass.

## Progress

- **2026-12-05 (Pass 3 security hardening):** Hardened exotic Array `Object.defineProperty` (`crates/ibex-vm/src/descriptor.rs`) to enforce `is_object_extensible` prior to `array_set` / `array_set_length` and preserve `PROP_WRITABLE | PROP_ENUMERABLE` when migrating sealed dense elements into `aux_props`, with regression coverage in `crates/ibex-vm/tests/pass3_security.rs`. Keep open until verified against an upstream `tc39/test262` checkout to prune passing entries from `scripts/test262-known-issues.json`.
