# test262: Proxy trap invariant validation and prototype-chain set trap edge cases

**Status:** Open
**Systems:** ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 Proxy invariant checks in defineProperty/deleteProperty/getOwnPropertyDescriptor and prototype-chain Proxy set trap receiver/context forwarding.

Tracked deferred upstream `tc39/test262` cases: **20** (exact paths listed in `scripts/test262-known-issues.json`).

## Representative Failing Tests

- `built-ins/Proxy/defineProperty/targetdesc-not-compatible-descriptor.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Proxy/defineProperty/targetdesc-not-configurable-writable-desc-not-writable.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Proxy/defineProperty/trap-is-missing-target-is-proxy.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Proxy/deleteProperty/trap-is-missing-target-is-proxy.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Proxy/deleteProperty/trap-is-null-target-is-proxy.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Proxy/deleteProperty/trap-is-undefined-target-is-proxy.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Proxy/get/trap-is-undefined-receiver.js` — `ibex3: uncaught exception: Test262Error: Expected SameValue(«[object Object]», «[object Object]») to be true`
- `built-ins/Proxy/getOwnPropertyDescriptor/resultdesc-is-not-configurable-not-writable-targetdesc-is-writable.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Proxy/getOwnPropertyDescriptor/trap-is-missing-target-is-proxy.js` — `ibex3: uncaught exception: Test262Error: prototype should be an own property`
- `built-ins/Proxy/getPrototypeOf/instanceof-custom-return-accepted.js` — `ibex3: uncaught exception: Test262Error: Expected true but got false`
- `built-ins/Proxy/getPrototypeOf/instanceof-target-not-extensible-not-same-proto-throws.js` — `ibex3: uncaught exception: Test262Error: Expected a TypeError to be thrown but no exception was thrown at all`
- `built-ins/Proxy/set/call-parameters-prototype-index.js` — `ibex3: uncaught exception: Test262Error: handler object is the trap context Expected SameValue(«undefined», «[`

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 20 cases pass.
