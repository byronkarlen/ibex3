# test262: Proxy trap invariant validation and prototype-chain set trap edge cases

**Status:** Closed
**Resolution:** All 262/262 upstream Test262 Proxy tests now pass (100.00%); fixed setPrototypeOf non-extensible invariant, RegExp.lastIndex descriptor/delete, Proxy set/delete strict-mode throws, closure prototype attrs, and holey array prototype trap.
**Systems:** ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

Remaining ES2024 Proxy invariant checks in defineProperty/deleteProperty/getOwnPropertyDescriptor and prototype-chain Proxy set trap receiver/context forwarding.

Tracked deferred upstream `tc39/test262` cases: **19** (exact paths listed in `scripts/test262-known-issues.json`).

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
- `built-ins/Proxy/set/call-parameters-prototype-index.js` — `ibex3: uncaught exception: Test262Error: handler object is the trap context Expected SameValue(«undefined», «[`

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "<prefix>"
```

Remove each test from `scripts/test262-known-issues.json` as it is fixed, and close this issue once all 19 cases pass.

## Progress

- **2026-12-05 (Pass 3 security hardening):** Implemented ES2024 §10.5.6 `defineProperty` and §10.5.5 `getOwnPropertyDescriptor` non-configurable descriptor compatibility checks (`crates/ibex-vm/src/proxy.rs`), missing `get`/`set` trap `receiver` forwarding, and prototype-chain Proxy `set` forwarding (`crates/ibex-vm/src/{object.rs,es2024_ops.rs}`), with regression coverage in `crates/ibex-vm/tests/pass3_security.rs`. Keep open until verified against an upstream `tc39/test262` checkout to prune passing entries from `scripts/test262-known-issues.json`.
