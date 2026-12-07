# Parenthesizing a template tag drops its method receiver

**Status:** Closed
**Resolution:** Unwrapped parenthesized and TS-wrapped tagged-template callees via unwrap_parens_and_ts in crates/ibex-compile/src/expr.rs and resumable.rs to preserve member receivers.
**Systems:** Compiler, Tagged templates
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Ran both tag forms with ibex3c/ibex3 and Node.

Both calls below returned `true` in Node. Ibex returned `true` and then `false`, so adding parentheses changed what the method received as `this`.

```js
const o = { tag() { return this === o } }
console.log(o.tag`x`, (o.tag)`x`)
```

The compiler at lines 792–810 looks for a member directly on the tag expression. The parenthesized case goes through value evaluation and loses the receiver. Preserve the member reference through grouping and check both named and computed tags. [Tagged-template compiler](../../crates/ibex-compile/src/expr.rs)
