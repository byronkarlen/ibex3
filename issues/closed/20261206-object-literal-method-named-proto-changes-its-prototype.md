# A method named __proto__ changes the new object's prototype

**Status:** Closed
**Resolution:** Excluded method definitions and shorthand properties from special __proto__ [[SetPrototypeOf]] lowering in crates/ibex-compile/src/aggregate.rs and resumable.rs.
**Systems:** Compiler, Object literals
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Compared own-property and prototype identity in Ibex and Node.

For `const o={__proto__(){return 12}}`, Ibex returned false for both `Object.hasOwn(o,"__proto__")` and `Object.getPrototypeOf(o)===Object.prototype`. Node returned true for both. A method definition is an ordinary own property. Only the non-computed colon form has special object-literal prototype semantics.

The branch at lines 180–196 selects on the key spelling without excluding method definitions. Include the property form in that decision and cover both a method and a colon-form initializer. [Object-literal lowering](../../crates/ibex-compile/src/aggregate.rs)
