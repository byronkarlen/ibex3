# BigInt views and Atomics accept strings that BigInt rejects

**Status:** Closed
**Resolution:** Routed BigInt64Array/BigUint64Array, DataView.setBigInt64/Uint64, Atomics, and BigInt.asIntN/asUintN string parsing through parse_js_string_to_bigint.
**Systems:** VM, TypedArrays, Shared Memory
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

Assigning `"1_0"` or `"-0x1"` to a `BigInt64Array` element writes `10n` or `-1n` in ibex3. The same happens with `DataView.setBigInt64` and opt-in `Atomics.store`. Node throws `SyntaxError` in all three APIs. Ibex3's own `BigInt(string)` constructor already rejects both inputs.

The view and Atomics conversions call `BigIntVal::parse_str`, which also accepts source-literal syntax. Route string inputs through the existing JS string parser and propagate conversion failure before writing. Check that the destination retains its previous value after a rejected conversion. [JS string parser](../crates/ibex-vm/src/coerce.rs#L175) · [TypedArray](../crates/ibex-vm/src/typed_array.rs#L495) · [DataView](../crates/ibex-vm/src/dataview.rs#L141) · [Atomics](../crates/ibex-shared-mem/src/atomics.rs#L182)

Reviewed at `9bce902`.
