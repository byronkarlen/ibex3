# Intl.NumberFormat loses currency affixes and the negative-zero sign

**Status:** Closed
**Resolution:** Routed NaN and ±Infinity through apply_style for currency/percent affixes and preserved negative-zero sign in Intl.NumberFormat::format.
**Systems:** Intl, Number formatting
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

An `en-US` currency formatter for USD produces `NaN`, `∞` and `$0.00` for `NaN`, `Infinity` and `-0` respectively. Node produces `$NaN`, `$∞` and `-$0.00` for the same calls. Applications using the requested currency style lose the currency marker on exceptional values and can misreport a signed amount.

Nonfinite values return before the currency formatting path, and the finite sign calculation explicitly excludes zero. Apply the resolved style to the nonfinite number representation and preserve the sign bit of zero. Cover the three values in currency formatting and the corresponding percent cases. [Number formatter](../crates/ibex-intl/src/lib.rs#L275)

Reviewed at `9bce902`.
