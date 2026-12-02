# Number-to-string formatting uses Rust’s exponent thresholds

**Status:** Open
**Systems:** VM, Strings, Numbers
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `console.log(String(1e21),String(1e-7))`. ibex prints `1000000000000000000000 0.0000001`. Node prints `1e+21 1e-7`.

`crates/ibex-vm/src/string.rs:434` falls back to Rust display formatting. Use the ECMAScript number-to-string representation for the shortest round-tripping value, including exponent notation outside the decimal range. Check boundary exponents, signs and call sites that convert numbers into property keys or serialized text.

Reviewed at `ce00904`.
