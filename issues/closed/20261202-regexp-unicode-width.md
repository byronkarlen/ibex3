# Unicode RegExp atoms consume half a supplementary character

**Status:** Closed
**Resolution:** Added Unicode code-point decoding, advancement, and backtracking across Dot, Class, shorthands, and quantified ops in /u mode.
**Systems:** VM, RegExp, Strings
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `console.log(/^.$/u.test('😀'), /./u.exec('😀')[0].length)`. ibex prints `false 1` and Node prints `true 2`. The length of a JS match string remains measured in UTF-16 code units even though the Unicode-mode atom consumes one code point.

`crates/ibex-vm/src/regexp_exec.rs:503` and line 520 consume one code unit for `Dot` and `Class`. Quantified variants in the same dispatch loop also advance by unit. Use Unicode-aware decoding and advancement consistently where the pattern has Unicode semantics. Cover matches, captures, quantified forms and the existing non-Unicode behavior.

Reviewed at `ce00904`.
