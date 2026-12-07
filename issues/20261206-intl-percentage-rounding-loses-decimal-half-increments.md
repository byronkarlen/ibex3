# Percent formatting rounds ordinary decimal ties down and can turn finite values into infinity

**Status:** Open
**Systems:** Intl, Number formatting
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Units, clocks and coordinates · Numeric narrowing, Unicode slicing and escaping
**Verification:** Compared the compiled Intl-enabled CLI with Node's en-US formatter.

Format 0.145, 0.285 and 1.005 using percent style and zero fractional digits. Ibex printed 14%, 28% and 100%. Node printed 15%, 29% and 101%, consistent with the configured decimal rounding rule. Percent formatting also turned the finite input `1e307` into an infinity value.

Lines 309–330 multiply a binary64 value by 100 before converting it to the decimal formatter. Scale the decimal representation itself. Check half increments, finite large values and the negative counterparts. [Intl formatter](../crates/ibex-intl/src/lib.rs)
