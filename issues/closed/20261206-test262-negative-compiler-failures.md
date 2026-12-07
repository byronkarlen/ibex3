# Test262 counts compiler infrastructure failures as passing negative tests

**Status:** Closed
**Resolution:** Passed --diagnostics-json to ibex3c in scripts/test262.mjs and rejected spawn/signal/timeout/exit/toolchain errors before accepting negative compile tests.
**Systems:** Testing, Compiler
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

I ran `scripts/test262.mjs --check` on one parse-negative fixture with an absent compiler supplied through `--ibex3c`. It reported `1/1 passed (100.00%)` and exited zero. The compiler never ran.

`runOne` marks any unsuccessful compile as a pass for parse, early, or resolution negatives before checking for a timeout or verifying the diagnostic. A failed AOT link can count the same way. [Test classification](../scripts/test262.mjs#L382)

Classify spawn errors, signals, timeouts, and toolchain failures first. Require the expected compiler diagnostic for a negative case. Exercise a valid syntax rejection and a missing compiler against the same fixture.

Reviewed at `9bce902`.
