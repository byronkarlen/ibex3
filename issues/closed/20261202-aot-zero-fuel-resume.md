# The standalone AOT driver repeatedly resumes with zero fuel and never completes

**Status:** Closed
**Resolution:** Reject --step-fuel 0 before execution in ibex_aot_main instead of looping forever on zero fuel grants.
**Systems:** AOT runtime, Fuel, CLI
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with a standalone AOT binary that calls one function returning `7`. A step size of `1` prints `7`, reports one pause and exits. With `--step-fuel 0`, a bounded run timed out before producing output.

`crates/ibex-vm/src/aot_rt.rs:161` accepts zero as a step size. At line 188 the driver immediately retries every `OutOfFuel` with that same zero grant. `Vm::resume_with_fuel` preserves the paused state when no fuel is available. Reject a zero step size before running, or surface the pause to a caller that can provide a positive grant. Check zero and one on the same small program.

Reviewed on the native AOT branch at `f6fa802`.
