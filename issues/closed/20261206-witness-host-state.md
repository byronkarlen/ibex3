# Witness replay reports a pass when the expected host state is wrong

**Status:** Closed
**Resolution:** Verified expect.hostState against initial_host_state on empty-journal offline replays and rejected unverifiable non-null hostState on non-empty journals.
**Systems:** Verification, Replay
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06

A faithful witness for `return true;` with an empty journal and the correct boolean result passes `ibex3-verify replay --json` even when `expect.hostState` is the tagged string `{"t":"s","v":"different-host-state"}`. The stateless host ends at null. The CLI exits 0 with `"passed":true` and an empty findings list. A regression whose only observable failure is in host state can therefore be certified as fixed.

The witness format declares the final host state as an expectation. Offline verification constructs a stateless host and compares the result, error and optional fuel before returning success. [Witness contract](../llp/0018.000-verification-world-async-replay-and-minimization.rfc.md#L82) · [Offline verifier](../crates/ibex-verify/src/capture.rs#L69)

Compare the final host state when it can be reconstructed and report an unverifiable expectation when it cannot. Cover a witness with a matching result and mismatched state in both replay and regression export.

Reviewed at `9bce902`.
