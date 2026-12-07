# The proof audit self-test exercises copies of the production checks

**Status:** Closed
**Resolution:** Extracted shared scripts/proof_audit.py invoked by both scripts/verify-proofs.sh and scripts/verify-proofs.test.sh with real exit-status assertions.
**Systems:** Formal verification, Testing
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

Copying only `verify-proofs.test.sh` and `VERIFICATION.json` into an empty temporary tree is enough for the self-test to report that all its fixtures passed. The self-test defines its own Verus rejection pattern, Lean axiom parser and ledger comparison. A regression in the corresponding production checks can leave this test green. [Self-test checks](../scripts/verify-proofs.test.sh#L12) · [Production axiom audit](../scripts/verify-proofs.sh#L86) · [Production ledger checks](../scripts/verify-proofs.sh#L354)

Have the fixture tests invoke the same audit code as the normal proof run, either by extracting the shared checks or driving the existing entry point with controlled prover output. Keep the positive and negative fixtures and assert the production check's exit status.

Reviewed at `9bce902`.
