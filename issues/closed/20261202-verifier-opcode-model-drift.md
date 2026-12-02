# The Lean verifier rejects compact call bytecode emitted and accepted by Rust

**Status:** Closed
**Resolution:** Add NewClosure1, Call0-Call3, and CallProp0 to Lean 4 Verifier/CoreIsa proofs and verify 256-opcode parity with Rust.
**Systems:** Formal verification, Bytecode, Compiler
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by compiling `function call(f){return f()} globalThis.fn=call;` with the default compiler. Rust `verify_function` accepts both functions. Evaluating `IbexFormal.Verifier.verifyStream` on the same instruction bytes and register counts in Lean accepts the entry and returns `false` for `call`, whose first instruction is `Call0`. The existing Lean workspace build succeeds.

`formal/IbexFormal/Verifier.lean:185` ends the call opcode table at `CallBuiltin`. `crates/ibex-bc/src/opcode.rs:99` defines `NewClosure1`, `Call0`–`Call3` and `CallProp0`. The structural soundness theorem requires `verifyStream = true`, so it gives no coverage for these compiler outputs. Bring decoding, widths and register layouts into agreement and compare both verifiers on the production opcode inventory.

Reviewed at `ce00904`.
