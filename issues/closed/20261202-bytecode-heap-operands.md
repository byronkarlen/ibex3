# Bytecode verification leaves heap operand types and capture layouts unproved

**Status:** Closed
**Resolution:** Add CFG type-state and closure upvalue-layout verification in verify_function for cells, closures, and PutOwnBySlot.
**Systems:** Bytecode, VM, Verification
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by reading the `.ibc` load and lazy-call path. `Vm::ensure_verified` marks a function executable after `verify_function` succeeds. The register checks in `crates/ibex-bc/src/verify.rs:201` and closure checks at `verify.rs:318` establish index bounds. The cell and upvalue handlers in `crates/ibex-vm/src/dispatch.c:1207` and `dispatch.c:1238` also require a particular heap cell kind and a matching capture layout. The verifier establishes neither invariant for the general instructions. The compiler normally supplies them, while the public loader also accepts independently produced artifacts.

Require the relevant operand and closure-layout invariants before performing a typed heap access, either through verification or checked dispatch. Cover rejection in verifier-only tests and preserve acceptance of compiler-generated closures. LLP 0001 §3.4 and LLP 0002 Target 2 describe this boundary.

Reviewed at `ce00904`.
