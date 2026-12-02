# The opt-in eval build still rejects every Function constructor call

**Status:** Closed
**Resolution:** Wired Function(...) / new Function(...) to the opt-in eval compiler hook gated on --features eval and --allow-eval while preserving default capability-safe denial.
**Systems:** VM, CLI, Optional features
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified by building `ibex-cli` with the `eval` feature, compiling `try{console.log(Function('return 7')())}catch(e){console.log(e.name,e.message)}`, and running the bytecode with `--allow-eval`. The result is `TypeError Function constructor is disabled in capability-safe mode`. LLP 0003 §4 describes an opt-in constructor that returns the function, which would produce `7` here.

`crates/ibex-vm/src/builtins.rs:1077` returns the same error unconditionally. `crates/ibex-cli/src/main.rs:114` installs a compiler hook for the feature and the adjacent `eval` path consults it. Align the advertised opt-in contract with the shipped implementation and verify the feature/grant combinations, including default denial.

Reviewed at `ce00904`.
