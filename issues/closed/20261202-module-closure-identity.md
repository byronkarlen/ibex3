# Loading a second module makes existing closures call the second module’s code

**Status:** Closed
**Resolution:** Stored loaded modules in Vm::modules keyed by ClosureCell.module_id, guarded fast closure dispatch on cur_module_id, and persisted the module table in IBS0 v4 snapshots.
**Systems:** VM, Bytecode, Snapshots
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by running the public CLIs. Compile A containing `globalThis.a=function(){return 11;}` and B containing `globalThis.b=function(){return 22;}`. Save A with `ibex3 a.ibc --save-snapshot a.ibs`. Restoring with `ibex3 --load-snapshot a.ibs --call a --print-result` prints `11`. Adding `b.ibc` to that restore command prints `22` for `a`. B never assigns `a`.

`crates/ibex-vm/src/vm.rs:955` replaces the sole function and constant tables while the realm retains A’s closures. `vm.rs:1198` resolves their function indices against the current module. Associate live frames and closures with their defining module for as long as they can execute, or reject an unsupported replacement before changing VM state. Cover sequential loads and the restored-then-load entry point.

Reviewed at `ce00904`.
