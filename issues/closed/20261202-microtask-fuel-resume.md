# Fuel exhaustion can drop a microtask and report successful completion

**Status:** Closed
**Resolution:** Added resumable microtask-drain turn states in fuel.rs and pausable drain_microtasks_stepped so fuel exhaustion never drops jobs or misreports completion.
**Systems:** VM, Fuel, Promises
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by running `Vm::run_module_stepped` on `globalThis.done=0; queueMicrotask(()=>{globalThis.done=1}); queueMicrotask(()=>{globalThis.done=2});`. With fuel `2`, the VM returns `Completed`, the queue is empty and `done` is `1`. With fuel `1`, it returns `Err(BudgetExceeded)`, leaves one queued job and `resume_with_fuel(8)` reports `no paused execution to resume`. With fuel `3`, `done` reaches `2`.

At `crates/ibex-vm/src/promise.rs:307`, draining charges and removes a job before its callback has run. The childless callback path discards its call error at `promise.rs:319`. At `crates/ibex-vm/src/fuel.rs:104`, draining is outside the resumable bytecode state. The turn needs to distinguish executing bytecode, draining jobs, paused and complete. Resume must finish every queued effect exactly once and only then return `Completed`.

Reviewed at `ce00904`.
