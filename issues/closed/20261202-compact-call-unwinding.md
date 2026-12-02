# An exception from a three-byte Call0 can miss its caller’s catch handler

**Status:** Closed
**Resolution:** Recorded exact call instruction byte length (call_len) per CallFrame for Call/Call0/Call1/Call2/Call3/CallProp0/Construct so unwinding lands at the exact call PC.
**Systems:** VM, Bytecode, Exceptions
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified through `ModuleBuilder`, `verify_function` and `Vm::run_module`. The caller creates a closure, protects exactly its `Call0` at byte range `[5,8)`, and has a catch handler that returns `42`. The callee throws `7`. Both functions pass verification. Running the module returns `Err(Thrown("7"))`. The handler should return `42`.

`crates/ibex-vm/src/dispatch.c:1312` saves the return address three bytes after `Call0`. `crates/ibex-vm/src/slow.rs:1067` subtracts a fixed four bytes for every caller, consulting offset 4 outside this protected range. Preserve the call-site address or recover a PC inside the actual calling instruction for every call form. Test catches beginning and ending exactly at variable-width calls.

Reviewed at `ce00904`.
