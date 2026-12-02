# Ordinary property loads skip getters on objects and class instances

**Status:** Closed
**Resolution:** Implemented PROP_ACCESSOR pair-cell storage and getter/setter dispatch with receiver propagation across own/inherited lookups without PIC data caching, enabling ES module live bindings.
**Systems:** VM, Object descriptors, Conformance
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified with `let n=0; const o={get x(){n++;return 7}}; const v=o.x; console.log(typeof v,n);`. ibex prints `undefined 0`. Node prints `number 1`. An accessor defined with `Object.defineProperty` and a class getter return `undefined` through the same normal runtime entry point. The compiler’s accessor test passes because `crates/ibex-compile/src/es2024_tests.rs:39` executes the bytecode in its JS oracle.

This also breaks ordinary named module imports. Compile a library with `export const q=7` and an entry with `import {q} from './lib.mjs'; console.log(q)`. ibex prints `undefined` and Node prints `7`. A re-export gives the same result with the import declaration in either position. The linker implements its namespace bindings with getters at `crates/ibex-compile/src/modules.rs:311`.

`crates/ibex-vm/src/builtins_extra.rs:162` stores getter/setter functions on separate hidden keys and puts `undefined` in the public slot. The ordinary load at `crates/ibex-vm/src/object.rs:490` returns that slot directly. Inline caches also treat it as data. Carry accessor identity through own and inherited lookups, invoke accessors with the correct receiver and verify side effects and exceptions in `ibex3` itself.

Reviewed at `ce00904`.
