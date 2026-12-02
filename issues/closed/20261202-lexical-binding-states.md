# Lexical bindings allow reads before initialization and writes to const

**Status:** Closed
**Resolution:** Track lexical TDZ uninitialized state for locals and cells and throw TypeError on writes to const bindings
**Systems:** Compiler, Lexical bindings
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified two function-local cases. `function f(){try{let y=x;let x=2;return y}catch(e){return e.name}}` returns `undefined` in ibex and `ReferenceError` in Node. `function f(){const a=1;try{a=2;return a}catch(e){return e.name}}` returns `2` in ibex and `TypeError` in Node.

At `crates/ibex-compile/src/lower.rs:325` and line 349, reads and writes lower to ordinary moves or cell loads/stores. Line 385 initializes block cells with ordinary `undefined`. Track uninitialized, initialized mutable and initialized immutable bindings separately. Exercise both plain locals and captured bindings. An explicitly initialized `let x=undefined` must remain readable.

Reviewed at `ce00904`.
