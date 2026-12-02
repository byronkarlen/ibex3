# Array destructuring reads numbered properties and calls slice on arbitrary iterables

**Status:** Closed
**Resolution:** Lower array binding and assignment destructuring via the iterator protocol with elisions, rest, and IteratorClose
**Systems:** Compiler, Destructuring, Iterators
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `const [a,b]=new Set([3,5]); console.log(a,b)`. ibex prints `undefined undefined`. Node prints `3 5`. `const [a,...rest]=new Set([8,9])` throws in ibex while Node produces `8` and `[9]`.

`crates/ibex-compile/src/pattern.rs:36` and line 86 lower array binding and assignment patterns using index reads. The rest helper at line 73 calls `.slice`. Consume the input’s iterator for both pattern forms, including elisions and rest. An iterator that supplies more elements than the pattern consumes should receive the required close.

Reviewed at `ce00904`.
