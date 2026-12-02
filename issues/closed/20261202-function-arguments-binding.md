# Functions read the global arguments property in place of their own arguments

**Status:** Closed
**Resolution:** Lower implicit arguments bindings for functions, arrows, constructors, async functions, and generators across suspension
**Systems:** Compiler, Calls, Generators
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `function f(x){return arguments[0]} console.log(f(8))` and `function f(x){return arguments.length} console.log(f(8))`. ibex prints `undefined` in both cases. Node prints `8` and `1`. A generator using `yield arguments[0]` also yields `undefined` when called with `8`, including when the first `.next()` receives a different value.

`crates/ibex-compile/src/lower.rs:325` resolves local declarations, `globalThis`, and `undefined`, then falls through to a global read. The call lowering has no implicit arguments binding. Preserve the invoked function’s argument list, lexical capture by arrows, and the generator invocation’s arguments across suspension.

Reviewed at `ce00904`.
