# The module linker accepts missing named exports and exposes ambiguous star exports

**Status:** Closed
**Resolution:** Resolve ES module exports statically in modules.rs, rejecting missing/ambiguous imports and omitting ambiguous star exports from namespaces
**Systems:** Compiler, ES modules
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified with actual `.mjs` files loaded through `ibex3c` and Node. Given `dep.mjs` containing only `export const present=1`, an entry using `import {missing} from './dep.mjs'; console.log(missing)` compiles and prints `undefined` in ibex. Node raises a link-time `SyntaxError`. When an intermediate module star-exports two independent libraries that both define `x`, ibex lists `x` in its namespace and Node omits it.

`crates/ibex-compile/src/modules.rs:197` translates a named import into a property read without checking that the dependency exports the name. The first-wins star merge at line 282 loses ambiguity between distinct bindings. Resolve the graph before executing module bodies, distinguish competing bindings from duplicate paths to the same binding, and reject missing or ambiguous named imports before top-level side effects.

Reviewed at `ce00904`.
