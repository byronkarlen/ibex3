# The JavaScript REPL skips module initialization for empty named imports

**Status:** Closed
**Resolution:** Distinguished empty named import {} from nonempty type-only import specifiers in crates/ibex-repl/src/transform.rs so side-effect modules still load.
**Systems:** REPL, Module loading
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

Given a module containing `globalThis.reviewSetup = 7;`, running `ibex3-repl --js -e 'import {} from "./setup.mjs"; console.log(globalThis.reviewSetup)'` prints `undefined` for the property. The equivalent side-effect import in ibex3 and both forms in Node print `7`. JavaScript still loads and evaluates the module when the named import list is empty.

The REPL transformer uses the same early return for an empty specifier list and a nonempty list containing only TypeScript type specifiers. Preserve the runtime import for the empty-list case and cover both forms alongside the type-only case. [REPL import transformation](../crates/ibex-repl/src/transform.rs#L447)

Reviewed at `9bce902`.
