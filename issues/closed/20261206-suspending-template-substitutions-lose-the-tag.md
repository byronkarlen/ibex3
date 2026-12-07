# A tagged template loses its callee when a substitution suspends

**Status:** Closed
**Resolution:** Added Lower::resumable_tagged_template in crates/ibex-compile/src/resumable.rs to spill tag callee, receiver, template object, and substitutions across await/yield in VM and AOT.
**Systems:** Compiler, Async functions and generators, AOT
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Incomplete walks and dirty propagation · Dropped plumbing
**Verification:** Compared Node with interpreter and native AOT builds containing both await and yield.

Given a tag that returns its numeric substitution plus one, an async function that evaluates the tagged template with `await 4` in the substitution rejects with TypeError. Node returns 5. A generator using `yield` in the same position also loses its tag. A simple named tag is sufficient.

The resumable walker recognizes the suspension. Tagged-template lowering holds the callee, receiver and earlier values in transient registers across evaluation of later substitutions. Preserve those values as part of the suspended expression and check successful completion in both execution modes. [Suspension walker, lines 93–95](../../crates/ibex-compile/src/resumable.rs) · [Tag lowering, lines 815–858](../../crates/ibex-compile/src/expr.rs)
