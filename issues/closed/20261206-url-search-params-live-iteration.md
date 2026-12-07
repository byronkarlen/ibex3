# URLSearchParams iterators return entries that have been deleted

**Status:** Closed
**Resolution:** Switched URLSearchParams iterators and forEach to read the live backing pair list at the current index on each step.
**Systems:** Web core, URLSearchParams
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

Create `new URLSearchParams("a=1&b=2&a=3")`, take its `entries()` iterator, consume the first pair and delete `"b"`. The next pair in ibex3 is `["b","2"]`. Node returns the surviving `["a","3"]`.

Iterator construction copies the pairs into a separate array and `next()` advances through that copy. The `forEach` path also copies the list before invoking callbacks. Iteration should read the current list at its current index so edits during iteration are observable. Test removal and appending between calls to `next()` and from a `forEach` callback. [Iterator construction](../crates/ibex-web-core/src/url_api.rs#L397) · [Iteration](../crates/ibex-web-core/src/url_api.rs#L996)

Reviewed at `9bce902`.
