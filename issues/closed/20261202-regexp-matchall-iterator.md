# String.matchAll returns an eager array without the iterator next method

**Status:** Closed
**Resolution:** Replaced eager array matchAll with a lazy RegExpStringIterator implementing .next(), [Symbol.iterator](), terminal exhaustion, and Unicode empty advances.
**Systems:** VM, RegExp, Iterators
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `const it='ab'.matchAll(/./g); console.log(typeof it.next,Array.isArray(it));`. ibex prints `undefined true`. Node prints `function false`. Calling `it.next()` fails in ibex and constructing the result costs a full scan even for a caller interested only in the first match.

`crates/ibex-vm/src/regexp_js.rs:499` constructs an array and loops over matches before returning it. Preserve matching state in the returned iterator, produce one match per `next()` and keep the exhausted state terminal. Exercise partial iteration and empty Unicode matches.

Reviewed at `ce00904`.
