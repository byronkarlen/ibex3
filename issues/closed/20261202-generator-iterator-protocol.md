# A generator exposes Symbol.iterator only when a source-text heuristic matches

**Status:** Closed
**Resolution:** Unconditionally install [Symbol.iterator] returning this on all lowered generator iterators
**Systems:** Compiler, Generators, Iterators
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `function* f(){yield 5} const i=f(); const key=Symbol['iterator']; console.log(typeof i[key]);`. ibex prints `undefined`. Node prints `function`. A consumer from another source file can encounter the same missing iterator method.

`crates/ibex-compile/src/generator.rs:212` decides whether generator instances are iterable by searching the source for `Symbol.iterator` or `...`. The emitter at line 317 installs the method conditionally. Every generator iterator must expose a callable `[Symbol.iterator]` returning itself, independently of consumer syntax.

Reviewed at `ce00904`.
