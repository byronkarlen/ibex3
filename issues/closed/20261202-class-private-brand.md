# Reading a private field on an unbranded receiver returns undefined

**Status:** Closed
**Resolution:** Use per-class Symbol keys and WeakSet/constructor brand checks for private fields, methods, and private-in
**Systems:** Compiler, Classes
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `class A{#n=1; read(x){return x.#n}} const a=new A(); try{console.log(a.read({}))}catch(e){console.log(e.name)}`. ibex prints `undefined` and Node prints `TypeError`.

`crates/ibex-compile/src/class_lower.rs:69` assigns a string key to each private declaration and the rewrite at line 311 emits property access without a receiver-brand check. Preserve class-specific private identity and validate the receiver on access. Cover instances, unrelated ordinary objects and declarations with the same spelling in different classes.

Reviewed at `ce00904`.
