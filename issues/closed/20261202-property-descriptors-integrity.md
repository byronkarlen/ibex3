# Property definitions lose descriptor flags and seal freezes writable data properties

**Status:** Closed
**Resolution:** Implemented full ECMAScript descriptor flag preservation and validation in Object.defineProperty/getOwnPropertyDescriptor and separated Object.seal/isSealed from Object.freeze/isFrozen.
**Systems:** VM, Object descriptors
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified with `const x={}; Object.defineProperty(x,'a',{value:7}); console.log(Object.keys(x).join(','),Object.getOwnPropertyDescriptor(x,'a').writable,delete x.a);`. ibex lists `a` and prints `true true`. Node lists no keys and prints `false false`. Separately, seal `{a:1}` and assign `a=2`. ibex reads `1` and reports `Object.isFrozen(x)` as true. Node reads `2` and reports false.

`crates/ibex-vm/src/builtins_extra.rs:145` writes the value or accessors without honoring the descriptor flags. Descriptor queries synthesize their answer and `ObjectSeal` at line 311 delegates to freezing. Preserve and enforce per-property attributes across definition, enumeration, redefinition, deletion, sealing and freezing. Include existing writable properties when testing seal.

Reviewed at `ce00904`.
