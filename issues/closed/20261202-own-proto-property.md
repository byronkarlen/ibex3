# Reading an own __proto__ data property returns the prototype

**Status:** Closed
**Resolution:** Prioritized own-property lookup before inherited Object.prototype.__proto__ accessor semantics for reads, writes, and deletion.
**Systems:** VM, Objects, JSON
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `const o=JSON.parse('{"__proto__":7}'); console.log(Object.keys(o).join(','),o.__proto__)`. ibex lists `__proto__` but returns `[object Object]`. Node both lists the key and returns `7`. Defining an own data property of that name with `Object.defineProperty` also returns the wrong value.

`crates/ibex-vm/src/object.rs:486` handles this spelling before ordinary own-property lookup. Respect an own data property, then apply the inherited accessor through the usual prototype semantics. Check reads before and after creating or removing an own property on the same receiver.

Reviewed at `ce00904`.
