# Own-key enumeration drops arrays’ properties and misorders integer keys

**Status:** Closed
**Resolution:** Added shared OrdinaryOwnPropertyKeys ordering (canonical array indices ascending then insertion order) and array element/extra-property enumeration across Object.keys/values/entries/getOwnPropertyNames, Reflect.ownKeys, and JSON.stringify.
**Systems:** VM, Objects, Arrays, JSON
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `const a=[3,4]; a.z=9; console.log(Object.keys(a).join(','),Object.entries(a).length)`. ibex reports an empty key list and zero entries. Node reports `0,1,z` and three entries. On `JSON.stringify({b:0,2:0,1:0,a:0})`, ibex preserves `b,2,1,a` while Node emits `1,2,b,a`.

`crates/ibex-vm/src/builtins.rs:103` only enumerates ordinary object cells for keys, values and entries. `crates/ibex-vm/src/shape.rs:155` enumerates ordinary key slots by insertion order even for array-index names. Give the relevant builtins a shared view of present own enumerable keys, with integer indices ascending first and the other string keys in insertion order. Check arrays with holes and named properties as well as ordinary objects.

Reviewed at `ce00904`.
