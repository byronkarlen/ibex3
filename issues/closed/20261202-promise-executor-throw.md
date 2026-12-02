# An executor exception escapes new Promise and bypasses first-resolution semantics

**Status:** Closed
**Resolution:** Consumed handled DISPATCH_THROW in new Promise and routed executor exceptions through the original one-shot reject callback.
**Systems:** VM, Promises, Exceptions
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified with `new Promise(()=>{throw 9}).catch(e=>console.log('caught',e))`. ibex exits with uncaught `9` before the handler runs. Node prints `caught 9`. With `const r=Promise.withResolvers(); const out=new Promise(resolve=>{resolve(r.promise);throw 9}); out.then(console.log,console.log); r.resolve(7);`, Node prints `7` and ibex again exits with uncaught `9`.

`crates/ibex-vm/src/promise.rs:353` catches `call_value`’s error and directly rejects the promise. `crates/ibex-vm/src/vm.rs:1349` returns the exception from nested dispatch while the throw status remains visible to the outer dispatch in `dispatch.c:40`. Consume the handled exception at the native call boundary and pass it to the executor’s original reject function so a prior resolution keeps ownership. Exercise both cases.

Reviewed at `ce00904`.
