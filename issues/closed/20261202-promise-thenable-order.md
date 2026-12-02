# Promise resolution invokes a thenable before the current job finishes

**Status:** Closed
**Resolution:** Enqueued thenable .then invocation as an async PromiseResolveThenableJob preserving one-shot resolver state and property-read ordering.
**Systems:** VM, Promises
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by running `let order=''; const t={then(resolve){order+='T';resolve(3)}}; Promise.resolve(t).then(v=>console.log(order,v)); order+='S';`. ibex prints `TS 3`. Node prints `ST 3`. User code runs reentrantly before the caller of `Promise.resolve` regains control.

`crates/ibex-vm/src/promise.rs:160` retrieves `then` and invokes it inline. Read the property during resolution, enqueue the invocation as a promise job, and preserve the resolving pair’s one-shot state. Check both the ordering and the final value with a thenable that performs an observable action.

Reviewed at `ce00904`.
