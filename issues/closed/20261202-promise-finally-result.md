# Promise.finally discards the promise returned by cleanup

**Status:** Closed
**Resolution:** Updated Promise.prototype.finally to adopt and await Promise.resolve(onFinally()) before forwarding the original outcome or cleanup rejection.
**Systems:** VM, Promises
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `Promise.resolve(2).finally(()=>Promise.reject('cleanup')).then(v=>console.log('ok',v), e=>console.log('error',e))`. ibex prints `ok 2`. Node prints `error cleanup`.

`crates/ibex-vm/src/builtins_extra.rs:61` invokes cleanup, discards the result and immediately returns or throws the original outcome. The continuation must adopt the cleanup result and wait for it. A fulfilled cleanup preserves the original outcome, and failed cleanup rejects the returned promise. Check pending and rejected cleanup from both original states.

Reviewed at `ce00904`.
