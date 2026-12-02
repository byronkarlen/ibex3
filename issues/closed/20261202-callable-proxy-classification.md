# Callable proxies are classified as objects and silently skipped by promise handlers

**Status:** Closed
**Resolution:** Added unified proxy::is_callable (handling nested and revoked proxies) and ProxyCell aux flag used in typeof, AOT, Promise, RegExp, Array HOFs, bind, and descriptors.
**Systems:** VM, Proxies, Promises
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `const x=new Proxy(v=>v*2,{}); console.log(typeof x); Promise.resolve(2).then(x).then(console.log);`. ibex prints `object` then `2`. Node prints `function` then `4`.

`crates/ibex-vm/src/promise.rs:49` admits only closure and native-function cells. The `typeof` classification in `crates/ibex-vm/src/slow.rs` and the callable check in `crates/ibex-vm/src/regexp_js.rs:674` also narrow the set of callable values. The VM’s call dispatcher already handles proxies. Use the same callable-target semantics at each consumer and distinguish proxies over ordinary objects.

Reviewed at `ce00904`.
