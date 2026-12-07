# Object spread calls an existing setter instead of defining the copied property

**Status:** Closed
**Resolution:** Added non-privileged BuiltinId::CopyDataProperties (574) using CreateDataPropertyOrThrow and lowered object spread in aggregate.rs and resumable.rs to it across VM, AOT, and Lean proofs.
**Systems:** Compiler, Object literals
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Ran the same source through ibex3c/ibex3 and Node.

For `let n=0; const o={set total(v){n++}, ...{total:12}}`, the expression `[n, o.total, Object.getOwnPropertyDescriptor(o,"total").writable]` produced `[1, undefined, undefined]` in Ibex. Node produced `[0,12,true]`. Ordinary options merging can run user code and lose the supplied value.

Object-literal spread lowers to a call to `Object.assign` at lines 213–220. Assignment invokes the target setter. Object spread must create an own data property for each enumerable source key. The resumable compiler has the same lowering at line 1326. Exercise both compilation paths with an own setter followed by a spread. [Literal compiler](../../crates/ibex-compile/src/aggregate.rs) · [Resumable compiler](../../crates/ibex-compile/src/resumable.rs)
