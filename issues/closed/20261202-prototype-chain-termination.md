# Prototype updates accept cycles and lookup stops early on valid deep chains

**Status:** Closed
**Resolution:** Added direct and indirect prototype cycle rejection (TypeError) in set_prototype_of and removed the depth-64 walk cap from prototype lookup, has, and instanceof.
**Systems:** VM, Objects
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with `const a={}; Object.setPrototypeOf(a,a)`. ibex accepts the assignment. Node throws `TypeError`. For a valid chain, `let p={x:7}; for(let i=0;i<70;i++)p=Object.create(p); console.log(p.x)` prints `undefined` in ibex and `7` in Node.

`crates/ibex-vm/src/object.rs:421` installs the requested prototype without rejecting a cycle. The walks at lines 633 and 836 give up at depth 64. Reject cycles at mutation time and continue ordinary lookup to the real end of an acyclic chain. Cover direct and indirect cycles and a long valid chain.

Reviewed at `ce00904`.
