# Discarded iterators and callbacks keep their targets alive for the lifetime of the VM

**Status:** Closed
**Resolution:** Tied BoundCallback, promise_settled, and combinator_remaining tracing and compaction to live NativeFn cells during major GC with snapshot consistency.
**Systems:** VM, Heap, Collections
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by running a host probe in a fresh VM. `for(let i=0;i<20;i++){[i].values();}` leaves no JS reference to any iterator or target. After the major collection performed by `save_snapshot`, `vm.roots.bound_callbacks.len()` is still `20`, up from `0`.

`crates/ibex-vm/src/collections.rs:505` registers an iterator target. `crates/ibex-vm/src/vm.rs:616` appends every registration, and the unconditional root walk at `vm.rs:353` visits every retained target even after the owning native function dies. Bound functions and promise resolver pairs also retain their captures. Repeating transient work in a long-lived realm grows both the registry and its reachable heap.

Tie tracing and reclamation of a callback record to live function cells, including any shared resolver state. After a major GC, discarded batches should release their targets while a surviving callback remains callable.

Reviewed at `ce00904`.
