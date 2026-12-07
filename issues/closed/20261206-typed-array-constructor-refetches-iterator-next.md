# Typed-array construction can truncate an iterable by fetching next again

**Status:** Closed
**Resolution:** Captured iterator.next once on iterator acquisition in crates/ibex-vm/src/collections.rs::collect_iterable_with_method and invoked that cached method on every step.
**Systems:** VM, Typed arrays, Iterator protocol
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Mutation after handoff · Self-aliasing, cycles and mutation during iteration
**Verification:** Compared the interpreter and native AOT with Node using a two-element iterable.

Supply `new Uint8Array(iterable)` with an iterator whose original `next` yields 2, then 4, while installing a replacement `next` on its first invocation. Node constructed `[2,4]`. Both Ibex execution modes stopped at `[2]`. A getter that returns the same method was also read three times instead of once.

The constructor delegates to the collection loop, which resolves `next` on every iteration. Capture the next method when acquiring the iterator and keep calling that method with the iterator as receiver. [Typed-array constructor, lines 730–735](../../crates/ibex-vm/src/typed_array.rs) · [Iterator loop, lines 1005–1013](../../crates/ibex-vm/src/collections.rs)
