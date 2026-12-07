# A native async launch error can abort the embedding process

**Status:** Closed
**Resolution:** Dropped RefCell mutable borrow before release_pending_resources on invoke_async launch failure in NativeModuleHost.
**Systems:** Native ABI, VM
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06

When a native module's `invoke_async` callback returns a nonzero status, the runtime tries to release the operation and reject its JS promise. The successful `if let` keeps the `RefMut` from `self.state.borrow_mut()` alive through the body. Inside that body, `release_pending_resources` takes another mutable borrow of the same cell. This panics even with no pinned native handles. Release builds use `panic = "abort"`. [Launch failure branch](../crates/ibex-native-abi/src/runtime.rs#L1000) · [Resource release](../crates/ibex-native-abi/src/runtime.rs#L1043)

Remove the pending entry in a separate statement so its borrow ends before cleanup. Add a native callback fixture that declines to launch, then check that the promise rejects, the pending count returns to zero, and the same VM can run another operation. Found by tracing the error path.

Reviewed at `9bce902`.
