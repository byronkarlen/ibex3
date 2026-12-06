# Panel Review — LLP 0016 Sub-RFCs (Pass 2, astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -s read-only -m gpt-6-astra -c model_reasoning_effort="max"`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel RFC review (`skills/panel/SKILL.md`, Pass 2, HEAD `162063e`)

---

**Still needs reshape — confidence: 96/100.**

1. **0016.000, 0016.002, 0016.003: the existing native hooks cannot implement the promised shared async scheduler and faithful replay.**

   [0016.000:71](/Users/ccheever/projects/ibex3/llp/0016.000-verification-world-async-replay-and-minimization.rfc.md:71) presents this as an adapter over existing `NativeHostHooks`. But at HEAD:
   - `ReplayOk` immediately creates a fulfilled promise; `ReplayErr` immediately creates a rejected one ([runtime.rs:860](/Users/ccheever/projects/ibex3/crates/ibex-native-abi/src/runtime.rs:860)).
   - `on_async_settled` receives the operation’s declaration ID, without the individual invocation token. Concurrent calls to the same operation cannot be correlated reliably with their settlements ([runtime.rs:1207](/Users/ccheever/projects/ibex3/crates/ibex-native-abi/src/runtime.rs:1207)).
   - `poll_replay_events` supplies native events, not deferred async completions ([runtime.rs:116](/Users/ccheever/projects/ibex3/crates/ibex-native-abi/src/runtime.rs:116)).

   **Why fundamental:** the proposed adapter cannot reproduce settlement timing or explore concurrent native-call orders. Consequently, the shared foundation would work for agent tools while giving different semantics for the Exact3 native path—the central gap this revision intends to close.

   **Change:** explicitly include a native async API extension in 0016.000’s first deliverable: carry a stable invocation ID through admission and completion, provide a deferred replay decision, and let the shared scheduler deliver identified native completions with the correct microtask-drain policy. Extend `HostModel` beyond `register_tools` to supply native operations. Require a round-trip test with two concurrent calls to the **same native operation**, reversed completion order, and an intervening timer before building downstream native DST/diff support.

2. **0016.002: the revised crash mechanism still does not guarantee a cut immediately after commit.**

   [0016.002:79](/Users/ccheever/projects/ibex3/llp/0016.002-host-schedule-dst-fault-sweep-and-protocol-oracles.rfc.md:79) claims that `ToolError::Denied` plus `vm.set_fuel_budget(0)` makes the crash uncatchable. At HEAD, [`set_fuel_budget`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/fuel.rs:34) changes the remaining-budget fields; it neither clears the active dispatch slice nor latches exhaustion. [`budget_exhausted`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/fuel.rs:67), which `end_turn_if_spent` consults, does **not** test whether that budget equals zero. The denial can therefore enter guest exception handling before execution actually stops.

   **Why fundamental:** crash-restart verification depends on preserving exactly the durable prefix through commit *c*. Allowing guest `catch`/`finally` or further work tests exception recovery instead of the claimed crash boundary and can invalidate migration conclusions.

   **Change:** synchronously request abort on an installed `InterruptHandle` inside the committing host callback, then return immediately. HEAD already checks and latches that abort **after the callback returns**, before returning to guest execution ([host.rs:1227](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/host.rs:1227)); this avoids waiting for another fuel slice. At an idle settlement boundary, stop the driver directly. Require tests proving that neither `catch` nor `finally` executes, no subsequent capability runs, and persisted state contains exactly the selected commit prefix.
