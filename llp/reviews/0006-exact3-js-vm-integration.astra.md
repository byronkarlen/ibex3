## Fundamental issues

1. **Host I/O needs an invocation that survives a turn.** If an export returns a pending `fetch()` promise, `call_stateless` must report `UnsettledMicrotask` and discard the realm that would receive the response. Give Exact3’s session driver a resumable invocation that owns the VM, pending operations, and retained buffers through settlement or cancellation. Keep `call_stateless` for exports that settle in one turn.

2. **The containment mapping leaves gaps in both hard limits.** A byte-bounded synchronous read can wait past the two-second deadline before the VM reaches another fuel check. A carrier can buffer response bytes before they become a heap-charged `ArrayBuffer`. Define which time and allocations count against each limit, require bounded or interruptible work on the VM thread, and reserve capacity before buffering. Make timely retirement under those conditions a release gate.

3. **Deterministic replay requires the host’s observed delivery order.** A fetch completion and a timer can arrive in opposite orders with the same seed, clock inputs, and response bytes. Define the session journal at the point where Exact3 delivers each outcome to JS. Capture the operation, visible result or error, and delivery turn, including cancellation. Prove it by replaying a recorded run offline, consuming recorded writes without issuing them again.

4. **The production `JsEngine` promises a compiler that mobile packaging excludes.** `compile_module` requires `ibex-compile`, while the release binary must omit it. A compiler-enabled test build can pass every carrier test and leave this contract unresolved. Give build and dev callers a compilation interface, and give production callers a verified-bytecode execution interface. Test the actual mobile release configuration with an independently built `.ibc` bundle.

5. **The flagship-app test comes after the default switch.** The rollout makes broad Web and ES coverage a prerequisite, yet schedules the first end-to-end runs of `caltrain` and `forma-workload` after the flip. Run those apps with an opt-in `ibex3` carrier on each target first. Use their module graphs, observable behavior, and whole-app performance to decide which compiler and Web features block cutover. Exercise rollback before retiring either incumbent.

## Open questions

| Question | Recommended direction | Confidence (0–100) |
|---|---|---:|
| 1. iOS cache and cookies | Yes to two explicit profiles. Keep the ephemeral, cache-off default for all three languages. Partition opt-in cache reuse by app, principal, and grant, and check authorization on cache hits. Give cookie and credential sharing separate grants. | 94 |
| 2. JS filesystem | Use promises for OS-backed filesystem operations. When a stateless export needs file contents, have Exact3 read them beforehand and pass the bytes as an argument. | 98 |
| 3. Web Core ownership | Put host-independent codecs, URL parsing, and Web value semantics in an opt-in `ibex3` crate. Keep live response bodies and transport cancellation wired to Exact3’s session driver. | 90 |
| 4. Stateless startup | Start with a precompiled `.ibc` prelude. Promote a build-specific frozen snapshot once independent restores can load different modules, bind the correct session’s grants and entropy stream, and improve end-to-end call latency on target phones. | 89 |