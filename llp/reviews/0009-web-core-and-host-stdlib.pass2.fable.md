**Verdict: not ready to implement as written.** The settled direction (1B/2A/3A, AOT JS classes, per-VM hooks) is right, but five issues remain; the first three are in the Rust↔JS bridge and clock lifecycle. I could not read `exact3/` (outside the working directory, access denied), so the §6 claims about `http.rs` and `fs_bridge.rs` are unverified.

1. **The per-VM `HostRoot` bridge cannot coexist with `RealmTemplate` (§1, §2, §5).**
   - Capture refuses live host roots (`crates/ibex-vm/src/realm_template.rs:245`), and reset wipes them (`crates/ibex-vm/src/realm_template.rs:651`).
   - The documented flow is install → lockdown → capture → reset per request (`README.md:129`), and LLP 0006.002 bakes profiles into the prelude template.
   - So either capture fails, or after the first reset Rust has no handle for `register_abort_hook`, `is_signal_aborted`, `make_immutable_headers` or `extract_header_pairs`.
   - Fix: add a template-captured, relocated realm slot, following the `bound_callbacks` precedent (`crates/ibex-vm/src/realm_template.rs:351`, `:623`). Keep the hook table in a per-`Vm` extension cleared by reset and drop. That also removes `vm_id`, the global mutex, and the three undecided cleanup mechanisms in §2.

2. **The host helpers cannot "preserve the existing signature" while calling a JS bridge helper (§2).**
   - Both take `&Vm` today (`crates/ibex-web-core/src/abort.rs:84`, `:113`); `call_value` needs `&mut Vm` (`crates/ibex-vm/src/vm.rs:1171`).
   - Running JS there makes them moving-GC points, so raw `Value`s held by callers go stale. They would also consume fuel and can throw.
   - `is_signal_aborted -> bool` has no error channel, so a budget failure reads as "not aborted".
   - Fix: keep them non-executing. Have a native bridge function record each signal in a private WeakMap reachable only from the realm slot, and read it with `map_get`, which already takes `&Vm` (`crates/ibex-vm/src/collections.rs:271`).

3. **The clock origin is latched from a clock that reset does not own (§4).**
   - Reset never touches `host_env`, while `host_env_mut()` is the documented way to set the replay clock (`crates/ibex-vm/src/vm.rs:1083`).
   - A pooled shell therefore latches `time_origin_ms` from the previous session's clock. `performance.now()` and `Event.timeStamp` become `T_new − T_old`, or stay pinned at 0, and `timeOrigin` leaks the prior tenant's time. The result depends on pool history, so replay diverges.
   - A VM created with the default `System` clock and then switched to `Fixed` or `Callback` has the same problem.
   - Fix: make the latch part of the clock contract: reset takes the env, or the origin latches lazily on first read, or a `set_host_clock` re-latches. Add an acceptance test that reuses one shell across two `Fixed` clocks.
   - Also reconcile or delete the existing `__ibex_now_ms` global (`crates/ibex-vm/src/builtins.rs:108`), which returns epoch milliseconds under `Fixed`.

4. **`execute_bounded` defaulting to `execute` "for backward compatibility" breaks a binding rule and fails open (§6).**
   - `rules/RULES.md:57` bans compat shims before 1.0.
   - Any carrier that does not override it keeps buffering without a limit, so the pre-allocation budget fix is opt-in.
   - Fix: replace `execute` with a required `max_bytes` parameter, and have the host check the returned length.

5. **"Real `new` checks" is false in `ibex-compile` (§1, §3); lowest severity.**
   - Classes lower to plain closures (`crates/ibex-compile/src/class.rs:167`), and `super()` is an ordinary call with `this` (`crates/ibex-compile/src/class.rs:697`). I found no `new.target` or class-constructor flag in the compiler or VM.
   - So `EventTarget.call(obj)` and `Headers.call(obj)` succeed and stamp the class's private brand on any object. Bare `EventTarget()` throws only incidentally, from `PrivateBrandInit` on a non-object.
   - The security fix still holds if the RFC states one invariant: authority-bearing private state is never initialised by a publicly callable constructor. That means a lexical token checked before `super()` for `AbortSignal`, with the `Headers` guard and `isTrusted` set only via the bridge.
   - Re-initialising an existing instance is already rejected (`crates/ibex-vm/src/modules_rt.rs:555`).

**Confidence:** high on 1 and 2, which are verified in source. Medium-high on 3, where the reset and `host_env` behaviour is verified but the session's ordering is not. Medium on 4 and 5. All five are fixable inside this RFC without reopening a fork. With 1–3 resolved I would be about 85% confident it is ready.
