I'll read the RFC and the related rules, prior RFCs, and VM/compiler sources, then report only fundamental issues.The RFC's load-bearing claims are about GC compaction, realm slots, abort hooks, and class `[[Call]]`. I'll check those against the current VM and compiler.The Layer 0 substrate does not support the Web platform this RFC puts on it. Three of the load-bearing mechanisms contradict the VM that exists today.

**1. Brand slots are snapshot-safe. The Rust state they index is not.**

`web_slots: [Value; 6]` can be traced, relocated, and written into `IBS0`. The bytes, abort hooks, and `Blob` / `FormData` / `WebSocket` handles cannot. Those live in `Option<Box<dyn Any + Send>>` on `Vm`, which `visit_roots` does not see, `RealmTemplate` does not copy (it copies an explicit field list plus heap bytes and `ExternalPayload`s), and `save_snapshot` cannot serialize. The RFC also clears that box on `reset_from_template_with_root`.

That breaks pooled sessions. `Vm::new` with the default `lockdown: true` freezes `globalThis` before the caller runs, so `install()` cannot rebuild the tables after reset. The restored slots still point at the template's bridge objects and brand `WeakMap`s. Handle ids in those maps then index an empty table.

It also leaks. `clear_dead_weak_entries` only writes `SmallValue::EMPTY`. Nothing drops the `Arc` in the side table when the JS wrapper dies. Every `Blob` stays for the life of the session.

Keep the bytes in the swept `ExternalPayload` path that `RealmTemplate` and `IBS0` already copy. Keep host hooks in a concrete per-`Vm` table that reset recreates empty, matching the empty brand maps in the template. Reject snapshot and template capture while sockets or abort hooks are live, the same rule as `live_host_roots > 0`. Do not use `dyn Any` as realm state.

**2. The class-call fix does not match the compiler or the AOT frame.**

`class MyTarget extends EventTarget {}` is not `emit_super_call`. It is `compile_derived_empty_ctor`, which emits `Opcode::Call` and, unless the function uses `arguments`, forwards `max_ctor_arity` registers. That arity is the bundle-wide maximum of `new` argument counts and function parameter counts, not the argc of this call. The `arguments` path forwards through `apply`, which is also `[[Call]]`.

Rejecting `OP_CALL` on `FUNC_FLAG_CLASS_CTOR` therefore throws on every implicit subclass. `Headers.call({})` is fixed, and the RFC's own `extends` example breaks. Wiring `super()` to today's `ibex_slow_construct` is also wrong: that allocates a second object with the base's `prototype`, so `instanceof` fails. `super()` has to reuse the `this` that the outermost `new` already allocated. There is no `new.target` anywhere in the VM or compiler. Subclassing only works if that `this` is passed through.

`BuiltinId::CallArgc` on `CallFrame` does not fix cross-module `new Event()`. `arguments.js` already falls back to `params.length` when the per-module `ArgsState` side channel is absent, which is every cross-module call. The AOT path never stores argc. `emit.rs` writes an 8-byte pack over `fn_id` / `num_regs` / `dst_reg` / `call_len`, and the high byte is zero. `call_len` is the calling instruction's byte length for throw unwind, not an argument count. Fast leaves (`argc <= 3`) never push a callee frame at all, so a builtin that reads `fp->argc` sees the caller.

Thread the real argc through the interpreter, both AOT call emitters, and the fast-leaf ABI. Point both `super()` and `compile_derived_empty_ctor` at a this-preserving internal construct. Leave `call_len` alone.

**3. In-place `WeakMap` compaction, as written, corrupts the ephemeron table.**

`clear_dead_weak_entries` really does tombstone without shrinking `SmallValueArrayCell.len`, so brand maps scan dead slots forever. Compaction has to be the last step of that function, after the minor and major ephemeron fixpoints. Those loops walk `0..len` and install forwarded keys in place. Sliding entries during the fixpoint drops a value that is the only strong edge to another key.

The two fields are not the same unit. There is no `CollectionCell::size`. Live cardinality is `CellHeader.extra`, and GC does not decrement it today, so it is an insert count, not a live count. `ea.len` is a slot count, two slots per map entry. Setting both "to live count" makes `map_get` stop halfway through the surviving pairs. Private-brand lookup then fails for live objects. Compact to `live_entries * 2` slots, set `header.extra` to `live_entries`, and do it only after the fixpoint.

**4. One-shot `execute` cannot grant redirect hops, and off-thread host callbacks cannot touch the heap.**

`fn execute(&mut self, req, max_bytes) -> HttpResponse` returns the final response. `URLSession` follows redirects inside the carrier unless a per-hop delegate stops it. Checking `resp.url` before delivery still lets an intermediate origin receive the request, including `Authorization` and `Cookie`. `0006.002` already settled grant-before-cache and a turn-boundary journal. The carrier needs a single-hop execute. `ExactHttpHost` loops, and `exact-grants` runs on the next origin before that hop is sent.

The same confinement applies to `WebSocket` and stream pull. `Vm` is not `Sync`. `map_get` on `&Vm` is safe only because it does not allocate and does not run concurrently with GC. A `Mutex` around the hook table does not cover the cage. Socket and body callbacks may only enqueue journal events. The session thread drains them between turns, which is the model `0006.002` already specifies.
