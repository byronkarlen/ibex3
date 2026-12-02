I'll read the rules and the architectural-weaknesses research, then check only the claims that look load-bearing.The research note treats seven items as structural ceilings. I'll check the heap, ISA, compiler, and seam code those claims rest on.## Fundamental issues

**1. `GcScope` / `Root<'scope, T>` does not fit this VM.** Rooting is a real bug class (`issues/20261202-native-arguments-moving-gc.md`: unrooted `Vec<Value>` across `alloc_gc`). The proposed API is the wrong fix. Builtins re-enter through `Vm::call_value` (`builtins.rs`, `collections.rs`, `slow.rs`) while roots must stay live. They already do that with integer handle indices (`push_root` / `root_at` / `pop_roots` in `vm.rs`), because a moving collection rewrites the handle stack and frame registers, not Rust locals. A root that borrows `&mut GcScope` cannot be held across a call that needs `&mut GcScope`. The proposal's `scope.reload` escape is the same "refresh after GC" discipline it claims to remove. It also leaves the other root table alone: `bound_callbacks` is appended and traced for the life of the realm (`vm.rs`), which is the open retention bug in `issues/20261202-native-callback-retention.md`.

Do this instead. Make `Handle` a `Copy` index newtype. Allocating and JS-calling APIs accept and return handles only. Stamp a debug epoch in `alloc_gc` so a raw `Value` captured before the call asserts if it is used after. Trace callback records from the function cell that owns them. Keep RAII truncation of the handle stack. Skip a lifetime-branded scope.

**2. Source-to-source lowering is the compiler ceiling, and a new SSA IR aimed at V8 is the wrong replacement.** `modules.rs` links a graph by concatenating source. `async_fn.rs` rewrites text and re-parses up to 64 times. Class, generator, and arguments lowering do the same kind of rewrite. Spans move, so `Error.prototype.stack` and feature interactions (`super` in async methods, `arguments` in default-parameter scopes) get worse with every feature. `ibex-compile` already has a label-based bytecode IR (`ir.rs`). The ES2024 lowerers never target it.

Stage B then treats the 1.5×–4× gap to V8 and Bun on object-heavy benchmarks as an architectural hole. The product bar in `rules/RULES.md` and `rules/NOT-DOING.md` is ≤ 1.0× Hermes, already beaten at 2.15× geomean, and hot compute that still misses belongs in Rust. AOT already does the specializations that pay: unboxed counted loops and `Uint8Array` vectorization (`loop_opt.rs`), pure-leaf inlining, inline `Pic4` (`emit.rs`, LLP 0004). Further monomorphization emits more guarded C per callsite. LLP 0004 also spills every register at every safepoint. Whole-program AOT of that shape is how an iOS binary grows, which is the constraint that kept a JIT off the doing-list. Small AOT binaries at 925–1,077 KiB do not measure a real module graph.

Do this instead. Lower async, generators, and classes into the existing IR with the original `Span` on each instruction. Keep shipping bytecode as the default artifact. Leave polymorphic object code on `Pic4`. AOT only the loops that already specialize.

**3. Pause-bounded incremental GC is the wrong collector, and two of its premises are already false.** `gc.rs` already runs a WeakMap/WeakSet ephemeron fixpoint on minor and major collections, with a regression test in `ibex-heap`. Payloads over 16 KiB already sit on an external list, outside the semispace. The default heap cap is 64 MiB. LLP 0001 settled stop-the-world collection. There is no measured major-GC pause on a 50–200 MiB Exact3 heap behind the 16.6 ms claim. A SATB (snapshot-at-the-beginning) barrier plus Immix-style evacuation would land on the C dispatch and AOT safepoint paths that currently win boot time and RSS, and it would fight fuel determinism and relocatable snapshots.

Do this instead. Leave the collector stop-the-world. Treat any remaining ephemeron or large-object hole as a bug. Add `WeakRef` only when a workload needs it. Keep `FinalizationRegistry` out: it fights deterministic snapshots.

**4. Generating shared C fast-path bodies from an ISA spec fights the AOT model.** Interpreter dispatch and `emit.rs` are supposed to differ: the interpreter decodes bytecode, AOT constant-folds slot, IC index, and template id so Clang can see a straight-line trace. One C template either becomes a function call, which defeats that, or a macro parameterized by "constant versus register," which is worse to debug than the drift it removes. The 1,488/1,500 and 1,493/1,500 line counts are this repo's own cap, and generated files are already exempt. Opcode drift is real (`20261202-verifier-opcode-model-drift.md`). Body generation is a larger surface than that drift.

Do this instead. One declarative table emits the opcode enum, lengths, verifier operand shapes, and `dispatch_abi.h` constants. Exhaustiveness plus a parity test lock `dispatch.c`, `emit.rs`, and `CoreIsa.lean` to that table. Hand-write the fast paths.

**5. The missing ceiling is the shipping artifact, not Intl, CDP, or a proof pipeline.** None of the seven items decides whether Exact3 ships `.ibc` or whole-program GNU C11 linked into the app. `rules/NOT-DOING.md` makes binary size co-equal with speed, and the iOS story is a 710 KiB VM delta. `emit.rs` compiles every function, and every safepoint materializes the whole frame. That choice dominates debugger work, V8-chasing specialization, and Xcode integration. Intl, a Chrome DevTools Protocol surface, and a Kani/Alive2/Aristotle pipeline do not.

Do this instead. Decide bytecode-default, selective AOT, and put a text-size budget next to the Hermes time budget before any of items 4, 6, or 7.

## What to do with the seven

| Item | Action | Why |
|---|---|---|
| #1 Rooting | Re-scope. Still first. | The bug class is real. The lifetime API is not. Independent of the compiler work. |
| #3 Stage A, desugaring only | Re-scope and pull forward, in parallel with #1. | This is the compiler ceiling. It does not depend on `isa-gen`. It unblocks real stack lines. |
| #2 ISA spec | Re-scope. After those two. | Tables, constants, exhaustiveness, Lean parity. No C bodies. |
| #3 Stage B, SSA and type specialization | Cut. | Chases V8 past the Hermes bar and spends the binary-size budget. |
| #4 Intl and dynamic `import()` | Cut from this program. | Feature work. OS `Intl` does not belong on the Contract seam. `import()` needs Exact3's bundler contract, which this repo does not have. The static linker is enough for a bundled embed. |
| #5 Phase 1, LOS and ephemerons | Cut as a project. | Already in `gc.rs`. File a bug only where a test still fails. |
| #5 Phase 2, incremental major GC | Cut. | Unmeasured, contradicts the settled stop-the-world collector, taxes the hot path. |
| #6 Inspector, CDP, heapsnapshot | Cut. | The fuel-slice boundary is already the profiler seam. CDP is a second product. |
| #7 Code-level proof pipeline | Merge the parity slice into re-scoped #2. Cut the rest. | LLP 0002 already bounds proofs to the kernel and keeps them off the 60-second gate. |

Priority for this round: re-scoped #1, re-scoped Stage A, narrow #2. Then stop.

## Trap checks

**#1 `GcScope` ergonomics.** A lifetime-scoped root is the wrong shape here, not an ergonomic variant of the right one. Re-entrant `call_value` needs roots that are `Copy` and live across an exclusive borrow of the VM. Handle indices already match that. `Cell` stack roots (`!Unpin`, not returnable, painful for argument slices) fit worse. A lint over raw `Value` is a useful backstop and is not a substitute for making `Handle` the only type those APIs accept.

**#2 C templates versus a narrower header.** Shared fast-path templates do not pay for themselves. AOT's win is compile-time constants and straight-line C, which a shared interpreter template removes or hides. Stop at a shared opcode table and a conformance test that every opcode is implemented on both sides.

**#3 Full SSA versus bytecode or AOT specialization.** Most of the remaining polymorphic gap should stay on inline `Pic4` plus the loop specializer that already exists. Bytecode-level or PGO-guided monomorphization inside `ibex-aot` can tighten a monomorphic callsite later, under a text-size budget. A full SSA rewrite of `ibex-compile` is not required to delete source-text desugaring, and TypeScript annotations are not a sound closed-world proof.
