# LLP 0004: Ahead-of-Time (AOT) Native Compilation for ibex3

**Type:** RFC
**Status:** Active
**Systems:** Compiler, VM, Bytecode, Heap, CapSec, AOT
**Author:** Charlie Cheever
**Date:** 2026-12-02
**Revised:** 2026-12-02 (Finalized after three-family blind panel review by Claude, Gemini, and Codex `gpt-6.2-astra`: mandatory `-ffp-contract=off` and no fast-math; complete `fp->regs` materialization at every safepoint with `ETAG_UNDEFINED` initialization; `entry_fp` boundary + single-frame `ibex_slow_find_handler_in_frame` unwinding + nested-frame `DISPATCH_BUDGET` OSR exit; native `aot_depth` stack guard; `f64_to_u64` canonical NaN re-boxing; fuel-chunked vectorizable loops.)
**Related:** LLP 0000, LLP 0001, LLP 0002, LLP 0003

## Summary

`ibex3`'s bytecode interpreter already beats Hermes on **21/21** canonical benchmarks (1.05×–7.54× faster, 8.0× smaller binary at 0.87 MiB, 2.5×–3.2× lower RSS) and beats Bun/Node on cold boot, `j3-json-1m`, and `j6-marked`. However, on tight compute loops (`m-loop`, `j1-*`, `j7-u8-16m`) and dense call microbenchmarks (`m-call*`), any bytecode interpreter hits a fundamental 5×–10× ceiling against JIT engines (Bun/JSC and Node/V8) due to per-instruction dispatch and register-file memory traffic.

Because iOS forbids writable-executable JIT pages and `rules/NOT-DOING.md` explicitly routes hot compute to **AOT compilation** (not a runtime JIT), this RFC specifies **`ibex-aot`** — a Static-Hermes-style ahead-of-time native compiler that lowers verified `.ibc` bytecode modules directly to native machine code linked against `ibex-vm`'s existing runtime, GC, shapes, 4-entry PICs, deterministic fuel, and capability-security invariants.

## Goals & Non-Goals

### Goals
1. **iOS-safe, zero-JIT native speed:** Reach **V8/Bun-class execution speed** (5×–15× faster than the `ibex3` interpreter, approaching or beating Bun/Node V8) on hot JS/TS loops, polymorphic object kernels (`j1-*`), `Uint8Array` loops (`j7-u8-16m`), and call-heavy code (`m-call*`, `j4-schema`, `j5-gen`), with zero runtime code generation.
2. **100% ABI, GC, fuel, and capability-security parity:** AOT-compiled functions share `VmState`, `CallFrame`, `Pic4`, `ShapeTable`, `Heap` (generational copying GC with write barriers), deterministic resumable fuel (`fuel_budget_left`), exception handling, and `HostCap`/`lockdown_intrinsics` with the `.ibc` interpreter — **zero semantic divergence** and **zero duplicate runtime code**.
3. **Transparent mixed-mode execution:** AOT functions and interpreted `.ibc` functions call each other seamlessly in both directions (closures, recursion, callbacks, native built-ins, `eval` when enabled). Hot Exact3 modules can be AOT-compiled into the app binary while OTA-shipped modules run on `.ibc`.
4. **Small code footprint & fast build times:** Emitted native code stays compact (keeping AOT binaries tiny compared to Bun/Node) and compiles cleanly on Linux x86-64, macOS arm64, iOS arm64, and Android arm64.

### Non-Goals
- No runtime JIT or dynamic machine code emission.
- No separate runtime library or incompatible object/GC layout for AOT code.
- No requirement for TypeScript type annotations to be sound for memory safety — all optimizations either stay sound under JS semantics (e.g. NaN-boxed guards, shape/PIC checks, TypedArray header guards) or deopt cleanly to the exact `ibex_slow_*` helper.

## Architectural Forks (for Panel Review)

### Fork 1: Codegen Backend — C99 via Clang (`-O3`) vs. Cranelift vs. LLVM IR
- **Option A (Proposed): `.ibc` → C99 source compiled by Clang (`-O3`)** sharing `crates/ibex-vm/src/dispatch_abi.h` verbatim.
  - *Pros:* Zero new multi-megabyte compiler-backend crate dependencies (keeps `ibex3c` fast and small); instant world-class x86-64 + arm64 register allocation, loop vectorization (AVX2/NEON auto-vectorizing `j7-u8-16m`!), inlining, and LTO with `ibex-vm`; automatic iOS/macOS/Android/Linux toolchain support; debuggable with standard Clang UBSan/ASan and `lldb`; directly reuses `dispatch_abi.h` inline helpers (`pack_sv`, `unpack_sv`, `check_write_barrier`, `Pic4`, `VmState`).
  - *Cons:* Requires a C compiler (Clang/GCC) at AOT build time (already required for iOS/Rust native builds anyway; not needed at runtime).
- **Option B: Direct Cranelift object emission (`cranelift-object`).**
  - *Pros:* Pure Rust AOT toolchain without invoking `clang`.
  - *Cons:* Adds ~50 crates and ~8 MiB to `ibex3c`; weaker loop auto-vectorization and scalar optimization than Clang `-O3`; must manually mirror every C struct offset/ABI helper.
- **Option C: Emit LLVM IR text/bitcode.**
  - *Pros:* Full LLVM optimization power.
  - *Cons:* Brittle across LLVM versions, verbose to emit cleanly compared to C99, loses `dispatch_abi.h` header sharing and Clang UBSan diagnostics.

### Fork 2: Register Allocation & Precise GC Rooting in AOT Functions
`ibex-heap` is a **moving generational copying collector** (`collect_minor` / `collect_major` relocate nursery and old-gen cells and update every root in `VmRoots::reg_stack` across `[0..active_frames]`).
- **Option A (Proposed): Scalar C locals `uint64_t r0..rN` + GC-safepoint spill/reload to `fp->regs[i]` (with liveness filtering).**
  - Each bytecode register lives in a C local `uint64_t r{i}` (and for proven-numeric registers, an unboxed `double d{i}` or `int32_t i{i}`!), letting Clang keep hot loop variables in hardware CPU registers (`xmm`/`d` and GPRs) with ZERO stack memory loads/stores inside hot loops!
  - Before any **GC safepoint** (slow-path call `ibex_slow_*`, `pack_sv` that may allocate a `BoxedDouble`, nursery overflow, or JS call), the AOT function spills **only live potentially-pointer registers** into `fp->regs[i]` and reloads them after the safepoint returns (also refreshing `cage = vm->cage_base`).
  - Pure numeric loops (`m-loop`, `j7-u8-16m`, numeric inner loops of `j1-*`) have **zero GC safepoints**, so `fp->regs` is never touched inside the loop!
  - `VmRoots::visit_roots` traces `fp->regs[0..fp->num_regs]` identically for interpreted and AOT frames — **zero shadow-stack or stackmap machinery required**.
- **Option B: Keep all AOT registers directly in `fp->regs[i]`.**
  - *Pros:* Trivial emitter; always rooted.
  - *Cons:* Every loop iteration aliases memory through `uint64_t *regs`; Clang cannot prove `regs` doesn't alias `cage` without aggressive `restrict` and still reloads across any helper call.
- **Option C: Custom LLVM GC stackmaps / Rust shadow stack.**
  - *Pros:* Avoids explicit spill code.
  - *Cons:* Massive complexity, LLVM-only, breaks C portability.

### Fork 3: Interpreter ↔ AOT Interop & Calling Convention
- **Proposed design:** Extend `FuncExecMeta` (in `abi.rs` and `dispatch_abi.h`) with a nullable native function pointer:
  ```c
  typedef int32_t (*IbexAotFn)(VmState *vm, CallFrame *fp);
  ```
  - When `FuncExecMeta::aot_fn != NULL`:
    - `dispatch.c`'s `L_call` pushes `CallFrame *nxt` as usual, sets `vm->fp = nxt`, invokes `fm->aot_fn(vm, nxt)`, and on `DISPATCH_OK` reads the return value from `vm->ret_val` (or `nxt->regs[0]` / return out-param), restores `fp`, and continues!
    - Inside an AOT function calling another AOT function:
      - **Direct static call** (when callee `fn_id` is statically known and non-escaping, e.g., top-level/module function declarations that are never reassigned): call `ibex_aot_fn_{id}(vm, nxt)` directly — Clang can even **inline small callees (`m-call0..3`)** or pass arguments directly in registers!
      - **Indirect closure call**: inspect `CELL_CLOSURE` -> `fn_id` -> if `fm->aot_fn != NULL`, call `fm->aot_fn(vm, nxt)` directly in C without re-entering `dispatch.c`; otherwise call `ibex_dispatch_frame(vm, nxt)` to run interpreted bytecode!
  - **Module registration:** An AOT-compiled C unit embeds the module's `.ibc` bytes (constants, strings, shapes, exception tables, fallback bytecode) AND exports `ibex_aot_register_module(VmState *vm)` which binds each function's `fm->aot_fn` pointer. Standalone mode (`ibex3c --aot foo.js -o foo_bin`) links the generated `.o` directly with `libibex_vm.a` to produce a single tiny native binary!

### Fork 4: Hot-Path Lowering & Safe Speculative Specializations
What should `ibex-aot` lower aggressively in Phase 1?
1. **Unboxed numeric SSA / loop variables:** For registers known numeric via `.ibc` typed opcodes (`LoadI8`, `LoadConst`, `AddN`, `SubN`, `MulN`, `DivN`, `IncN`, `DecN`, `BitAndI8N`, `IncAndJLessN`, `JLessN`, `JLessEqN`), hoist `double` (or `int32_t` for integer loop counters) directly in C locals and emit native IEEE-754 / integer arithmetic with zero NaN-boxing/unboxing per iteration!
2. **Loop-hoisted TypedArray / `PackedDouble` bounds & pointer guards:** Before a tight loop accessing `ta[i]` (`GetByVal`/`PutByVal` on a loop-invariant receiver), check `(ov & PTAG_MASK) == PTAG_OBJECT && kind == CELL_TYPED_ARRAY && aux == Uint8` once outside the loop (or hoist `data_ptr` + `byte_len` across safe iterations), enabling Clang `-O3` to **auto-vectorize `j7-u8-16m` into AVX2/NEON**!
3. **Inline 4-entry `Pic4` & direct bump-pointer allocation:** Lower `GetById`, `PutById`, `NewObjectWithBuffer`, `NewArray`, `NewArrayWithBuffer`, `NewClosure`, and `NewCell` as inline C fast paths identical to `dispatch.c`, letting Clang specialize constant `slot`, `ic_idx`, `tmpl_id`, `nuv`, and `cap` at compile time!
4. **Deterministic fuel & resumability:**
   - On backward branches and calls, decrement local `uint32_t budget` and call `ibex_aot_refill_budget(vm, fp, &budget)` on zero.
   - *Design question for panel:* Should AOT functions support mid-function **pause/resume (`OutOfFuel`)** via a resume-pc switch table at safepoints, or should `fuel_enabled == true` with finite budget fall back cleanly to the `.ibc` interpreter (while keeping deterministic fuel accounting when paused only at turn/call boundaries or via safepoint switch)?
   - **Proposed:** Emit a lightweight safepoint-ID resume switch **only** when `vm->fuel_enabled` triggers `DISPATCH_OUT_OF_FUEL` (checking a single cold branch on `refill_budget`), OR even simpler: on `DISPATCH_OUT_OF_FUEL` inside AOT, spill all live `r0..rN` to `fp->regs`, set `fp->saved_ip = &fm->code[bc_pc]` (the EXACT `.ibc` bytecode offset!), and return `DISPATCH_OUT_OF_FUEL` so **`resume_with_fuel()` seamlessly resumes in the bytecode interpreter from the exact bytecode PC** (OSR exit to interpreter)! That gives **100% resumable fuel AND zero resume-switch bloat in AOT code**!

## Phased Delivery & Gates

- **Phase A (Core `ibex-aot` crate + CLI + interop):**
  - New workspace crate `crates/ibex-aot/` (`.ibc` -> C99 transpiler for every `.ibc` opcode, liveness-based GC safepoint spilling, unboxed numeric loop lowering, inline PIC/allocation fast paths, OSR-to-interpreter fuel pause/resume, exception handler dispatch via `ibex_slow_find_handler`).
  - `FuncExecMeta::aot_fn` hook in `abi.rs`, `dispatch_abi.h`, `dispatch.c`, and `vm.rs`.
  - `ibex3c --aot <in.js|ts> -o <out_bin>` (and `--emit-c <out.c>` for inspection/iOS Xcode integration).
- **Phase B (Verification & Benchmarks):**
  - **Differential parity:** Run ALL **39/39** tests in `tests/conformance.mjs` in AOT mode against Node, plus `IBEX_GC_STRESS=1` and Clang UBSan on generated AOT C code!
  - **Benchmarks on `expo-build-450a` & `arm64`:** Benchmark `ibex3-aot` alongside `ibex3` (bytecode), Hermes, QuickJS-ng, Bun, and Node across all 21 workloads — targeting **Bun/V8-class throughput** on `j1-*`, `j7-u8-16m`, `m-loop`, `m-call*`, and `j4-schema`, while keeping binary size `< 1.2 MiB` and peak RSS at `ibex3`'s 3–10 MiB level!

## Settled Decisions (Post Blind Panel)

All three blind reviewers (Claude, Gemini, Codex `gpt-6.2-astra`) converged on the same core architecture and surfaced six P0 invariants that bind the implementation:

1. **Backend (Fork 1A — GNU C11 + Clang):** Emit GNU C11 sharing `dispatch_abi.h` verbatim. Compile hot functions with `-O3 -ffp-contract=off -fno-fast-math` (mandatory so arm64 FMA cannot diverge from IEEE-754 JS semantics) and cold/init code with `-Os -ffp-contract=off`. Use `memcpy` exclusively for cage loads/stores (strict-aliasing clean), explicit finite range checks before any `(int32_t)` cast, and verify a module `.ibc` content hash + ABI version in `ibex_aot_register_module`.
2. **GC Rooting Invariant (Fork 2A — Complete Frame Materialization at Safepoints):** Before exposing a new frame, copy args and fill `fp->regs[argc..num_regs]` with `ETAG_UNDEFINED`. Inside safepoint-free regions/loops, keep live registers in C scalar locals (`uint64_t r*`, plus unboxed `double` when proven numeric). At **every** safepoint (any slow helper, `pack_sv`, JS call, throw, or `DISPATCH_BUDGET` exit), materialize ALL `r0..r{num_regs-1}` into `fp->regs` (re-boxing numerics via `f64_to_u64` canonical NaN), set `vm->fp = fp` and `vm->cur_ip = &fm->code[bc_pc]`, and reload `cage = vm->cage_base` + live registers + recompute derived pointers on return.
3. **Mixed-Mode Interop & Exception Unwinding (Fork 3):**
   - `FuncExecMeta::aot_fn: Option<IbexAotFn>` where `typedef int32_t (*IbexAotFn)(VmState *vm, CallFrame *fp, uint64_t *out_ret);` (`sizeof(FuncExecMeta)` grows 32 → 40 bytes on 64-bit, locked by static asserts in both `abi.rs` and `dispatch_abi.h`).
   - Dispatch `aot_fn` from both `dispatch.c:L_call` and `vm.rs:enter_closure_inner`.
   - Every AOT → interpreter call saves/restores `vm->entry_fp = nxt` so `L_ret` and `ibex_slow_throw` stop at the AOT boundary (preventing double-execution or skipping live C frames).
   - Add `ibex_slow_find_handler_in_frame(vm, fn_id, bc_pc, &exc_reg)` so each AOT frame handles its own `try/catch` via `goto L_pc_...` or pops only its own frame and returns `DISPATCH_THROW`.
   - Enforce a native AOT recursion guard (`vm->aot_depth >= 256` → `RangeError`) to protect 512 KiB iOS stacks.
4. **Deterministic Resumable Fuel & OSR Exit:** On `DISPATCH_BUDGET`, the pausing AOT frame spills all regs to `fp->regs`, sets `vm->fp = fp`, `vm->cur_ip = &fm->code[resume_bc_pc]`, `vm->paused_regs = fp->regs`, `vm->paused_ics = fm->ics`, `vm->fuel_budget_left = 0`, and returns `DISPATCH_BUDGET`. Outer AOT callers preserve `vm->fp`/`cur_ip`/`paused_*` untouched as `DISPATCH_BUDGET` unwinds, and because every caller populated `nxt->saved_ip` (post-call bytecode PC), `saved_regs`, `saved_ics`, and `dst_reg`, `resume_with_fuel()` seamlessly resumes the full stack in `dispatch.c`.
5. **Sound Specializations (Fork 4):** Never treat opcode names (`AddN`, etc.) as unconditional type proofs—guard `< FIRST_TAG_BITS` or prove via reaching definitions. Always canonicalize NaN via `f64_to_u64`, preserve `-0.0`, avoid signed `int32_t` overflow UB, check `Uint8Array` / `PackedDouble` bounds and aliasing across safepoint-free loop bodies, and chunk counted numeric loops by `min(trip, budget)` so Clang auto-vectorizes while charging exact 1-unit-per-backedge fuel.
6. **Interpreter Prerequisite Fixes:** Guard `(int32_t)` range in `pack_sv` (`dispatch_abi.h`) and `L_get_by_val`/`L_put_by_val` (`dispatch.c`), and ensure slow `ibex_slow_to_number` paths in `dispatch.c` call `PREP_SLOW()` + `CHECK_SLOW_STATUS()`.

## Implementation Status (2026-12-02)

Implemented in `crates/ibex-aot`, `crates/ibex-aot-rt`, `crates/ibex-vm/src/aot_rt.rs`, and `ibex3c --aot` / `--emit-c` / `--ubsan`:

- **Coverage:** Full GNU C11 transpilation for all `.ibc` opcodes (including `NewClosure1`, `Call0..Call3`, `CallProp0`), fuel-chunked vectorizable `Uint8Array` and unboxed numeric loops, flat 4-entry `Pic4` and bump-pointer fast paths, `entry_fp` mixed-mode interpreter interop, single-frame `ibex_slow_find_handler_in_frame`, `aot_depth >= 256` stack guard, and exact OSR-to-interpreter `DISPATCH_BUDGET` pause/resume.
- **Verification:** `IBEX3_AOT=1` **39/39** differential conformance vs Node, `IBEX3_AOT=1 IBEX3_AOT_UBSAN=1` **39/39** pass with zero C UB, 6/6 integration tests (`aot_integration.rs`) including `--step-fuel 300` OSR parity across mixed AOT/interpreted stacks and `IBEX_GC_STRESS=1`.
- **Performance (local x86-64):** `j7-u8-16m` **11.25 ms** (**8.66×** faster than `ibex3` interpreter, **1.77×** faster than Node V8), `m-loop` **0.80 ms** (**5.51×**), `m-call0` **3.21 ms** (**3.58×**), `m-call3` **4.36 ms** (**2.97×**), `j5-gen` **0.66 ms** (**2.36×**), `j1-4shape` **1.30 ms** (**1.39×**); standalone stripped binaries **925–1,077 KiB**.
