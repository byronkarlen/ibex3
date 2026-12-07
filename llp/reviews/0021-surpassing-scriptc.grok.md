# Panel Review — LLP 0021 (grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -p ... -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

I'll review the LLP 0021 program against the rules and the live compiler/runtime code, and report only fundamental issues plus a choice on each architectural fork.The documents are in. Next I’ll check the call path, fuel model, VM boot allocations, and AOT runtime anchors against the claims those RFCs depend on.Three of the four bottlenecks are real. The allocation result and the sub-1 MiB binary will not fall out of the designs as written.

## Fundamental issues

**1. `m-alloc-obj4` and `m-alloc-arr4` are allocation-throughput tests. The escape analysis in 0021.001 will not touch them.**

Both workloads keep the new value alive on purpose:

```282:283:bench/workloads.mjs
{ id: 'm-alloc-obj4', kind: 'micro', src: microBody('let last = null;', 'const o = { a: i & 1, b: 1, c: 2, d: 3 }; if (o !== last) s += o.a + o.d - 3; last = o'), expected: String(HALF) },
{ id: 'm-alloc-arr4', kind: 'micro', src: microBody('let last = null;', 'const a = [i & 1, 1, 2, 3]; if (a !== last) s += a[0] + a[3] - 3; last = a'), expected: String(HALF) },
```

`!==` observes identity, and `last` carries that identity across the backedge. The RFC's own fail-closed rule treats an identity test as an escape, so scalar replacement does not fire. Node is 1.7× faster while still allocating; that gap is bump plus minor GC, not a missed elision. Object-literal shapes are already pre-baked: `NewObjectWithBuffer` copies a finished template in one nursery bump (`emit.rs`).

Treat `m-alloc-*` as allocator benchmarks. Aim escape analysis at values that never have their identity observed (`typed-vec3-sum`). Do not expect 0021.001 to move the cited numbers.

**2. Dead-stripping `#[used]` anchors will not produce a sub-1 MiB full-ES2024 binary, and `no-interp` removes the only fuel-resume implementation.**

`AOT_EXPORT_ANCHORS` is not what keeps the interpreter. Every AOT callsite emits `ibex_aot_dispatch_interpreted` (`emit.rs`), and that function calls `enter_c_dispatch`. `Vm::new` always calls `init_intrinsics`, which takes the address of every builtin. `fuel.rs` resumes a paused stack by re-entering `dispatch.c`. That is the settled LLP 0004 design: on `DISPATCH_BUDGET`, spill `fp->regs` and continue in the interpreter. One `no-interp` switch deletes that path. `opt-level = "z"` can shrink the binary; it does not unlink regexp, bigint, promises, or the interpreter while `ibex_aot_main` builds a full realm.

Keep one full ES2024 runtime. Record a symbol-size audit, ship a size-optimized profile, and treat "already under `scriptc --dynamic`'s ~3 MB" as the win. A 170 KB binary is a program with no JS realm.

**3. The `m-call*` callees are hidden. Compile-time callee identity does not see them.**

```277:280:bench/workloads.mjs
{ id: 'm-call0', kind: 'micro', src: microBody('const f = opaque(function () { return 1; });', 's += f()'), expected: String(N) },
{ id: 'm-call1', kind: 'micro', src: microBody('const f = opaque(function (a) { return a; });', 's += f(i & 1)'), expected: String(HALF) },
{ id: 'm-call3', kind: 'micro', src: microBody('const f = opaque(function (a, b, c) { return c; });', 's += f(0, 0, i & 1)'), expected: String(HALF) },
{ id: 'm-call-method', kind: 'micro', src: microBody('class C { m() { return 1; } } const o = opaque(new C());', 's += o.m()'), expected: String(N) },
```

`opaque` pushes the closure into an array and returns the loaded element. Forks 2A and 2B both require a static `fn_id`. Neither `NewClosure` dataflow nor a `CallStatic` opcode can see through that. `fib` is a direct binding and is fine. The call micros are not.

The leaves are already fast-leaf candidates (`return 1`, `return a`, `return c`; `num_params > 3` is the cutoff, so three arguments passes). The loss is that `loop_opt.rs` rejects any call, so the counted loop never unboxes, and the closure check stays inside the iteration. Hoist one runtime `func_id` / proto-epoch check to the preheader and inline the leaf into the unboxed loop. That is the whole `m-call` design.

**4. A new `mmap` slab is a second cage for a problem the allocator already solves.**

`reg_stack`, `frames`, and `mega_get` are resident because `vec![Value(0); 65_536]` and `vec![CallFrame::zeroed(); N]` write every byte. `CallFrame::zeroed`'s comment about demand-zero pages does not apply to a non-`IsZero` struct. The heap cage is already a lazy anonymous mapping. `RealmTemplate` reset reuses those allocations and `fill()`s the IC tables; pointers must stay put, so a growable `Vec` is illegal.

Stop writing the bytes. Allocate them with `alloc_zeroed` and let the system allocator demand-page. On reset, clear only the touched IC prefix. Add a private `mmap` only if a size audit shows `calloc` itself is faulting the pages.

## Forks

| Fork | Choice | Confidence |
|---|---|---|
| 0021.000 Fork 1, fuel inside unboxed recursion | **1A** | 92 |
| 0021.000 Fork 2, callee identity | **2A**, plus a hoisted runtime `func_id` check for `m-call` | 84 |
| 0021.001 Fork 1, TS hints in `.ibc` | **1B** | 74 |
| 0021.001 Fork 2, escape-analysis scope | **2A** | 90 |
| 0021.002 Fork 1, stacks and tables | **Lazy zero via `alloc_zeroed`**, not 1B. `mmap` only if `calloc` still faults | 80 |
| 0021.002 Fork 2, remaining `init_intrinsics` | **2C** | 88 |
| 0021.003 Fork 1, trim depth | **1A's refusal to split builtins**, without `no-interp` and without the 1.05 MiB gate | 83 |

**0021.000 Fork 1.** Default `fuel_budget` is `u64::MAX`. 1A keeps the unboxed twin on that path and leaves finite fuel and `Pause` on the `CallFrame` path, which already matches `--step-fuel` and LLP 0004's spill-and-resume rule. 1B invents frames the native stack never had. 1C breaks the `fuel_spent` equality the AOT tests already enforce.

**0021.000 Fork 2.** 2A is enough for `fib`: one binding check, then direct recursion, because a pure numeric twin cannot reassign that binding. 2B changes the bytecode, the verifier, and `dispatch.c` for a check that is hoisted out of the loop anyway, and it still cannot see `opaque()`.

**0021.001 Fork 1.** `opt::is_number` already selects `AddN` / `AddI8N`, and `TSAsExpression` is already unwrapped for that inference. The measured kernels are self-contained scripts, so the callee's bytecode is in the module. A new `IBC_FLAG_TYPE_HINTS` section (`1 << 3` is free; the verifier currently rejects unknown flags) does not move `fib` or `m-call`. Revisit hints when an exported `Float64Array` parameter is a measured miss.

**0021.001 Fork 2.** 2A matches the fuel model: fuel is one unit per call and per backward branch, and `NewObjectWithBuffer` does not charge fuel, so eliding a dead temporary does not change `fuel_spent`. Materialize only if a replaced value is still live at a `DISPATCH_BUDGET` backedge. 2B is a second interprocedural engine under GC stress and exceptions.

**0021.002 Fork 1.** 1B invalidates `reg_stack_base`, `frames_base`, and the template reset that reuses those allocations in place. Stable virtual memory, lazily committed, is the right outcome. `alloc_zeroed` is that outcome without a new mapping type.

**0021.002 Fork 2.** Direct data-property definition is worth doing; `def_prop_attrs` really does allocate a four-field descriptor per method. After that and lazy tables, stop. Lazy `Date` / `Proxy` / `TypedArray` installation has to be invisible to `getOwnPropertyNames`, `for-in`, `lockdown_intrinsics`, IBS0, and `RealmTemplate`, which is a second object model. A `.rodata` realm duplicates `RealmTemplate` and gets version-locked to the builtin graph. Linux `boot-empty` is already 3.54 ms, inside the published `scriptc` band. On macOS the rest is largely dyld of a multi-megabyte image, which intrinsic laziness does not move.

**0021.003 Fork 1.** 1B is a `#[cfg]` matrix across `intrinsics`, builtins, and GC for a binary size the product rules do not require. 1A is the right refusal, but its `no-interp` clause is not a linker flag. It is a semantic cut of fuel resume. Measure, shrink with `release-size`, and keep one full realm.
