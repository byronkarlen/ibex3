# Panel Review (Pass 1): LLP 0018 & 0018.000–0018.004 — Grok

- **Documents:** `llp/0018-aot-compiler-techniques.research.md`, `llp/0018.000`–`0018.004` (Pass 1 Draft)
- **Reviewer:** Seat 5 (Weight 5) — Grok (`grok -p ... -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

I'll read the research LLP, the five sub-RFCs, the rules, and the AOT/VM implementation they depend on, then report only fundamental issues.The RFCs lean on specific VM and AOT facts. I'll check those against the compiler, GC, fuel, and benchmark code before judging the designs.The program is aimed at the right gap, general `ibex-aot` rather than another typed tier, but three of the five designs are larger than the code they are trying to speed up, and two of them are unsound as specified.

## Fundamental issues

**1. `SINK` does not apply to the programs used to justify it, and identity-tag tracking cannot make it apply.** `m-alloc-obj4`, `m-alloc-arr4`, and `m-alloc-closure` in `bench/workloads.mjs` both compare the new cell with `!==` and store it into `last`. That cell is the result of the benchmark. `j4-schema` returns `{ ok, value }` and `j4`'s failure path returns that object again. `j5-gen` yields `{ tag, delta, idx }` into a generator result the caller reads. Under the RFC's own non-escape rule those allocations are not sinkable, so the acceptance targets are carried by barrier elision and forwarding, which are a different and much smaller pass. A nursery rewind on the success path of a `fast_leaf` is the same family of hazard: `fast_leaf.rs` already rewinds `nursery_ptr` only because bailout has no escaped pointer. Doing it on a normal return is a second way to free cells the precise GC still considers live.

Cut `SINK`, identity tags, and success-path nursery rewind. Keep intra-block fresh-nursery barrier elision and own-slot forwarding. Those match the collector: `check_write_barrier` in `dispatch_abi.h` records only an old-generation container pointing at a nursery cell, and `ObjectCell` slots really are 4-byte `SmallValue`s at offset 16. Also keep dead `(a + b).length` and fused concat. `m-alloc-concat` is exactly `(p[i & 3] + p[(i + 1) & 3]).length`, and `j4-schema` really does build `path + "." + k`.

**2. The flat SSA loop IR is the wrong machine for the measured loop gap.** `k-saxpy-1m` is a single-block counted `GetByVal`/`PutByVal` loop. `TypedNumericLoop` already recognizes that shape. It stays at 90 ms because the inner body still switches on element kind, rechecks bounds, and decrements fuel on every iteration. The `Uint8Sum` path in the same file already hoists the pointer and runs fuel in chunks. `m-mandelbrot` is unboxed `f64` plus one `break`, which today's detector rejects because any internal label kills the loop. It does not need `int32` narrowing or array-bounds arithmetic. `exact3-sumtree` and `exact3-spring` were already classified in LLP 0017.001 as native Rust kernels, and the 100× class gaps on `binary-crdt-merge` are what `ibex-ts` is for.

Extend `loop_opt.rs`. Hoist kind, length, and the data pointer in `TypedNumericLoop`, prove the index range once, chunk fuel, and emit a `restrict` inner loop only after a preheader disjointness check. Separately, allow one side exit in a pure numeric loop so mandelbrot can stay on `double` locals. Leave `FOLD`/`CSE`/`PEEL` and a third IR out.

**3. The direct numeric ABI is `double` and frame-less, while `fib` is `int32` and pause/resume is frame-based.** `bench/ibx-bench.mjs` defines `fib` as `(fib(n - 1) + fib(n - 2)) | 0`. A `double` recursive entry still pays `ToInt32` on the way back and will not approach the 7–25 ms target. `NARROW` is specified only inside the loop IR, so nothing in `0018.000` actually unboxes this call. Zero-frame recursion also cannot implement the OSR contract LLP 0004 already settled: spill `fp->regs`, set the bytecode PC, return `DISPATCH_BUDGET`, and resume in the interpreter. `CallFrame` is the root the moving GC walks. Synthetic frames on the unwind path (B2) are a second calling convention that has to agree with GC, exceptions, and `resume_with_fuel`.

The module lattice is also larger than the fact it needs. Self-recursion is "this callee's `fn_id` is me." `j4-schema`'s hot callees are upvalue closures, which the proposed direct ABI rejects with `num_upvalues == 0`, and `fast_leaf.rs` already inlines that case. There is no `deadline_active` on `VmState`. The deadline lives on the Rust `Vm`, and `ibex_slow_budget` already returns 0 when it fires. Agent turns set that deadline. A gate of `!deadline` makes the fast path benchmark-only. A zero-frame region that then restarts from the caller on resume will replay any side effect that ran before the pause.

Emit an `int32` direct entry for functions whose body is bitwise-closed, with a local `fn_id` guard and a preheader overflow check. Enter it only when `fuel_remaining_u64 == UINT64_MAX`. Keep the per-slice `ibex_slow_budget` call so a deadline still unwinds to the real caller frame. Finite `--step-fuel` stays on the existing `CallFrame` path. Do not build synthetic frames, and do not build the lattice until a measured call site is still indirect after that guard.

**4. The prototype hook bitmask does not mean what the fast paths need it to mean.** `Shape::parent` is the hidden-class transition parent, so `hook_mask |= bit(key)` records own keys only. `Promise.resolve`, `ToPrimitive`, and `JSON.stringify` walk the prototype chain. `Object.create({ then() {} })` and, under `--no-lockdown`, `Object.prototype.then = ...` both have a clear own-shape bit and must still take the slow path. `Shape` is also a Rust `Vec` object. The interpreter and AOT hot paths never see it. They already invalidate this class of assumption with `proto_epoch`, which is why `json_stringify.rs` stores a `cached_proto_epoch`.

Do not add `hook_mask`. For lockdown devirtualization, compare the receiver's proto pointer with the intrinsic pointers already on `VmState` (`object_proto`, `array_proto`, `regexp_proto`, `math` via `math_obj`) and require `FLAG_FROZEN | FLAG_IMMUTABLE_PROTO`. Leave every other prototype on `proto_epoch`. Reusing `pad2` as `intrinsics_locked` is fine. It is already zero and `lockdown_intrinsics` already runs at startup.

**5. Parallel partitions throw away the inlining that `0018.000` and LLP 0004 depend on.** Both of those compile one Clang `-O3` translation unit so a direct C call can inline. `0018.004` splits that into as many as eight TUs with no LTO. A callee used from two SCCs lives in one of them, and the other call stays out of line. The compile times cited, 312–1,712 ms, are already under the 15 s incremental budget, and that budget is the Rust edit loop for this repository, not `ibex3c --aot` of a guest bundle.

Keep one TU. Piping it to `clang -x c -` is a good small change. Add `--aot-explain` and rename the current `bun build --compile` arm to `bun-compile`, with a real `--aot` arm beside it. Reopen partitions only if a real bundle is too slow to compile and the link is LTO.

## Verdicts

| RFC | Verdict | Priority | Confidence |
|---|---|---|---|
| `0018.000` | **REVISE** | 1 | 84% |
| `0018.001` | **REVISE** | 2 | 86% |
| `0018.002` | **REVISE** | 3 | 88% |
| `0018.003` | **REVISE** | 4 | 85% |
| `0018.004` | **REVISE** | 5 | 80% |

`0018.002`'s barrier and forwarding facts check out against `dispatch_abi.h` and `ObjectCell`. `0018.003`'s RegExp placement checks out against `string_replace_regexp`, which really does build a `FlatMatches` vector and then walk it again. `0018.004`'s explain output and the `bun-aot` mislabel are real and small. The revisions above are what those three should shrink to.

**Fork A: keep `ibex-aot` `.ibc`-driven. Do not write `0018.005`.** Confidence 88%. LLP 0004 already says AOT optimizations are guard-and-bail, with no dependence on TypeScript annotations. LLP 0017 already owns the sound kernel and is at Rust speed on it. The gaps in this research are missing guards on untyped bytecode (`| 0`, TypedArray kind, a frozen proto pointer), which a checked-cast pipeline does not need to express. `llp/current/` is already 14 documents with these six files linked.

**Fork B: B1, fuel only.** Confidence 80%. Gate zero-frame `int32` recursion on `fuel_remaining_u64 == UINT64_MAX`, and keep `ibex_slow_budget` in the slice refill so deadlines still unwind through the real caller frame. Do not add a deadline bit, and do not build B2.

**Fork C: C1 only.** Confidence 90%. One specialized matcher in the VM, next to the existing `RegExpFastEntry` table, speeds up the interpreter and AOT together. The current C fast path only covers `test`/`exec` of a single ASCII class, and only at unlimited fuel, so `replace` is still the open hole. Per-module C11 matchers duplicate `regexp_exec.rs` and grow `__TEXT` for patterns the VM should handle once.

**Fork D: cut `SINK`.** Confidence 88%. Strict unobserved-identity sinking is the only sound rule, and it misses every cited allocation benchmark. Identity tags do not survive `last = o`.
