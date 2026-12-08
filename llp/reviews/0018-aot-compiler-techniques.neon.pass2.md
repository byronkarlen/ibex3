# Panel Review (Pass 2): LLP 0018 & 0018.000–0018.004 — Neon

- **Documents:** `llp/0018-aot-compiler-techniques.research.md`, `llp/0018.000`–`0018.004` (Pass 2 Revised Draft)
- **Reviewer:** Seat 1 (Weight 1) — Neon (read-only research subagent, Gemini 4 Neon XHigh; `agy -p` headless hit shell-permission/429 limits)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

Pass 2 verification against `rules/RULES.md`, `rules/NOT-DOING.md`, `crates/ibex-aot/src/`, `crates/ibex-vm/src/`, `crates/ibex-compile/src/`, and `bench/`.

Overall direction is substantially improved from Pass 1 and aligns with `RULES.md` (`14/15` working-set docs, `<1,500` lines/file, 5 blocking checks, zero new crates) and `NOT-DOING.md`. However, **four RFCs (`0018.000`–`0018.003`) still contain concrete soundness, GC, OSR/fuel, UB, or ES2024 semantic bugs** that must be fixed in the specs before implementation.

---

### Remaining Fundamental Issues (Most Serious First)

#### 1. `0018.003` §2.2 — `SegmentPlan`'s non-backtracking invariant is unsound for its own flagship pattern `/^##\s+(.+)$/gm` (`j6-marked`) and overlapping literal prefixes
- **Issue:** `0018.003` §2.2 assumes linear non-backtracking execution for `Seg::Lit | Seg::SpacePlus | Seg::NegBytePlus | Seg::DotPlusToLineEnd` (*"no backtracking possible when the negated class cannot match the following delimiter byte"*). In ES2024 (`crates/ibex-vm/src/regexp.rs:549-597`), `\s` (`is_space`) **overlaps** with `.` on horizontal whitespace (`' '`, `'\t'`, `\u00A0`, `\u3000`, `\uFEFF`, etc.) **and includes all four line terminators** (`\n`, `\r`, `\u2028`, `\u2029`).
  - On `"##   \n"`, greedy `\s+` consumes all 3 spaces, `(.+)` fails at `\n`, and ES2024 requires backtracking `\s+` by 1 unit so `$1 = " "`.
  - On `"## \nbar"`, greedy `\s+` crosses `\n` and matches `"## \nbar"` with `$1 = "bar"`.
  - On overlapping literal prefixes like `/\*\*([^*]+)\*\*/g` against `"***a**"`, a failed `SegmentPlan` verify at offset 0 must resume at offset `pos + 1` (matching `"**a**"`), never `pos + prefix.len()`.
- **Why it is fundamental:** Silently miscompiles ES2024 RegExp matching on the exact benchmark (`bench/workloads.mjs:205`) motivating `0018.003`, violating Test262/ES2024 parity.
- **Concrete fix:**
  1. Restrict `SegmentPlan`'s linear non-backtracking verifier strictly to segments where each quantified class is provably disjoint from the next segment's first unit, and advance failed candidates by `+1` code unit (or exact KMP shift), never `prefix.len()`.
  2. Handle `SpacePlus + DotPlusToLineEnd` explicitly using full UTF-16 `is_space(u)` / `is_line_term(u)`: if `.+` captures 0 units and `\s+` consumed `>= 2` units ending in a non-line-terminator, backtrack `\s+` by 1 unit; if `\s+` consumed a line terminator, either handle cross-line backtracking explicitly or delegate that candidate to `exec_at_budgeted`. Also widen Latin-1 streaming output to UTF-16 if `ParsedReplacement` contains non-Latin-1 code units.

#### 2. `0018.003` §2.1 & `0018.000` §2.1 — `VM_FLAG_INTRINSICS_LOCKED` conflates `locked_down` with pristine `Math.*`, misses `RealmTemplate` sync / ABI bump, and risks `GetById` evaluation-order divergence
- **Issue:**
  1. `crates/ibex-vm/src/lockdown.rs:418-556` (`lockdown_intrinsics_with_options`, `harden_restored_intrinsics`) freezes whatever properties currently sit on `vm.roots.intrinsics.math_obj` without verifying that `Math.abs/min/max/exp/cos/sin/log/...` are still unmodified non-accessor `CellKind::NativeFn`s with the expected `BuiltinId`s. Embedders booting with `lockdown: false` and calling `lockdown_intrinsics()` after setup, or restoring an `IBS0` snapshot via `snapshot_restore.rs:425-431` where `Math.*` was patched/deleted before lockdown, would silently have patched/deleted methods bypassed.
  2. `crates/ibex-vm/src/realm_template.rs:1132,1202` restores `*locked_down` and `fuel_remaining_u64 = u64::MAX` directly without calling `lockdown_intrinsics()` or `set_fuel_budget()`, leaving `vm_fast_flags` / `math_obj` stale unless recomputed in `sync_state_from_heap()`.
  3. Growing `VmState` by 8 bytes (`math_obj` + `pad3`) without bumping `IBEX_AOT_ABI_VERSION` (`abi.rs:109`, `lib.rs:34` = `2`) breaks ABI version checking.
  4. `crates/ibex-compile/src/expr.rs:951-999` emits `GetById(base, base+1, "exp")` **before** evaluating argument expressions into `base+2..`. Deferring the `r{obj_r} == vm->math_obj` guard to `Call` (or fusing across throwing/coercing arg ops like `Neg`/`Mul`) violates ES2024 evaluation order for `null.exp(sideEffect())` or getters on `.exp`.
- **Why it is fundamental:** Soundness/security violation on monkey-patched/snapshot-restored realms, stale `VmState` across `RealmTemplate` resets, ABI mismatch, and ES2024 observable evaluation-order bug.
- **Concrete fix:**
  1. Replace raw `locked_down` check with a verified `math_pristine: bool` bit (`VM_FLAG_MATH_PRISTINE_LOCKED`), set only after verifying `math_obj` is a frozen `CellKind::Object` with `FLAG_IMMUTABLE_PROTO` whose own non-accessor slots for all 15 inlined `Math.*` atoms hold `CellKind::NativeFn` with exact matching `BuiltinId`s. Persist `math_pristine` on `RealmTemplate`, recompute `vm_fast_flags` and `math_obj` inside `sync_state_from_heap()`, and bump `IBEX_AOT_ABI_VERSION` to `3`.
  2. Guard `r{obj_r} == (PTAG_OBJECT | (uint64_t)vm->math_obj)` **at the `GetById` PC** (before argument evaluation), or in loop preheaders (`0018.001`) where `Math` is resolved once before the loop.

#### 3. `0018.000` §2.2–2.3 — Zero-frame `i32` recursion has mid-recursion fuel double-counting, signed-overflow / `Mul` UB, div-by-zero `max_depth`, and leaks `DISPATCH_STACK_OVERFLOW` across `IbexAotFn`
- **Issue:**
  1. `0018.000` §2.3 puts the entry guard **inside `ibex_aot_fn_{id}`** (line 63), while §2.2 (line 48) expects *"the outermost framed caller"* to catch `DISPATCH_STACK_OVERFLOW = 5`. Neither `dispatch.c:703-716`, `vm.rs:1401-1416`, nor `emit_ic.rs:386-389` handles status `5`.
  2. `_r_rem` in §2.2 divides by `(size_t)callee_fregs` without guarding `callee_fregs == 0` (UB/SIGFPE) or `fp + 1 < vm->frames_end`, and `emit.rs:1060` checks stack overflow **before** `--budget` (`emit.rs:1089`) — zero-frame must match that order or `fuel_spent` diverges on overflow.
  3. §2.3 allows `__builtin_add_overflow`/`__builtin_sub_overflow` bailouts on non-bitwise ops and `uint32_t` wrapping on bitwise-consumed ops:
     - Bailing mid-recursion to replay from the framed entry **double-counts `fuel_spent`** (prior recursive frames already decremented `*budget_io` and may have called `ibex_slow_budget`).
     - `uint32_t` wrapping is sound only for `(a ± b) | 0` (`|a ± b| <= 2^32 < 2^53`), **never** for `(a * b) | 0` (where IEEE-754 `double` rounds above `2^53` before `| 0`).
     - Also note `crates/ibex-compile/src/lower.rs:748-762` lowers module/closure-scoped functions via `GetUpval`/`LoadCell`, not `GetGlobalById`, so requiring `num_upvalues == 0` + `GetGlobalById` only handles script-global functions.
- **Why it is fundamental:** Breaks `IbexAotFn` ABI contract, introduces C UB (div-by-zero & wrong `i32` multiply semantics), and corrupts deterministic `fuel_spent` parity.
- **Concrete fix:**
  1. Keep `DISPATCH_STACK_OVERFLOW` strictly internal between `ibex_aot_{i32|f64}_{id}` and its owning `ibex_aot_fn_{id}` (never return it from `IbexAotFn`): check `depth >= max_depth` **before** `--(*budget_io)`, guard `callee_fregs.max(1)` and `fp + 1 < vm->frames_end`, and handle `DISPATCH_STACK_OVERFLOW` inside `ibex_aot_fn_{id}` by spilling entry live regs, setting `vm->fp = fp; vm->cur_ip = fm->code; SAVE_BUDGET();`, calling `ibex_slow_stack_overflow(vm)`, and returning `DISPATCH_THROW`.
  2. Eliminate mid-recursion replay bailouts in `ibex_aot_i32_{id}`: restrict `i32` specialization strictly to bitwise-closed `Add`/`Sub` (never wrapping `Mul`/`Div`/`Mod`) plus statically dominated non-overflowing ops (e.g. `n <= 1` dominating `n - 1`/`n - 2`), or promote an overflowing frame in-place to `ibex_aot_f64_{id}` without replaying.

#### 4. `0018.001` §2.2–2.5 — Four soundness gaps in the multi-block CFG loop unboxer (`fast_leaf` fuel/alloc, 0-trip/non-int `ABC`, multi-block bailout flush, and `Math` preheader lookup)
- **Issue:**
  1. **Hoisted `fast_leaf` fuel/OSR & allocation (`0018.001` §2.4 vs `emit.rs:1032,1184`, `fast_leaf.rs:89-90,195-218`):** `emit.rs` requires `budget > 1u` (strictly `> 1`) so that `budget == 1u` triggers `ibex_slow_budget` at **callee entry** (`--step-fuel 1` / `Pause` parity). `budget >= 2 * _chunk` misses the final iteration (no backedge; `budget == 1u` would skip callee-entry pause) and does not generalize to multi-block or conditional loops (`exact3-sumtree`'s `while (n < base)`). Also, `fast_leaf.rs` currently permits `NewObjectWithBuffer`; hoisting an allocating `fast_leaf` violates §2.1's zero-GC-safepoint invariant and can bail mid-chunk on nursery full.
  2. **`ABC` 0-trip / non-integer `lim` & TypedArray UB (`0018.001` §2.2–2.3 vs `loop_opt.rs:757-761,1224`):** Bottom-tested `.ibc` loops (`IncAndJLessN`) always execute `i = init` at least once even if `init >= lim`; computing `last_iv = lim - 1` when `init >= lim` can pass the preheader check and execute an unchecked OOB access! Similarly, non-integer `lim` (e.g. `3.5`) runs at `i = 3`, not `(int)3.5 - 1 = 2`. Integer TypedArray stores must use `js_to_i32` (never raw C `(int32_t)d`/`(uint32_t)d`, which traps under UBSan), and `Float64Array`/`PackedDoubles` reads flushed to `r{k}` must pass through `f64_to_u64` so non-canonical NaNs cannot forge NaN-boxed pointers.
  3. **Multi-block bailout flush clobbering (`0018.001` §2.5):** In a multi-block diamond CFG, unconditionally writing back every unboxed local on early exit/bailout overwrites pre-loop values of registers not `live_in` at `loop_top` and not written along the taken branch path.
  4. **`Math` preheader lookup (`0018.001` §2.4):** In `exact3-spring` (`bench/gate1-exact3-bench.mjs:442-449`), `GetGlobalById("Math")` executes inside the loop body, so there is no preheader `Math` register to guard unless the preheader explicitly probes `vm->global_obj` for `Math === vm->math_obj`.
- **Why it is fundamental:** Causes OOB memory corruption (0-trip `ABC`), NaN-box pointer forgery / UBSan traps, fuel/OSR divergence, and wrong values on multi-block loop exits.
- **Concrete fix:**
  - Require `!has_alloc` for loop-hoisted `fast_leaf`; enforce `budget > 1u` before every fast-leaf call (for chunked loops, `_chunk = min(_rem, (budget - 1) / (1 + calls_per_iter))` and fall back to generic bytecode on the final iteration if `budget <= calls_per_iter`); reconcile `budget` on mid-chunk bailout.
  - Guard `ABC` preheaders with `(double)_i == _di && (double)_lim == _dlim && _i < _lim` (or `<=` for `JLeN`), use `js_to_i32` for integer TypedArray writes and `f64_to_u64` for all `r{k}` flushes, flush only `live_in_at_pc(target_pc)` with every exit-live unboxed reg either preheader-initialized or definitely defined on all paths to that exit, and resolve `globalThis.Math === vm->math_obj` in the preheader.

#### 5. `0018.002` §2.1–2.4 — GC/safepoint hazard in fused literal init (`m-alloc-obj4`), `c == t1` aliasing in 3-part concat, fictional `MAX_STRING_LEN`, and incomplete slot-forwarding invalidation
- **Issue:**
  1. **§2.1 GC / dangling-pointer hazard (`aggregate.rs:73-79`, `emit.rs:479-483`):** `ibex-compile` emits dynamic property expressions (e.g. `BitAndI8N` for `{ a: i & 1, ... }` in `bench/workloads.mjs:282`) **between** `NewObjectWithBuffer` and `PutOwnBySlot`. In untyped `emit.rs`, `BitAndI8N`/`Add`/`Sub` call `ibex_slow_to_number`/`ibex_slow_num_binop` on non-numbers — which are **GC safepoints**! Allowing "pure arithmetic" between the nursery bump and barrier-free `PutOwnBySlot` without guarding `< FIRST_TAG_BITS` before allocation creates a dangling `_p` / missing write-barrier hazard (conversely, forbidding all arithmetic makes §2.1 miss `m-alloc-obj4`).
  2. **§2.4 Register-aliasing bug (`c == t1`):** Fusing `Add(t1, a, b)` + `Add(dst, t1, c)` without forbidding `c == t1` (`t1 = a + b; dst = t1 + t1`) reads the stale pre-Add value of `r{t1}`. (Also note `j3-json-1m`'s `"station_entry_" + i + "_caltrain_express"` has numeric `i`, so the 3-string fast path will not hit `j3-json-1m`.)
  3. **§2.3 Non-existent `MAX_STRING_LEN` & OOM bypass:** `crates/ibex-vm/src/string.rs` has **no** `MAX_STRING_LEN` constant (`string_ops.rs:1154-1237` relies on `alloc_gc`/`max_heap_bytes` OOM and truncates `total_units as u32`).
  4. **§2.2 Duplicate keys & invalidation gaps:** `ibex-bc` verification does not reject duplicate keys in `obj_template(tid)`, and §2.2 omits `ArrayPush`, `PutGlobalById`, `SetClosureUpval`, and slow paths from the forwarding kill set (plus `v < FIRST_TAG_BITS` for `PackedDouble` array forwarding).
- **Why it is fundamental:** Use-after-free / remembered-set corruption under GC, wrong string concat result on `c == t1`, speculative reference to a non-existent VM invariant, and stale forwarded reads.
- **Concrete fix:**
  - In §2.1, either forbid all slow-path-bearing ops between `NewObjectWithBuffer` and `PutOwnBySlot`, or evaluate intervening numeric ops' `< FIRST_TAG_BITS` fast paths **before** bumping `nursery_ptr` (bailing to the unfused sequence on any non-number) and require `val_j != dst` and `slot_j < tmpl.inline_cap`.
  - In §2.4, explicitly require `c != t1`.
  - In §2.3, define `MAX_STRING_LEN` in `string.rs` (enforced in `string_concat_values`) and cap the dead `(a+b).length` peephole to small lengths (`<= 65536` / within remaining nursery) so `max_heap_bytes` OOM semantics stay intact.
  - In §2.2, verify unique keys in `obj_template(tid)`, clear forwarding on `ArrayPush`/`PutGlobalById`/`SetClosureUpval`/any slow path, and require `v < FIRST_TAG_BITS` for `PackedDouble` array forwarding.

---

### Per-RFC Verdicts

- **`0018.000` — `FIX`**: Keep `DISPATCH_STACK_OVERFLOW` private inside `ibex_aot_fn_{id}` (check overflow before `--budget`, guard `callee_fregs.max(1)`), eliminate mid-recursion `i32` replay bailouts & `Mul` wrapping, and verify module/cell self-binding lowering.
- **`0018.001` — `FIX`**: Enforce `!has_alloc` and `budget > 1u` (including final iter) on hoisted `fast_leaf`, fix `ABC` 0-trip/non-int `lim` + `js_to_i32`/`f64_to_u64`, fix multi-block bailout flush liveness, and add explicit preheader `globalThis.Math` resolution.
- **`0018.002` — `FIX`**: Fix §2.1 intervening-arithmetic safepoint ordering for `m-alloc-obj4`, §2.4 `c != t1` aliasing guard, §2.3 real `MAX_STRING_LEN` + OOM cap, and §2.2 unique-key / full kill-set forwarding.
- **`0018.003` — `FIX`**: Fix §2.2 `SegmentPlan` ES2024 backtracking for `\s+(.+)$` (`j6-marked`) and `+1` overlap resume, and fix §2.1 `VM_FLAG_MATH_PRISTINE_LOCKED` verification + `sync_state_from_heap`/`RealmTemplate` sync + `IBEX_AOT_ABI_VERSION = 3` + `GetById`-PC guard order.
- **`0018.004` — `READY`**: Clean and scoped; implementation note only — pass `-x c - -x none <rt_lib>` to Clang so `libibex_aot_rt.a` is not parsed as C source.
