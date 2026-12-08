# LLP 0021 Blind Review — Grok (Seat 5, weight 5)

- **Date:** 2026-12-06
- **Command:** `grok -p -m grok-4.7 --effort xhigh`
- **Reviewed:** `llp/0021-real-world-builtins-keyed-access-and-pgo-aot.research.md` + `llp/0021.000`–`0021.003`

I'll review the Wave 4 LLP suite against the live VM, AOT, heap, and rules, and report only fundamental issues. Reading the drafts and the constraints they depend on.The drafts make concrete claims about caches, the AOT seam, GC, and fuel. I'll check those against the VM, AOT, and heap code before judging the designs.Five fundamental issues. The symbol-immediate and bit-31 disjointness claims hold. The dict-epoch story is sound if attribute updates bump it.

## 1. Bounded-fuel C `RegExp` charges the wrong amount and picks the path from the slice

`0021.001` §2.4 runs the C matcher whenever `fuel_budget_left > 1 + (slen >> 6)`, and otherwise falls into Rust. Those two paths do not charge the same fuel, and the choice depends on where the call sits inside the current slice.

Rust charges `steps_used` through `charge_runtime_fuel` (`crates/ibex-vm/src/regexp_js.rs:183-216`). A single-atom fast match always costs **1** step (`crates/ibex-vm/src/regexp_exec.rs:332-340`). `charge_runtime_fuel` also checks the deadline, settles the slice into `fuel_spent` / `fuel_remaining_u64`, and handles nested overdraw (`crates/ibex-vm/src/fuel.rs:162-186`). The C gate exists so this stays on one path: `dispatch_native.c:911-912` allows the fast path only when `fuel_remaining_u64 == UINT64_MAX`.

`1 + (slen >> 6)` is a different function of the string. A `--step-fuel 1` resume refills a 1-unit slice, fails `budget > cost`, and takes Rust. An unstepped run with a full slice takes C. Same program, different `fuel_spent`, and a budget that covers the C cost but not `steps_used` completes in one schedule and raises `BudgetExceeded` in the other. A hit that falls through to Rust after the C subtract charges twice.

Charge the same `steps_used` the Rust executor would, through `charge_runtime_fuel` (or bail to Rust before subtracting anything). Keep the existing `g`/`u`/`y` reject at `dispatch_native.c:926` on every new kind. Kind 4/5 misses can stay in C only after that charge matches.

## 2. `Object.assign` shape-clone treats "no accessors" as `[[Set]]`

`0021.001` §2.1 copies `src_sh` onto an empty target when `shape_assign_cache` hits and `obj_proto_assign_clean_epoch == proto_epoch`. That epoch is `is_obj_proto_assign_clean`: `Object.prototype` has a null prototype and no accessors (`crates/ibex-vm/src/object_fast.rs:19-34`, used at `382`). It does not look at non-writable data.

Lockdown clears `PROP_WRITABLE | PROP_CONFIGURABLE` on intrinsic data properties (`crates/ibex-vm/src/lockdown.rs:540-544`). ES `[[Set]]` on `Object.prototype.toString` / `constructor` / `valueOf` must return false, and `Object.assign` must throw. Shape-clone creates an own property instead. Those keys show up in real assign traffic.

The slow path has the same hole: an inherited data property `break`s out of the prototype walk (`crates/ibex-vm/src/object.rs:934-941`) and then defines an own property. Baking the accessor-only epoch into C makes that the hot, believed-correct path under the default lockdown mode.

Clone only when every source key is absent on `Object.prototype`, or the inherited data property is writable. Under lockdown, shapes that contain `constructor`, `toString`, `valueOf`, or `hasOwnProperty` miss.

## 3. The C AOT seam drops verification, and restoring `entry_fp` only on success drops the caller

`0021.003` §2.1 says the caller has already required `cfm->code != NULL`, citing `emit.rs:1259`. That line is the compact-tier branch. Full tier calls `ibex_aot_dispatch_interpreted` with no null check (`crates/ibex-aot/src/emit.rs:1203-1204`). The null check and `ibex_slow_verify_fn` live in `_compact_call` (`crates/ibex-aot/src/emit_ic.rs:321-324`). `ensure_verified` is what installs `code` (`crates/ibex-vm/src/modules_rt.rs:435-446`). A C seam that jumps through `cfm->code` on the full-tier path executes a null code pointer for the first call to an unverified callee.

`enter_c_dispatch` only publishes `vm_ptr` and calls `ibex_dispatch_enter` (`crates/ibex-vm/src/aux_budget.rs:174-187`). Deadlines, the profiler, and `nested_rust_depth` are not there. They run in `ibex_slow_budget` and `charge_runtime_fuel`. Skipping `enter_c_dispatch` does not skip them, as long as `vm_ptr` is already set.

`entry_fp` must be restored on `DISPATCH_BUDGET` too. `aot_rt.rs:413` restores it unconditionally. Resume continues at `cur_ip` via `enter_c_dispatch` (`crates/ibex-vm/src/fuel.rs:659-664`). `OP_RET` returns `DISPATCH_OK` when `fp == entry_fp` (`crates/ibex-vm/src/dispatch_call.inc.c:13-18`). Leaving `entry_fp` on the interpreted callee ends the turn there and abandons the AOT caller, whose C frame is already gone.

Keep `ibex_slow_verify_fn` when `code == NULL`. Restore `entry_fp` on every return, including budget.

## 4. One `write_barrier` after a `PackedValues` memcpy does not remember the array

`0021.002` §2.2 copies a `SmallValue` slice into an old-gen store and fires one write barrier. `write_barrier_sv` remembers the container only when that specific value is a nursery pointer (`crates/ibex-heap/src/gc.rs:343-350`). `check_write_barrier` does the same (`crates/ibex-vm/src/dispatch_abi.h:670-680`). Minor GC scans every slot only after the container is on the remembered set (`crates/ibex-heap/src/gc.rs:678-688`, then `scan_cell_pointers`).

One filtered barrier leaves the other nursery pointers untracked. The next minor GC, including `IBEX_GC_STRESS=1`, drops them.

After the copy, if the destination is old-gen and any copied word is a nursery pointer, call `remember_container` / `ibex_slow_write_barrier` once on `dst_store`. That single remember is container-granular. `write_barrier_sv` of one slot is not.

## 5. `PIC_FN_NAME` reads the wrong string from the wrong module

`0021.000` §2.4 reads `vm->funcs[fn_id].name_str` when `cl->mod_id == cur_module_id`. `vm->funcs` is the active module's table. The real `.name` comes from `modules[closure.module_id].func_metas` (`crates/ibex-vm/src/descriptor.rs:1071-1078`). The same function maps `"<anonymous>"`, `"<arrow>"`, `"<ctor>"`, and `"<class>"` to `""` (`1094-1099`) and returns nothing when `FLAG_FN_NAME_DELETED` is set (`1064-1067`). A direct C load shows those sentinels as names and ignores a deleted `.name`. React SSR's `.name` reads are this property.

Miss unless the closure's own module string is already materialized, the deleted flag is clear, and the four sentinels have been turned into the empty string. `PIC_ABSENT` for `.defaultProps` / `.$$typeof` / `.displayName` on a clean `SYNTH_SHAPE_FUNCTION` is fine. Do not share one cached name string across all functions with that synth shape.

## Forks

**`0021.000` §3.** Bit 31 is free: symbol ids stop at `MAX_SMALL_ID` (`crates/ibex-value/src/lib.rs:346`, `419`). Keep integer keys in that cache. Proto entries still store a holder offset (`crates/ibex-vm/src/object.rs:783-786`), so they must use `has_nursery_proto_pic` and `proto_epoch`, and major GC must drop them. Dict shapes are unshared (`shape.rs:753-771`). An add appends a slot in place (`object.rs:411-419`) and does not need an epoch bump. A delete installs a new id (`object.rs:1290-1306`). An attribute change or a dict freeze keeps the id (`shape.rs:673-682`, `591-602`), so `dict_epoch` has to bump there. `Array.prototype[Symbol.iterator]` is the `ArrayValues` native, already checked by `check_array_iterator_unmodified` (`iter_ops.rs:609-633`) into `fast_array_valid_epoch`. Use that for the get. `refresh_array_proto_clean_epoch` does not look at the iterator (`ic_cache.rs:270-303`).

**`0021.001` §3.** Clearing `ShapeKeysCache` on every GC is the sound choice. Any `sv_arr_ptr` left in `VmState` across a minor GC is a moving pointer, and it is not a root. Species: `proto_epoch` does not move on an in-place `"constructor"` write (`object.rs:913-918` only special-cases symbols and `"next"`). Keep the live read in `is_array_species_clean` (`ic_cache.rs:393-419`), or bump `proto_epoch` on `"constructor"` and `Symbol.species`. RegExp fuel is issue 1.

**`0021.002` §3.** Write barrier is issue 4. `fast_array_map` re-reads the header every iteration and uses `elem_has` / `elem_get` when the fast load misses (`async_fast.rs:217-269`). The same loop is enough for `filter` / `reduce` / `some`. `find` must feed holes as `undefined` on holey elements, which the RFC already says. A stack `[Value; 8]` in `builtin_call_super` is enough. A C `CallSuper` path is not.

**`0021.003` §3.** Seam is issue 3. `frame_backed` is the same register array `dispatch.c` already uses. The compact loss is the `noinline` helper per property op, not the 24-byte probe. `entries[0]` alone misses when the hot shape sits in slot 1–3 (`dispatch_obj.inc.c:169-173`). Promote the `<= 32` reg loops to `Tier::Full`. A small ranking bonus for direct callees of top-fuel functions is optional and does not affect soundness.
