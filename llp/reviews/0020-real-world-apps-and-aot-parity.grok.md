# LLP 0020 Blind Review — Grok (Seat 5, weight 5)

- **Date:** 2026-12-06
- **Command:** `grok -p -m grok-4.7 --effort xhigh`
- **Reviewed:** `llp/0020-real-world-apps-and-aot-parity.research.md` + `llp/0020.000`–`0020.004`

---

I'll review the LLP 0020 set against the codebase only: read the documents, then check each load-bearing claim in the VM, heap, compiler, and AOT sources.The RFCs make specific line-level claims. I'll check those sites in the VM, heap, compiler, and AOT code before judging soundness.Auto-compacting conversation (80% full)...
Conversation compacted.
The diagnosis is settled. I am rechecking the load-bearing line numbers so the citations match the current tree before I write the review.The problem statements hold. None of these RFCs is the wrong problem, and none should be cut. Five load-bearing designs are wrong as written.

## 1. `GetFrameArg` reads a register region that does not exist

`0020.002` says `arguments[i]` can read `fp->regs[idx]` from a preserved incoming-arg region, and that the sound cut is "no writes to named parameters." Temps and spills start at `num_params` (`crates/ibex-compile/src/lower.rs:139`). Extra arguments live past that index only until the first local allocation. The compiler already snapshots them at pc 0 because those registers are overwritten (`crates/ibex-compile/src/spill.rs:339-345`, `NewRestArray` at line 343). React `createElement`'s `arguments[i]` for extra children is exactly `idx >= num_params`, which is the case the RFC cites as the win.

Integer keys are not the only hole. `arguments.callee` is a strict `%ThrowTypeError%` accessor (`crates/ibex-vm/src/es2024_ops.rs:780-803`), and `arguments.length` is an own data property. A non-integer fallback that only walks `Object.prototype` misses both.

Scalarize only `arguments.length` with `LoadArgCount`. Keep materializing `arguments[i]`, or pin a dedicated entry copy of `argc` slots that spill analysis cannot reuse. Do not read `fp->regs[idx]` for `idx >= num_params` after pc 0.

## 2. `ept_used_lens` is a second high-water mark, so a later Rust append overwrites a live suffix

`0020.003` adds `ext_used_lens: Vec<u32>` and has C write `vm->ept_used_lens[id] = new_byte_len` while leaving the old cell's `byte_len` unchanged. The unique-tip check that actually runs is `ExternalPayload.used_len == expected_used` (`crates/ibex-heap/src/gc.rs:499-511`). `string_concat_values` passes the old cell's `byte_len` as that expected length (`crates/ibex-vm/src/string_ops.rs:1189-1195`) and then allocates a new cell (`string_ops.rs:1217-1223`). After a C append that updates only the mirror, a Rust concat of the old cell still sees `used_len == byte_len` and writes into the new cell's suffix.

`IBS0` restore sets `used_len = data.len()` and has no separate counter (`crates/ibex-vm/src/snapshot_restore.rs:179`). A `Vec` realloc also dangles the raw `VmState` pointer between `sync_state_from_heap` calls. The C sequence also skips `MAX_STRING_LEN` (`crates/ibex-vm/src/string.rs:17`, enforced at `string_ops.rs:1164`).

Point C at `ExternalPayload.used_len`. Update it in the same order as Rust: check, write bytes, set `used_len`, then allocate the new `StringExternalCell` through the GC path (`gc_stress` refuses a raw nursery bump, `crates/ibex-heap/src/gc.rs:403-406`). Refresh any C pointer on realloc and on restore. Reject `total_units > MAX_STRING_LEN`. Leave ropes descoped.

## 3. `idx == len` append skips inherited index setters and the elements kind

Writable `length` when `props` is null and the cell is not frozen does hold (`crates/ibex-vm/src/object_es2024.rs:338-346`). The new hole is the index. `OP_PUT_BY_VAL` only stores when `idx < len` (`crates/ibex-vm/src/dispatch_obj.inc.c:365`). At `idx == len` the index is not an own element, so `[[Set]]` must run an inherited index setter. The RFC gates that append on `props == 0`, `!FLAG_FROZEN`, and `len < cap` (`llp/0020.000-unified-gc-resilient-property-and-length-caches.rfc.md:55-56`) and does not require `proto == array_proto` or `is_array_proto_clean`. The OOB get in the next bullet does. Under `--no-lockdown` that append bypasses `Array.prototype[i]` and any custom prototype setter.

`ek == 0` is packed doubles and stores only numbers, and only inside the existing double length (`dispatch_obj.inc.c:377-383`). An append of a non-number into that storage is a kind transition, which the RFC does not mention.

Use the same prototype gate as the OOB get, plus `is_array_length_writable`, `len < cap`, and an elements-kind check. Numbers may append into packed doubles. Anything else transitions or takes the slow path.

## 4. `PIC_ADD_OVERFLOW`'s first overflow cell is not a GC safepoint

The RFC nursery-bumps a 32-byte overflow cell when `ov_off == 0`, stores the value, then barriers (`llp/0020.000-unified-gc-resilient-property-and-length-caches.rfc.md:41-43`). `pack_sv` can call `ibex_slow_box_double` and replace `cage` (`crates/ibex-vm/src/dispatch_abi.h:585-594`). Existing `PIC_ADD_INLINE` packs first, bails on `vm->status`, and reloads the object from the frame (`crates/ibex-vm/src/dispatch_obj.inc.c:180-189`). Existing overflow stores reload `ov_off` after that pack (`dispatch_obj.inc.c:190-200`). `write_own_slot` packs before `alloc_gc`, then `write_barrier_ptr` on the new overflow (`crates/ibex-vm/src/object.rs:243-300`). `IBEX_GC_STRESS=1` makes every nursery bump return `None` (`crates/ibex-heap/src/gc.rs:403-406`); the existing constructor bump already bails in that case (`crates/ibex-vm/src/dispatch.c:294`).

A cell bumped before `pack_sv`, or bumped under `gc_stress`, is unrooted across a moving collection. Copy the `PIC_ADD_INLINE` order: refuse the bump under `gc_stress` or a full nursery, pack first, reload the object and the overflow pointer from the frame, re-check shape, slot, and cap, then store and barrier. Slow-path the first overflow allocation.

## 5. `AsyncAwait` adopts every native `PromiseCell` and still calls the driver from Rust

`is_promise` is cell kind (`crates/ibex-vm/src/promise.rs:64-71`). Adoption happens only when the cell's proto is the intrinsic `promise_proto`, it has no own props, and `Promise.prototype.then` is clean (`promise.rs:178-186`). `is_promise_then_clean` checks that intrinsic, not the instance (`crates/ibex-vm/src/object_fast.rs:63-70`). A `class P extends Promise` instance fails the proto check and must `Get` `"constructor"` (user code) and wrap in a new `%Promise%`, which is an extra microtask. Thenables enqueue `PromiseResolveThenableJob` and never run `.then` inline (`promise.rs:189-232`).

The RFC attaches a resume reaction to every native `PromiseCell` whose intrinsic `then` is clean (`llp/0020.004-native-async-await-and-packed-array-map.rfc.md:36-38`). That skips the constructor check and one tick. The same section still runs `driver` via `vm.call_value` inside a Rust builtin. A nested call does not surface `OutOfFuel` to the host: that return requires `prev_active == 0` (`crates/ibex-vm/src/vm.rs:1419-1434`).

Delete the `call_value(driver)` sketch. Keep the non-reentrant trampoline (`AsyncAllocPromise`, `AsyncResolve`/`AsyncReject`, `AsyncAwait`). `AsyncAwait` uses the `resolve_promise` predicate for a direct reaction. Subclasses and thenables go through the existing thenable job and propagate `BudgetExceeded`. A primitive stays one tick. Do not elide it.

`Array.prototype.map` in the same RFC is a separate break. It reads dense elements with no `elem_has` (`llp/0020.004-native-async-await-and-packed-array-map.rfc.md:52`). `builtin_array_iter` captures `len` once (`crates/ibex-vm/src/array_generic.rs:831`) and skips holes (`array_generic.rs:849-860`). Restrict the fast path to packed elements, keep that captured length, and re-check kind and holes after every callback. Species is already read once before the loop (`crates/ibex-vm/src/es2024_wave2.rs:480`); caching that read is fine.

## Verdicts

**`0020.000` — REVISE.** Stale full-PIC, cold `mega_get`, hash collapse, and the 4-slot `obj_len` cache are real. Old-gen proto caching is sound if recording stays on `!is_nursery(holder)`, minor GC clears pointer-keyed `by_val_*` without bumping `proto_epoch`, and major GC still bumps. The `CallProp0` hoist already snapshots the callee once (`crates/ibex-aot/src/loop_emit_obj.rs:178-190`); do not keep a nursery callee across an allocating loop. `dict_epoch` cannot live in the upper bits of `ByValEntry` (`crates/ibex-vm/src/abi.rs:71-78`). Widen the entry, and bump on the in-place dict insert in `crates/ibex-vm/src/descriptor.rs:402-418` as well as `crates/ibex-vm/src/object.rs:411-418`. Fix issues 3 and 4 before implementation.

**`0020.001` — REVISE.** `break` at `crates/ibex-aot/src/select.rs:953-955` is a real hottest-prefix bug, and the 48-function / 16 KiB pre-cap is `select.rs:314-318`. Replacing `break` with `continue` does not hit the KiB targets while selection measures today's full emitter (`select.rs:919-922`) and counts `other_text_bytes` in `used` (`select.rs:945`). `parseSse` stays off `compact_ics` (`crates/ibex-aot/src/emit.rs:260-262`). Choose the tier first, measure that tier, and pack those sizes. Keep `Tier::Full` for the numeric kernels, and keep frame-backed whenever `label_pcs.len() > 64` (`emit.rs:202`) so the fuel backedge still spills into `fp->regs` (`emit.rs:168-178`). Two-tier emission plus one shared runtime is the design that makes the budget real. A `select.rs`-only change leaves Prettier and GraphQL at zero compiled functions.

**`0020.002` — REVISE.** Cut general `GetFrameArg` (issue 1). `DefineOwnById` can stay on its own `ic_u8`, recorded only after a successful default-attribute data define on `CELL_OBJECT`. Do not lower class fields to `PutById`. Extensibility is a shape flag, so a PIC recorded on the extensible shape misses after `preventExtensions`. `ForInKeys` can delegate to the existing enum cache: integer indices are already sorted first. The constructor hint must change the bump with the cap. Today that path is hard-coded to cap 8 and 48 bytes (`crates/ibex-vm/src/dispatch.c:330-333`). Different caps may share shapes. `PIC_OWN_INLINE` already checks `slot < cap`.

**`0020.003` — REVISE.** Lifting the existing unique-tip append into C is the right approach. The parallel `ept_used_lens` array is the wrong mechanism (issue 2). One-byte plus two-byte widening stays on the Rust path. Empty-string identity stays as it is.

**`0020.004` — REVISE.** Commit to the trampoline and the `resolve_promise` predicate (issue 5). The packed `map` path has to honor holes and the captured length. The head-indexed async-generator queue is a small compile change and can stay.
