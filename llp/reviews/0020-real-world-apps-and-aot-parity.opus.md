# LLP 0020 Blind Review — Opus (Seat 4, weight 4)

- **Date:** 2026-12-06
- **Command:** `claude -p --model opus --effort xhigh`
- **Reviewed:** `llp/0020-real-world-apps-and-aot-parity.research.md` + `llp/0020.000`–`0020.004`

---

# LLP 0020 panel review: one blind seat

The RFCs diagnose the problems correctly, and the core GC claim holds: minor GC never moves old-gen cells (gc.rs:661-809), so caching prototypes that live in old-gen across minor GCs is sound. Four of the five RFCs still need revising before implementation.

## 1. 0020.002 §2.4: `GetFrameArg` reads argument registers after they've been overwritten (unsound)

**Issue.** The RFC reads `arguments[i]` from `fp->regs[idx]`, a "preserved incoming-arg region." That region doesn't exist.
- A frame has `max(argc, nregs)` registers, and the arguments are copied into `regs[0..argc)` (dispatch.c:327, 342-343).
- Registers from `num_params` upward are the function's own locals and temporaries.
- spill.rs:339-345 says so directly: incoming arguments must be captured "at instruction 0 BEFORE any local/spill init writes to registers >= num_params (which would clobber extra args)."

**Why it's fundamental.** The target case is React's `createElement(type, config, children)`, which reads `arguments[3+]`. Those are extra arguments past the parameters, so the RFC would return garbage there. The fallback for non-index keys is also wrong: `arguments["length"]` and `arguments["callee"]` don't come from `Object.prototype`. The section also reads as an unresolved back-and-forth ("Wait —…"), not a spec.

**Instead.** Keep the instruction-0 capture that already exists (`raw_args_reg` via `NewRestArray`, spill.rs:341-345, arguments.rs:26-27). Drop only `TagArgumentsObj (502)`, which is the expensive part: an object allocation, interning "0".."N", and defining `length`/`callee`/`Symbol.iterator`.
- Lower `arguments.length` to `GetLength raw`.
- Lower `arguments[i]` to a read of `raw` when the key is an array index, and tag lazily for any other key.
- Keep the "no parameter writes" rule for sloppy-mode functions with simple parameters.

That needs no frame-layout change and still removes the 14k `TagArgumentsObj` calls.

## 2. 0020.004 §2.1: wrong check for `await` on a native promise, and the native-callback designs can't pause

**Wrong check.** Per spec, `await v` runs `PromiseResolve(%Promise%, v)`, which checks `IsPromise(v)` and `v.constructor === %Promise%`, then calls `PerformPromiseThen` directly. It never looks up `then`.
- The RFC gates on `is_promise_then_clean` (object_fast.rs:63-80). That's the guard `resolve_promise` uses for a different operation (promise.rs:178-187).
- Under `--no-lockdown` with a patched `Promise.prototype.then`, the fallback calls the user's `then`, which ES2019+ forbids (test262 `await-monkey-patched-promise`).
- Promise-subclass instances, or promises with an overridden `constructor`, must take the extra-tick thenable path. The RFC doesn't require that.

**Can't pause.** The `AsyncRun` and reused-`AsyncResume`-NativeFnCell designs put a native function in the reaction slot, and that function calls the driver.
- The microtask drain can only pause bytecode closures (`enter_closure_inner(…, allow_pause)` returns `PausedFrame`, promise.rs:444-461).
- Native callbacks run through `call_value` under `nested_rust_depth`. Running out of fuel there returns `Err(BudgetExceeded)` and fails the turn (promise.rs:483-495), which breaks `--step-fuel 1`.
- The "one continuation reused across awaits" saving already exists: `fulfilled` and `rejected` are created once per async call (resumable.rs:1347-1353).

**Instead.** Adopt only the trampoline and delete the `AsyncRun`/`async_step_driver`/`AsyncResume` text.
- Keep `AsyncStep`, `AsyncFulfilled` and `AsyncRejected` as bytecode.
- Add leaf builtins that never call JS: `AsyncAllocPromise`, `AsyncResolve`, `AsyncReject`, and `AsyncAwait(v, f, r)`.
- `AsyncAwait` replaces `Promise.resolve(v).then(f, r)` at resumable.rs:1403-1411, which today also reads the mutable global `Promise`.
- Fast-path guard: `proto == promise_proto && props.is_null()` and `Promise.prototype.constructor` is the unmodified `%Promise%`, cached per `proto_epoch`. When it passes, call `perform_promise_then(v, f, r, NULL)` whatever `then` is.

## 3. 0020.000 §2.2: `PIC_ADD_OVERFLOW` as written is unsound, and cached "add" entries already ignore setters added later

**Missing capacity check.** An overflow index is `slot − inline_cap`, and inline capacity belongs to each object, not to its shape (object.rs:207-214).
- Objects with the same shape do have different capacities: `NewObject` takes it from its operand (dispatch_obj.inc.c:10), the construct fast path hardcodes 8 (dispatch.c:333), and 0020.002 §2.2 adds per-constructor capacities.
- That's why `PIC_OWN_OVERFLOW` stores the capacity in `aux_u32` and C checks `(meta>>16) == e->aux_u32` (object.rs:583-588; dispatch_obj.inc.c:89, 190).
- The RFC's ADD_OVERFLOW uses `aux_u32` for `new_shape_id` and checks only `ov_off != 0 && slot < ov_cap`. An entry recorded on a capacity-8 object then writes the wrong overflow slot of a capacity-12 object with the same shape.
- The same applies to ADD_OVERFLOW in `mega_put` and `by_val_put`.

**Setter bypass (already in the code).** `PutById` records `PIC_ADD_INLINE` with epoch 0 (object.rs:1012-1019), and C never checks the epoch on ADD (dispatch_obj.inc.c:180-189).
- Concretely: once `o.x = 1` is cached for a `B extends A` instance, a later `Object.defineProperty(A.prototype, 'x', {set…})` is bypassed. User class prototypes stay mutable even under lockdown.
- 0020.002 §2.1 contrasts its new opcode with PutById "needing" an epoch check, but PutById doesn't do one.
- This RFC adds more ADD entries on the same unchecked path.

**Instead.**
- Pack the capacity into ADD_OVERFLOW's `slot` field (`cap<<16 | ov_idx`) and check it.
- Record PutById ADD entries with the real `proto_epoch` and check it in both the interpreter and AOT code. DefineOwnById entries can skip this check.
- Land both fixes before adding `mega_put`.

## 4. 0020.001 §2.1–2.2: the compact tier already exists, so a second emitter isn't needed

**What already exists in emit.rs:**
- Registers kept in the frame (`frame_backed`, emit.rs:202).
- Shared out-of-line helpers (`use_ool_helpers`, emit.rs:203).
- One-call property lookups (`compact_ics`, emit.rs:260-262, which emits `{prefix}_compact_get_by_id` plus a slow call, emit_ic.rs:592-607).

`parseSse` reaches 85 KiB because those switches are keyed on size thresholds (`code_len > 2048`, label counts, register counts), not because the mode is missing.

**Moving helpers into `libibex_aot_rt.a` buys little.** It saves one roughly 5-10 KiB copy per binary, hides that code from the `__TEXT` measurement, and adds a cross-crate interface that needs an ABI bump.

**Part of the ranking diagnosis is wrong for the benchmark setup.** `--aot-select auto` (real-apps.mjs:1091) builds a manifest (main.rs:338-340), so weights come from select.rs:242-251. The `loop_bonus + code_len` ranking at select.rs:902 only runs when there's no manifest.

**Instead.**
- Compute a `Tier` once in `analyze` and set `frame_backed = use_ool_helpers = compact_ics = (tier == Compact)`.
- Keep the clearly right parts: change `break` to `continue` at select.rs:955, rank by density in both scorers, and make AOT failures loud in the harness (real-apps.mjs:1092-1098).
- Drop `emit_compact.rs` and `dispatch_aot_helpers.c` unless measurement after the re-keying shows they still matter.
- Check that the RFC's own "Full tier if `loop_cfg` fires" rule doesn't put `parseSse` in the Full tier. Loops that `loop_cfg` handles are emitted twice (emit.rs:303-315).

## 5. 0020.000 §2.3: `str_cached_hash` writes a hash that Map/Set will disagree with

**Issue.** The `hash` field at +8 is not unused space.
- Allocation stores the exact `fnv1a_bytes` value there (string.rs:402).
- Map/Set hashing trusts any non-zero value in it (collection_hash.rs:36-43).
- If C stores `fnv1a | 1`, a string whose FNV-1a is even hashes differently from a same-content string without a cached hash. `map.get(k)` then misses keys that are present.

**Instead.** Store exactly `fnv1a_bytes(raw)`, with 0 still meaning "not computed", and apply any non-zero forcing only when computing the cache index.

## Verdicts

- **`0020.000`: REVISE.** The stale full-PIC trap is real: a stale same-shape entry skips `mega_get` (dispatch_obj.inc.c:61-79, 118-128), and the full-PIC branch never refreshes it (slow.rs:537-543). Fix issues 3 and 5. Also:
  - The `idx == len` array append needs the same `is_array_proto_clean` check as the out-of-bounds read.
  - A single global `dict_epoch` will mostly miss while a dictionary is still being filled (MiniSearch indexing).
- **`0020.001`: REVISE** per issue 4.
- **`0020.002`: REVISE.**
  - §2.1–2.3 are sound.
  - The for-in fast path already exists (es2024_wave2.rs:1002-1056), so §2.3 only swaps its key collection for `ShapeEnumCache`.
  - In §2.1, only an existing property with exactly `PROP_DEFAULT` attributes may take the own-property cache hit. A non-enumerable property must not, because CreateDataProperty has to make it enumerable.
  - Rewrite §2.4 per issue 1.
- **`0020.003`: READY.** The rule mirrors the existing Rust path (string_ops.rs:1177-1227, gc.rs:499-512). The raw-pointer-plus-resync approach is the same one `ept_entries` already uses (vm.rs:722-727). Add `new_units <= MAX_STRING_LEN` to the C check.
- **`0020.004`: REVISE** per issue 2. The head-indexed queue is fine. The `map` fast path is fine and doesn't change resumability, since the current builtin already calls back through `call_value` (array_generic.rs:868).

**Applies to all five:** several target files are within 60 lines of the enforced 1,500-line limit: slow.rs and gc.rs at 1491, vm.rs at 1490, array_generic.rs at 1485, promise.rs at 1477, resumable.rs at 1448, emit.rs at 1444. The research doc promises "clean feature splits," but no RFC names one. Each RFC's file budget should list its split, or `caps.mjs` will block landing.
