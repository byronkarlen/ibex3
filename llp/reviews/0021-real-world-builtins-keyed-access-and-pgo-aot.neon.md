# LLP 0021 Blind Review — Neon (Seat 1, weight 1)

- **Date:** 2026-12-06
- **Model:** `gemini-4-neon` (read-only blind research subagent `f1ab98fe-66bd-4b71-818b-faa94efa1013`)
- **Reviewed:** `llp/0021-real-world-builtins-keyed-access-and-pgo-aot.research.md` + `llp/0021.000`–`0021.003`

# Wave 4 LLP Suite Review (`0021` + `0021.000`–`0021.003`)

Below are the **5 fundamental issues** found by verifying the draft RFCs against the live codebase, ordered most serious first, followed by concise answers to the §3 directional forks tied to them.

---

### 1. `0021.001` §2.4 (`RegExp.{test,exec}` bounded-fuel C path): mutates a stale `vm->fuel_budget_left` and breaks `--step-fuel 1` deterministic fuel parity

**Why it is fundamental:**
1. **Stale/lost fuel register bug in BOTH interpreter and AOT:** `0021.001` §2.4 proposes removing `vm->fuel_remaining_u64 == UINT64_MAX` at `crates/ibex-vm/src/dispatch_native.c:911` and decrementing `vm->fuel_budget_left` inside `ibex_try_call_native_fast`. That breaks the live calling convention:
   - In `crates/ibex-vm/src/dispatch.c:599-606`, `budget` is held in a local register inside `ibex_dispatch_enter`; `PREP_SLOW(); vm->fuel_budget_left = budget;` only runs on line 606 *after* `ibex_try_call_native_fast` returns `0`.
   - In `crates/ibex-aot/src/emit.rs:1221, 1225, 1379, 1383`, AOT calls `ibex_try_call_native_fast` without `SAVE_BUDGET()` before or `RELOAD_BUDGET()` after.
   - Inside `ibex_try_call_native_fast`, `vm->fuel_budget_left` is stale from the previous slow path, and any decrement is silently discarded or overwritten.
2. **Deterministic fuel-parity violation (`--step-fuel 1` vs `--fuel N`):** Exact `fuel_spent` parity across normal execution, `--step-fuel 1`, and interpreter vs AOT is a hard invariant (`crates/ibex-aot/tests/aot_integration.rs:1386-1400`, `crates/ibex-vm/src/regexp.rs:1260-1322`, `crates/ibex-inspect/tests/inspect_integration.rs:775-830`). Under `0021.001` §2.4, `budget <= cost` (with `cost = 1 + (slen >> 6) >= 1`) is **always true** under `--step-fuel 1`, forcing every call to bail to Rust `builtin_regexp_test` (`crates/ibex-vm/src/regexp_js.rs:618-627`), which charges `steps_used` from `regexp_exec.rs` (`1` for `try_fast_single_atom` / `first_ascii_mask` at `regexp_exec.rs:332-350, 387-398`, and NFA loop steps for literal prefix search at `regexp_exec.rs:569-618`). A larger fuel slice would take the C path and charge `1 + (slen >> 6)` — diverging `fuel_spent` and pause points across fuel quanta.

**What to do instead:**
- Pass the live `uint32_t *budget_io` (or flush/reload `budget` around bounded C regex dispatch) rather than touching `vm->fuel_budget_left`.
- Unify the cost between C and Rust for every `RegExpFastEntry` kind: for `kind ∈ {1, 2, 3}` (`slen <= 4096`), `regexp_exec.rs:339, 344, 348, 388, 392, 396` **already** returns `steps_used = 1`. Charging `1` in C whenever `*budget_io > 1` (and matching the exact same `1` or unified formula in Rust for `kind == 4` literal scan before entering the NFA) preserves bit-exact deterministic fuel parity under `--step-fuel 1`.

---

### 2. `0021.000` §2.1–2.2, `0021.001` §2.2, `0021.002` §2.1–2.2: Multiple `--no-lockdown` invalidation, `dict_epoch`, and `RealmTemplate` soundness holes

**Why it is fundamental:** Four load-bearing invalidation assumptions in the RFCs do not hold in the live VM:
1. **`proto_epoch` is NOT bumped on key `--no-lockdown` prototype/constructor writes (breaks `0021.000` §2.1 `Array[Symbol.iterator]` and `0021.001` §2.2 `array_species_clean_epoch`):**
   - `crates/ibex-vm/src/descriptor.rs:839-862` (`Object.defineProperty`) only bumps `proto_epoch` when `new_attrs != cur.attrs || new_is_acc`. Overwriting an existing data property on a prototype with unchanged attributes — e.g. `Object.defineProperty(Array.prototype, Symbol.iterator, { value: custom })` or `Object.defineProperty(Array.prototype, "constructor", { value: Fake })` — mutates the slot in place **without bumping `proto_epoch`**.
   - `Array` (`intrinsics.array_ctor`) is a `NativeFnCell` whose `.props` object does **not** carry `SHAPE_FLAG_IS_PROTO` (`crates/ibex-vm/src/vm.rs:515-536` only marks `*_proto`, never constructors or their `.props`). Mutating `Array[Symbol.species]` never sets `is_proto` (`descriptor.rs:838`, `object.rs:913`). That is why live `ic_cache.rs:393-430` (`is_array_species_clean`) performs a live check rather than trusting `proto_epoch`.
   - Also, `vm->array_values_fn` (`0021.000` §2.1) is a `HeapPtr32` not currently rooted in `Intrinsics` (`crates/ibex-vm/src/vm_config.rs:72-138`); without rooting it (or clearing/re-deriving on every GC in `sync_state_from_heap`), copying GC leaves a dangling pointer.
2. **`0021.000` §2.2 `dict_epoch` invariant is unsound with `PIC_ABSENT` / `PIC_PROTO_*` and `by_val_has_own`:**
   - §2.2 claims *"`!is_proto` dict-shape add does NOT break existing slots; only slot-moving/attr-changing/delete mutations bump `dict_epoch`"*. **False:** `object.rs:411-419` and `descriptor.rs:402-421` add keys to a dictionary shape **in place** with the same `shape_id`. If `by_val_get` caches `PIC_ABSENT` or `PIC_PROTO_*` (which §2.2 simultaneously adds) for a dict shape, adding key `k` shadows the prototype/absent lookup while keeping the same `shape_id` and `dict_epoch`, returning stale values.
   - `Object.defineProperty` on an existing dict property (`descriptor.rs:839-850` -> `shape.rs:673-683` `derive_with_updated_attr`) and `put_own_prop_with_attrs` (`object.rs:402-409`) also mutate dict `attrs` in place with the same `shape_id` without bumping `proto_epoch` when `!is_proto` (making a property read-only or an accessor).
   - `ibex_rt_by_val_has_own` (`crates/ibex-vm/src/dispatch_ic.c:382-414`) reads the same `by_val_get` table; adding `PIC_PROTO_*` and `PIC_DICT_*` without updating `has_own` breaks `Object.hasOwn` / `hasOwnProperty`.
3. **`0021.002` §2.2 `ArrayAppendIterable` checks the wrong guard:** `is_array_proto_clean` (`ic_cache.rs:270-304`) only checks that `Array.prototype` and `Object.prototype` have no indexed properties or accessors; it does **not** check `Array.prototype[Symbol.iterator]` or `%ArrayIteratorPrototype%.next`! Live `iter_ops.rs:1191` calls `builtin_is_fast_array` (`check_array_iterator_unmodified`, `iter_ops.rs:609-634`) for that reason. Using `is_array_proto_clean` violates ES2024 spread semantics under `--no-lockdown`.
4. **`0021.002` §2.1 `object_rest_cache` is unsound across `RealmTemplate` resets:** The RFC claims *"Invalidate on major shape reset (none needed for immutable shapes)"*. **False:** `RealmTemplate::reset_from_template` (`crates/ibex-vm/src/realm_template.rs:732-734, 976-1185`) rewinds `vm.shapes` to `tmpl.shapes`, so shape IDs allocated in turn 1 are **reused for different shapes in turn 2** — causing cross-turn shape confusion and wrong slot reads/writes unless cleared. (Also: `inline_cap` is per-object, not per-shape, so `kept_slots` must check per-instance `src_icap`; non-excluded Symbol keys must be preserved; and old-gen `dst` needs a write barrier.)

**What to do instead:**
- Bump `proto_epoch` in `descriptor.rs:839-862` (and `object.rs:913-919`) on **any** own-property mutation to a `SHAPE_FLAG_IS_PROTO` object, and mark `array_ctor.props` with `SHAPE_FLAG_IS_PROTO` (or bump `proto_epoch` on `SYM_SPECIES` writes to `array_ctor.props`). Gate `Array[Symbol.iterator]` and `ArrayAppendIterable` on `fast_array_valid_epoch == proto_epoch` (already on `VmState` at `dispatch_abi.h:315`), and either root `array_values_fn` or clear/re-derive it on `sync_state_from_heap`.
- Restrict dict caching strictly to own-data properties (`PIC_DICT_INLINE`/`PIC_DICT_OVERFLOW`, never `PIC_ABSENT`/`PIC_PROTO_*`), bump `dict_epoch` on every in-place dict attr/integrity/delete mutation (`derive_with_updated_attr`, `freeze_object`, `apply_integrity_flags`) and clear on `reset_from_template`, and update `ibex_rt_by_val_has_own` to return `ETAG_FALSE` on `PIC_PROTO_*` and verify `dict_epoch` on `PIC_DICT_*`.
- Clear `object_rest_cache` inside `reset_from_template`'s exhaustive `Vm` destructure.

---

### 3. `0021.000` §2.3 & §2.4: `OP_GET_LENGTH` getter dispatch reads past bytecode bounds via `L_call_getter_slow`, and `PIC_FN_NAME` on `SYNTH_SHAPE_FUNCTION` is unsound (plus misdiagnosed React misses)

**Why it is fundamental:**
1. **`OP_GET_LENGTH` -> `L_call_getter_slow` memory/ABI bug (`0021.000` §2.3):**
   - `ibex_try_push_getter_frame` (`crates/ibex-vm/src/dispatch.c:145`) hardcodes `OP_LEN_GET_BY_ID` (`6`) into `nxt->call_len`, whereas `OP_GET_LENGTH` is 3 bytes (`OP_LEN_GET_LENGTH = 3`).
   - Worse, when `ibex_try_push_getter_frame` returns `0` (native getter, unverified/cross-module closure, or stack overflow), `L_call_getter_slow` (`dispatch.c:570`) unconditionally runs `ibex_slow_get_by_id(vm, slow_this, rd_u16(ip + 3), &ics[ip[5]])` — reading **3 bytes past the end of `OP_GET_LENGTH`** (potentially past the end of the function's bytecode buffer) and passing garbage `mod_str_id` and out-of-bounds `ics[ip[5]]`!
   - Also, AOT `emit_get_length` (`crates/ibex-aot/src/emit_ic.rs:1169, 1179`) treats any non-zero return from `ibex_rt_obj_get_length` as a loaded value (`if (ibex_rt_obj_get_length(...)) { r{dst} = _lv; _done = 1; }`). Returning `2` with the getter closure in `out_val` would silently return the getter function itself in AOT!
2. **`PIC_FN_NAME` on `SYNTH_SHAPE_FUNCTION` has four soundness bugs (`0021.000` §2.4):**
   - `SYNTH_SHAPE_FUNCTION` (`0xffffff06`) is shared by **both** `CELL_CLOSURE` and `CELL_NATIVE_FN` (`dispatch.c:109-112`, `object.rs:643-678`). Indexing `vm->funcs[fn_id]` on a `CELL_NATIVE_FN` indexes by `builtin_id` (OOB/wrong function).
   - `delete fn.name` sets `FLAG_FN_NAME_DELETED` (`1 << 13`, `crates/ibex-heap/src/cell.rs:24`) in `header.meta` **without** allocating `fn.props` (`descriptor.rs:1153-1164`, `object.rs:1263-1266`); omitting a `(meta & FLAG_FN_NAME_DELETED) == 0` check returns the deleted name.
   - `mod_strings[meta.name_str]` stores raw compiler sentinels (`"<anonymous>"`, `"<arrow>"`, `"<ctor>"`, `"<class>"`) which `descriptor.rs:1094-1103` converts to `""`; returning `mod_strings[name_str]` directly violates ES2024 `fn.name`. Moreover, `FuncExecMeta` (`abi.rs:152-168`) does not even contain `name_str`, and `mod_strings[sid]` is lazily materialized (`0` until loaded).
3. **Misdiagnosed `.defaultProps` / `.$$typeof` / `.displayName` misses (`0021.000` §2.4):**
   - The RFC claims `lookup_proto_chain` needs to start caching `PIC_ABSENT` on `SYNTH_SHAPE_FUNCTION` (`props == null`). **Live code already does that** (`object.rs:677-678, 860-862`, `dispatch.c:109-114`, `dispatch_abi.h:968-971`).
   - React component functions still miss because: (a) `ibex_try_get_non_obj_cell` (`dispatch.c:109-114`) **never probes `ibex_rt_mega_get`** on megamorphic sites, and (b) functions with materialized `props != 0` (e.g., any function with `.prototype` or static fields) take `inline_pic_get_own_props` (`dispatch.c:111`, `dispatch_abi.h:976-1010`), which only handles `PIC_OWN_*` (no `PIC_ABSENT`, `PIC_PROTO_*`, or `mega_get`), and `object.rs:677` passes `synth = 0` whenever `!fn_props.is_null()`.

**What to do instead:**
- Parameterize `ibex_try_push_getter_frame` on `call_len`, give `OP_GET_LENGTH` its own 3-line fallback to `ibex_slow_get_length`, and update AOT `emit_get_length` to check `== 1` and handle `== 2`.
- Split `CELL_CLOSURE` (`!(meta & FLAG_FN_NAME_DELETED)` + pre-normalized `name_str` index in `FuncExecMeta.pad1` or `u32::MAX`) and `CELL_NATIVE_FN` (`nf->name_str` at offset 20) instead of conflating them on `SYNTH_SHAPE_FUNCTION`.
- Fix the actual React misses by adding `ibex_rt_mega_get` fallback to `ibex_try_get_non_obj_cell` and adding `PIC_ABSENT`/`PIC_PROTO_*`/`mega_get` support for `fn.props != 0` (keyed by `fn.props`'s real `ObjectCell` shape when `fn.proto == function_proto`).

---

### 4. `0021.001` §2.1, §2.3 & `0021.002` §2.3: Duplicate/misdiagnosed hot paths (`Function.prototype.call` is already in `dispatch.c`; `CallSuper` does not allocate a `Vec`) and avoidable GC/safety flaws in `ShapeKeysCache` / `Object.assign`

**Why it is fundamental:**
1. **`Function.prototype.call` (`bid=131`) for `CELL_CLOSURE` already exists in `dispatch.c` (`0021.001` §2.3):** `crates/ibex-vm/src/dispatch.c:267-356` (`ibex_try_fn_call_fast`) and `dispatch.c:581-597` **already** implement zero-FFI `Function.prototype.call` (`131`) and `apply` (`132`) for `CELL_CLOSURE` and fast `CELL_NATIVE_FN`. The 5.7k `FunctionCall` slow calls in `react-dom-ssr` come from calling `NativeFn` targets whose C fast path returns `0` — notably `Object.prototype.toString.call(plainObj)` (`dispatch_native.c:999-1019` skips `CELL_OBJECT`!), `hasOwnProperty.call` misses, `Array.prototype.slice.call`, or `BoundCallback` — plus AOT (`emit.rs:1218-1226`, `emit_ic.rs:354-356`), which never invokes `ibex_try_fn_call_fast`.
2. **`builtin_call_super` (`412`) does NOT allocate a `Vec<Value>` (`0021.002` §1 & §2.3):** Live `modules_rt.rs:887-892` forwards `&args[2..]`, `slow.rs:1365-1371` uses a stack `[Value; 8]` for `n <= 8`, and `vm.rs:1128-1135` (`construct_closure`) also uses `[Value; 8]`. Only `CallSuperSpread (413)` and `CallSuperForward (415)` allocate a `Vec`. The real cost of `CallSuper (412)` (5.6k in `postcss`) is the C→Rust→`enter_closure_inner`→C re-entrant round-trip and fuel slice settle/re-take on every `super(...)`.
3. **Avoidable GC thrash & missing checks in `0021.001` §2.1 (`ShapeKeysCache` & `Object.assign`):**
   - Storing an unrooted JS heap `SmallValueArrayCell` pointer (`sv_arr_ptr`) inside `ShapeKeysCache` allocates extra garbage on the JS heap and forces wiping the entire 256-entry cache on **every minor GC** (thrashing under nursery churn and `IBEX_GC_STRESS=1`).
   - In C `Object.assign`, `inline_cap` (`hdr.aux()`) is **per-instance**, not per-shape (`{}` has 4, `NewObjectWithBuffer` has `slot_count.max(4)`, `new Ctor()` has 8..24) — caching `inline_cap` in `shape_assign_cache` is wrong; C must check both `src_icap >= slot_count` and `tgt_icap >= slot_count` plus `tgt_ov == 0` (`object_fast.rs:378-380, 411-412`). Also, calling `check_write_barrier` -> `ibex_slow_write_barrier` inside `ibex_try_call_native_fast` can latch `vm->status = DISPATCH_OOM` (`slow.rs:59-61`), which neither `dispatch.c:599-602` nor `emit.rs:1221/1379` checks when `ibex_try_call_native_fast` returns `1`.

**What to do instead:**
- For `Function.prototype.call`: do not duplicate `dispatch.c:581-596`; instead handle plain `CELL_OBJECT` in `Object.prototype.toString` (`dispatch_native.c:999`), wire `ibex_try_fn_call_fast` into AOT if needed, and verify the exact remaining `FunctionCall` targets in `react-dom-ssr` first.
- For `ShapeKeysCache` (materially simpler and GC-immune): store pure integer `atom_id` arrays (`u32`, zero heap pointers, cleared only on `reset_from_template`) and expose `vm->atom_cells` pointing to `vm.roots.atoms.cells` (`vm_config.rs:355-357`, `string.rs:718`), which is **already** GC-traced and relocated in place on every GC. C populates the result array via `vm->atom_cells[atom_id] | STAG_STRING` with zero minor-GC thrash and zero unrooted heap cells.
- For C `Object.assign`: restrict to nursery `target` (`tgt_off < vm->nursery_end`, eliminating write-barrier OOM completely for freshly allocated `{}` targets) or check `vm->status` after `ibex_try_call_native_fast`, and dynamically verify `tgt_ov == 0`, `src_ov == 0`, `src_icap >= slot_count`, `tgt_icap >= slot_count`.
- For `CallSuper`: either push the `super(...)` `Closure` frame directly in C (mirroring `ibex_try_fn_call_fast`) or scope the Rust change solely to stack-buffering `413`/`415`.

---

### 5. `0021.003` (PGO AOT): Misses a concrete `.folded` parser bug in `select.rs` AND proposes a self-defeating "hybrid compact-loop" tier

**Why it is fundamental:**
1. **Why `.folded` PGO only matched 8/775 functions on `react-dom-ssr` — a live parser bug in `select.rs:375-400`:**
   - `crates/ibex-inspect/src/profiler.rs:59, 452-490` emits native frames in `.folded` as bare names (`"Object.keys"`, `"RegExp.prototype.test"`, `"Array.prototype.join"`, `"call"`) with **no `[native]` prefix**.
   - `crates/ibex-aot/src/select.rs:375-378` (`parse_folded_profile`) tries to skip native frames with `.find(|f| !f.is_empty() && *f != "(root)" && !f.starts_with("[native]"))`.
   - Because no native frame ever starts with `"[native]"`, every `.folded` stack ending in a slow native call stops on the native frame, fails to walk back to the enclosing JS frame, inserts the native name into `manifest.weights` (never matching any JS function), and discards that stack's entire fuel weight!
2. **Why `0021.003` §2.2's "hybrid compact-loop" will still lose to the interpreter:**
   - §2.2 keeps `Tier::Compact` (`__attribute__((minsize))`, `frame_backed = true`, `use_ool_helpers = true`) and only inlines `entries[0]` on `GetById`/`PutById` inside loop bodies (also referencing a nonexistent `FuncAnalysis::loop_body_pcs`).
   - Look at `crates/ibex-aot/src/emit.rs:237-249`: whenever `frame_backed == true`, `use_ool_helpers` is forced `true`, which globally `#define`s `unpack_sv`, `try_pack_sv_fast`, `inline_truthy`, and `check_write_barrier` to **`noinline` OOL C calls**! Thus even an "inlined" monomorphic `GetById`/`PutById` inside a `Tier::Compact` loop still makes `noinline` calls to `_ool_unpack_sv` / `_ool_try_pack_sv` / `_ool_wb`, every branch calls `_ool_truthy`, every register op hits memory (`_fr[k]`), and every `Call` (`emit.rs:1259-1274`) spills + calls `emit_clear_dead` + `SAVE_BUDGET` *before* calling `_compact_call` (which also lacks `Function.prototype.call`/`apply`).
   - Meanwhile `dispatch.c` keeps all of those inline in a tight ~20 KiB `musttail` loop — which is why forcing hot PGO-selected functions with `code_len > 512` into `Tier::Compact` regressed Prettier and React SSR by 19–22%.

**What to do instead:**
- **Fix `select.rs:375-400` first:** identify JS frames positively (`frame.ends_with(')') && frame.contains(" (")`, or tag native frames in `profiler.rs`) so `.folded` walks past native leaves to the innermost JS frame, and verify inclusive/self coverage on `react-dom-ssr` and `prettier-format-js`.
- **Drop the hybrid compact-loop tier:** Keep `ibex_aot_dispatch_interpreted_c` (`0021.003` §2.1 — sound and clean; note minor field typo `vm->ret_val` -> `vm->return_val`) so compiled hot functions call interpreted cold functions directly in C, and **promote the top PGO-selected hot functions that fit within `--aot-text-budget-kb` to `Tier::Full`** (or at minimum drop `use_ool_helpers`/`minsize` on PGO-hot functions) while leaving cold functions interpreted. That is materially simpler and directly fixes the 19–22% regression.

---

### Answers to Relevant §3 Directional Forks & Structural Constraint Note

- **`0021.000` §3 Q1 (`sym_val_*` integer key reuse via bit 31):** Safe (`MAX_SMALL_ID = (1<<28)-1`, `ibex-value/src/lib.rs:346`) **only if** `SymbolTable::try_create` (`symbol.rs:137-147`) enforces `id <= MAX_SMALL_ID` and boxed `String` objects (`new String("abc")[0]`) never populate `PIC_ABSENT`/`PIC_PROTO_*` in `sym_val_get`.
- **`0021.000` §3 Q2 (dict-shape caching):** Only safe if restricted strictly to own-data slots (`!PIC_ABSENT`, `!PIC_PROTO_*`) with `dict_epoch` bumped on every in-place attr/integrity/delete mutation (Issue 2); otherwise skip dict caching.
- **`0021.000` §3 Q3 (`PIC_FN_NAME` vs `obj_name_cache`):** Reject `PIC_FN_NAME` on shared `SYNTH_SHAPE_FUNCTION` as written (Issue 3); split `CELL_CLOSURE` vs `CELL_NATIVE_FN` and fix `mega_get` + `props != 0` absent lookups instead.
- **`0021.001` §3 Q1 (`ShapeKeysCache`):** Neither unrooted `sv_arr_ptr` nor `ShapeEnumCache` pointer — store `atom_id`s + GC-traced `vm->atom_cells` (Issue 4).
- **`0021.001` §3 Q2 (`Array.prototype.slice` species epoch):** Sound only after fixing `descriptor.rs:839-862` and `array_ctor.props` `SHAPE_FLAG_IS_PROTO` (Issue 2).
- **`0021.001` §3 Q3 (`RegExp` C fuel):** Charge `1` via live `&budget` matching `regexp_exec.rs` (Issue 1).
- **`0021.002` §3 Q1 (single `remember_container` write barrier):** Sound (`gc.rs:361-384`, `array.rs:463-465`) if OOM (`heap.is_poisoned()`) is checked and `builtin_is_fast_array` (`check_array_iterator_unmodified`) replaces `is_array_proto_clean` (Issue 2).
- **`0021.003` §3 Q1–Q3:** Fix `.folded` native-frame skipping in `select.rs:378` and promote PGO-selected hot functions to `Tier::Full` with `ibex_aot_dispatch_interpreted_c` instead of adding a hybrid compact-loop tier (Issue 5).
- **File-size cap (`rules/RULES.md:21`, `<= 1,500` lines/file):** Several target files are already at the ceiling — `regexp.rs` (1496), `slow.rs` (1494), `descriptor.rs` (1494), `array_generic.rs` (1488), `vm.rs` (1479), `select.rs` (1478) — so implementation will require extracting helpers/new submodules rather than in-place additions.
