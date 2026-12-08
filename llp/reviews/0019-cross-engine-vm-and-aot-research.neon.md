# Panel Review: LLP 0019 & 0019.000–0019.004 — Neon

- **Documents:** `llp/0019-cross-engine-vm-and-aot-research.research.md`, `llp/0019.000`–`0019.004` (Pass 1 Draft)
- **Reviewer:** Seat 1 (Weight 1) — Neon (`gemini-4-neon-xhigh`, fresh blind read-only `research` subagent `a53374df-40e6-4564-98de-49c0f6137606`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

## Per-RFC Verdicts

- **`LLP 0019` (Research):** Update synthesis/targets after resolving the five RFC issues below.
- **`LLP 0019.000`:** **NEEDS REVISION** — Issue #1 (§2.1 memory-safety/type-confusion + OOB read; cold-PIC lockout). §2.2 and §2.3 are **READY**.
- **`LLP 0019.001`:** **NEEDS REVISION** — Issue #3 (§2.3 non-atomic side-effect replay soundness bug). §2.1 (`fast_leaf_raw`) and §2.2 are **READY** (and sufficient on their own for `exact3-sumtree`).
- **`LLP 0019.002`:** **NEEDS REVISION** — Issue #4 (§2.3 broken `UpvalCell`/`StoreCell` assumption + generational GC write-barrier UAF hazard; §2.2 `PackedDouble` tag check). §2.1's forward-CFG forwarding & fresh-identity non-aliasing concept is **READY** once wired into `loop_cfg.rs`.
- **`LLP 0019.003`:** **NEEDS REVISION** — Issue #5 (§2.2 wrong problem, not zero-copy, regresses `RealmTemplate` reset & bloats `IBS0`; plus GC promotion invariant in §2.4). §2.1, §2.3, and §2.5 are **READY**.
- **`LLP 0019.004`:** **NEEDS REVISION** — Issue #2 (§2.1–§2.2 ES2024 false-`null` soundness bug on bounded quantifiers + self-defeating `CheckProgress` exclusion; plus §2.3 non-ASCII `OnePass` bug). §2.4 (SIMD Teddy) is **READY**.

---

## Five Fundamental Issues (Most Serious First)

### 1. `LLP 0019.000` §2.1: Cage Memory-Safety / Type-Confusion & Out-of-Bounds Read in `PackedValues` + `GetById`

- **The issue:**
  1. **Missing `CELL_OBJECT` kind check:** §2.1 checks only `(_sv & STAG_MASK) == STAG_OBJECT && (_sv & ~7u) != 0u`, loads `_ohdr` (bytes `0..8`), and matches `_sh == _p_sh` (`_ohdr >> 32`) in `GetById`. In `ibex3`, `STAG_OBJECT` covers **all** object-family cells (`crates/ibex-heap/src/cell.rs:46-70, 189-376`): `CELL_OBJECT (2)`, `CELL_ARRAY (5)`, `CELL_CLOSURE (8)`, `CELL_NATIVE_FN (10)`, `CELL_ARRAY_BUFFER (11)`, `CELL_TYPED_ARRAY (12)`, `CELL_PROMISE (15)`, `CELL_MAP (16)`, `CELL_SET (17)`, `CELL_WEAKMAP (18)`, `CELL_REGEXP (20)`, and `CELL_PROXY (21)`. For non-`CELL_OBJECT` cells, header bytes `+4..+8` (`extra`, aliasing `ObjectCell.shape_id`) hold small integers (`ArrayCell.length`, `ClosureCell.fn_id`, `TypedArrayCell.elem_len`, `NativeFnCell.builtin_id`, `ProxyCell.revoked`), and `meta >> 16` (`aux`, aliasing `ObjectCell.inline_cap`) holds `TypedArrayKind` (up to `10`), `ClosureCell.num_upvals`, or `ElementsKind`. Without verifying `((uint32_t)_ohdr & 0xffu) == CELL_OBJECT`, a `PackedValues` array containing a `TypedArray`, `Closure`, `Array`, or `Proxy` whose `extra` happens to equal a cached `shape_id` passes the shape check and reads raw cell metadata (EPT handles, raw `props`/`proto` offsets) or **reads past the end of a 16-byte `ProxyCell` / 24-byte `ArrayCell`** as a `SmallValue` passed to `unpack_sv`.
  2. **Missing `slot < _ic` check on polymorphic slot-merge:** §2.1 checks `_max_slot < _ic` only on the monomorphic CSE path, not on polymorphic slot-merge (`_sh == _sh0 || _sh == _sh1 || ...`). Two `CELL_OBJECT` instances can share the exact same `shape_id` while having different `inline_cap` (`meta >> 16`, e.g. `alloc_object_with_proto(..., 2)` vs `alloc_object_with_proto(..., 8)`, `crates/ibex-vm/src/object.rs:140-165`), which is why both `dispatch_obj.inc.c:84` and `fast_leaf.rs:712` always verify `slot < (meta >> 16)` on every `PIC_OWN_INLINE` hit. Omitting it reads out of bounds past smaller-`inline_cap` objects.
  3. **Secondary preheader lockout:** Setting `_cfg_ok = 0` in the preheader whenever *any* `GetById` inside the loop has `n == 0` (cold PIC) permanently disables specialization — and re-runs the entire preheader on every backedge (`emit.rs:295-310`) — whenever any `if`/`switch` arm in the loop is untaken on a given dataset.
- **Why it is fundamental:** (1) and (2) are T1b cage memory-safety and type-confusion bugs reachable from untrusted JS via heterogeneous arrays. (3) silently defeats specialization on branchy loops (`k-union-ast` style workloads) whenever one switch case doesn't occur.
- **What to do instead:**
  - At `GetByVal` on a `PackedValues` array, require `((uint32_t)_ohdr & 0xffu) == CELL_OBJECT` (bailing to `L_pc_{pc}` on any non-`CELL_OBJECT`).
  - Enforce `slot < ((uint32_t)_ohdr >> 16)` (or `_max_slot < _ic` when CSE-hoisted) on **both** monomorphic and polymorphic `GetById` paths.
  - Permit `n == 0` (cold PIC) in the preheader instead of failing `_cfg_ok = 0`: emit an unconditional bail to `L_pc_{pc}` at that cold `GetById` site so untaken arms never block the loop, while a taken cold arm warms its PIC once and re-enters on the next backedge.

---

### 2. `LLP 0019.004` §2.1–§2.2: ES2024 Soundness Bug (False `null` on Bounded Quantifiers) AND Self-Defeating `bitstate_safe` Predicate

- **The issue:**
  1. **ES2024 soundness bug on bounded quantifiers:** `crates/ibex-vm/src/regexp.rs:758-829` compiles bounded repetitions (`{m}`, `{m,n}`) into dynamic counter loops (`Op::SetCounter`, `Op::DecCounter`, `Op::DecAndJnz`, `Op::JZero`) that mutate `scratch.prog[cslot]` rather than unrolling them. §2.1's `bitstate_safe` predicate does **not** exclude counter ops.
     - **Concrete counterexample:** `/(?:a|aa){3}b/.exec("aaaaaab")`. Because `min == max == 3`, `regexp.rs:758-774` emits only `SetCounter(c0, 3)`, `Split`, `Lit`, `LitBytes`, `Jump`, `DecAndJnz` — **zero** `BackRef`, **zero** lookaround, **zero** progress checks — so it passes `bitstate_safe`. Iter 1 matches `'a'` (`pos=1, c0=2`); Iter 2 matches `'a'` (`pos=2, c0=1`), marks `(loop_top, pos=2)` visited, and fails (cannot match 4 `'a'`s in 1 remaining iter). Backtracking to Iter 1 = `"aa"` reaches `(loop_top, pos=2)` with **`c0 = 2`** (which leads to the **only** valid match `"aa"+"aa"+"aa"+"b"`), sees `(loop_top, pos=2)` already marked, and prunes it — **silently returning `null` instead of `["aaaaaab"]`**.
  2. **Self-defeating exclusion:** `regexp.rs` has no `Op::EmptyCheck`; it uses `Op::MarkProgress` / `Op::CheckProgress` (`regexp.rs:307-308`), and `regexp.rs:777-849` emits them **unconditionally** for every non-single-atom quantifier (`+`, `*`, `?`, `{n,m}`) AND even for `a+` (because `Ast::Lit` is not handled by the `Greedy*` fast path at `regexp.rs:724-750`). Excluding `MarkProgress`/`CheckProgress` therefore sets `bitstate_safe = false` for **100% of nested quantifiers**, including the RFC's own headline targets `/(a+)+b/` and `/(a|aa)+b/`!
  3. *(Related soundness gap in §2.3 `OnePass`:)* Verifying determinism only over bytes `0..128` is unsound for non-ASCII inputs (`>= 128`) against negated classes like `[^ ]+` (used in §2.3's own example `/^(GET|POST|PUT|DELETE) ([^ ]+)$/`).
- **Why it is fundamental:** Memoizing `(pc, pos)` is only sound when the NFA execution state is completely determined by `(pc, pos)` — dynamic counter slots break that invariant and silently return wrong ES2024 match results. Conversely, unconditionally emitting `MarkProgress`/`CheckProgress` on non-nullable bodies causes the RFC's own safety check to disable `BitState` on every pattern it was built to fix.
- **What to do instead:**
  - Compute static AST `is_nullable(inner)` during compilation in `regexp.rs`: omit `MarkProgress`/`CheckProgress` when `!is_nullable(inner)` (also add `Ast::Lit` to `Greedy*` or let non-nullable loops skip progress ops), and exclude patterns containing `MarkProgress`/`CheckProgress` (truly nullable-body loops) from `bitstate_safe`.
  - Strictly exclude `Op::SetCounter`, `Op::DecCounter`, `Op::DecAndJnz`, and `Op::JZero` from `bitstate_safe` (or unroll small bounded quantifiers into distinct PCs up to a small cap when memoizing), and persist visited marks across unanchored `try_at` start positions so unanchored search is truly $O(m \cdot n)$ rather than $O(m \cdot n^2)$.
  - In `OnePass` (§2.3), either add a 129th transition class for non-ASCII code units (`>= 128`) or bail to the NFA on any code unit `>= 128`.

---

### 3. `LLP 0019.001` §2.3: Non-Atomic Side-Effect Replay Soundness Bug in Frameless Loop-Bearing Direct Calls (`_direct_fn_{id}`)

- **The issue:** `direct_num.rs` (`LLP 0018.000`) is sound without pushing a `CallFrame` only because its targets are pure numeric/math functions with **zero heap mutations** and **zero mid-execution replay bailouts** (`direct_num.rs:16`). §2.3 extends this frameless `{prefix}_direct_fn_{id}` ABI to mutating TypedArray loop callees (`setHeight` in `bench/gate1-exact3-bench.mjs:195-199`: `sums[n] = h; while (n > 1) { n >>= 1; sums[n] = sums[n << 1] + sums[(n << 1) + 1]; }`) and `CfgUnboxedLoop` callees that contain mid-loop dynamic bailouts (OOB `GetByVal`/`PutByVal`, non-integer index, `FL_BAIL`). §2.3's trap guard specifies returning `0` on guard failure "with ZERO side effects so the caller seamlessly falls through to the standard `CallFrame` path." Because `_direct_fn_{id}` has no `CallFrame` and no `L_pc_{bail_pc}` generic body, any bailout **after** an earlier `PutByVal` (e.g., `setHeight(new Float64Array(9), 8, 0, 99)` writes `sums[8] = 99` before hitting OOB on `sums[9]`, or any non-idempotent loop `a[i] += 1` bailing on iteration `k`) replays the function from PC 0 via `CallFrame`, **double-mutating already-written elements** and corrupting `vm->fuel_spent`.
- **Why it is fundamental:** It is a silent data-corruption / semantics-violation bug, AND §2.3 is solving a negligible portion of the problem: on `exact3-sumtree`, `benchMain` makes only 49,152 calls to `setHeight`/`findOffset`/`prefixOffset` (~0.5 ms total `CallFrame` overhead) vs 458,752 calls to `splitSum` (~6 ms overhead, already eliminated by §2.1's `fast_leaf_raw`).
- **What to do instead:**
  - **Materially simpler:** Drop §2.3 from `LLP 0019.001`. Ship §2.1 (`fast_leaf_raw`) + §2.2, which cleanly clears the `<= 3.50 ms` target on `exact3-sumtree` with zero new frameless-call ABI or replay risk.
  - If frameless direct calls for loop-bearing functions are ever needed later, either (a) strictly restrict them to pure functions with zero `PutByVal`/mutations and commit `vm->fuel_spent` only on successful return, or (b) on cold mid-loop bailout inside `_direct_fn_{id}`, lazily materialize `_nxt = fp + 1` with flushed live registers and resume at `fm->code + bail_pc` via `ibex_dispatch_enter` (true OSR, never replay from PC 0).

---

### 4. `LLP 0019.002` §2.2–§2.3: Broken Load-Bearing Assumption (`last` Is a Mutated `UpvalCell`, Not a Local `boxed_reg`) + Generational GC Write-Barrier Use-After-Free Hazard

- **The issue:**
  1. **Zero of four target benchmarks can enter `CfgUnboxedLoop` as specified:** In `bench/workloads.mjs:248-284`, all four `m-alloc-*` benchmarks (`m-alloc-obj0`, `m-alloc-obj4`, `m-alloc-arr4`, `m-alloc-closure`) declare `let last = null;` at script top level and read/write it inside `benchMain`'s loop (`if (o !== last) ...; last = o;`). In `crates/ibex-compile/src/scope.rs:555-560, 1197`, top-level `let last` is `is_root_lexical`, captured by `benchMain`, and mutated, so `is_cell(last) == true`. Every iteration therefore executes **`GetUpval` + `LoadCell` AND `StoreCell(cell, o)`**. Yet §2.3 models `last` as a local `boxed_reg` (`r{last}`) and never admits `StoreCell` in `CfgUnboxedLoop`, while `0019.000` §2.2 explicitly forbids `StoreCell`. (In addition, `alloc_opt.rs` currently runs on the generic boxed body in `emit.rs:289` rather than feeding `loop_cfg.rs`, and `alloc_opt.rs:456` kills `fresh_arrs` on `PutByVal`, blocking `m-alloc-arr4`.)
  2. **Generational GC use-after-free hazard:** Once `StoreCell` is added to `CfgUnboxedLoop`, §2.3's claim of **"zero write barriers"** becomes a GC soundness bug. `last`'s `UpvalCell` was allocated during `<script>` init and promoted to **old-gen** on the first minor GC, while `o`/`a`/`c` is allocated in the **nursery**. Storing a nursery pointer into an old-gen `UpvalCell` without `check_write_barrier(vm, cage, cell_off, sv)` leaves the cell out of the remembered set, so the next minor GC reclaims the live object referenced by `last`.
  3. **Representation bug in §2.2 (`NewArrayWithBuffer` fusion):** When `ae->ready == 1` (`dispatch_abi.h:1187`), `NewArrayWithBuffer` allocates a `PackedDouble` (`CELL_DOUBLE_ARRAY`, storing raw 8-byte `f64`s). Fusing `PutByVal` stores into it must pre-check that **every** `PutByVal` value register satisfies `val < FIRST_TAG_BITS` (not only `ext_num_inputs`); storing a non-number register into `CELL_DOUBLE_ARRAY` corrupts array elements.
- **Why it is fundamental:** Without `StoreCell` support, the RFC misses 4/4 of its own target benchmarks; adding `StoreCell` without a generational write barrier corrupts the heap under minor GC.
- **What to do instead:**
  - Explicitly admit loop-invariant `GetUpval` + `LoadCell` + `StoreCell` in `CfgUnboxedLoop` (validating `PTAG_CELL` + `CELL_UPVAL_CELL` in the preheader) and emit `check_write_barrier(vm, cage, _cell_off, _sv)` on `StoreCell` (or eagerly remember the old-gen cell once in the preheader — once `FLAG_REMEMBERED` is set, the inline check is a single predicted-not-taken branch with zero slow calls).
  - Run fresh-object/array forwarding (allowing `PutByVal` on `fresh_arrs`) and `fresh !== prior` folding directly inside `loop_cfg.rs` rather than relying on `emit.rs`'s generic-body pass.
  - In §2.2, pre-check `val < FIRST_TAG_BITS` on every fused `PutByVal` value before bumping `nursery_ptr` for a `PackedDouble` array.

---

### 5. `LLP 0019.003` §2.2: `mod_str_slab` Solves the Wrong Problem, Is Not Zero-Copy, and Regresses `RealmTemplate` Reset & `IBS0` Snapshots

- **The issue:**
  1. **Wrong problem:** `0019.003`'s own baselines show `boot-512str` interp = `4.27 ms` vs `boot-1400str` interp = `4.41 ms`: 888 extra 123B string literals (`~109 KiB`) cost only **`0.14 ms`** total in the interpreter (all 1,400 strings ~`0.22 ms`). `boot-1400str` AOT's `7.65 ms` is `+3.24 ms` of compiling the loop-free `<script>` into native `.text` — which §2.3 (`--aot-select auto` default, leveraging `select.rs:178`) already eliminates completely.
  2. **Broken load-bearing assumptions ("zero byte copies, 100% `IBS0` snapshot & `RealmTemplate` compatible"):**
     - `Heap::alloc_external_gc` (`crates/ibex-heap/src/gc.rs:41-46, 440, 465`) stores `ExternalPayload { data: Box<[u8]>, ... }`. It **copies the entire `.ibc` string-data section** (including UTF-16 strings and identifier/atom strings never loaded via `LoadStr`) into a fresh heap `Box<[u8]>`, so it is NOT zero-copy and copies *more* bytes on cold boot when only a subset of literals are touched.
     - **Regresses `RealmTemplate` reset (Exact3's hottest launch path):** `crates/ibex-vm/src/realm_template.rs:695-716` deep-clones every `ExternalPayload` via `bytes.as_ref().to_vec().into_boxed_slice()` on **every `reset_from_template`** — introducing a per-turn `malloc` + full-string-table `memcpy` on every pooled turn reset.
     - **Bloats and breaks `IBS0` v10 snapshots:** `crates/ibex-vm/src/snapshot.rs:473-498` serializes both every live `ExternalPayload` (section 5) and full `m.bytes` (section 7), storing the entire string table twice per snapshot, while `vm.roots.mod_str_slabs` is absent from `IBS0` v10 (restored VMs lose the root and allocate a duplicate slab on the next cold `LoadStr`).
     - Returning `StringSliceCell` instead of `StringInlineCell` also causes misses on `CELL_STRING_INLINE`-only fast paths (`emit.rs:479` `Add`, `fast_leaf.rs:680` `StrictEq`).
  3. *(Related GC-soundness constraint on §2.4 `JSON.parse`:)* When bulk-packing staged values into the single-shot `ObjectCell`, `pack_small_value` for a non-SMI double can allocate a `BoxedDouble`, trigger minor GC, and promote the newly allocated `ObjectCell` to old-gen mid-pack — making §2.4's "zero write barriers when initially allocated in the nursery" unsound unless nursery space for `object_size + count * 16` is reserved upfront or `write_barrier` is checked **after** each `pack_small_value` (matching the existing P0 #1 fix at `crates/ibex-vm/src/json.rs:1185`).
- **Why it is fundamental:** §2.2 adds snapshot format debt, breaks its own zero-copy premise, and regresses `RealmTemplate::reset_from_template` to chase `~0.14 ms` that isn't the bottleneck.
- **What to do instead:**
  - **Drop §2.2 (`mod_str_slab`) completely** from `LLP 0019.003`. Ship §2.1 (`intrinsics.rs` direct slots via `put_own_prop_with_attrs`), §2.3 (`--aot-select auto` default — which immediately solves `boot-1400str` AOT), §2.4 (`JSON.parse` staged object with upfront nursery reserve or post-pack write barrier), and §2.5 (including hoisting `tk == 8u` `Float64Array` out of the tail of `dispatch_abi.h:1240, 1302`'s `if/else if` chain).
  - If multi-MB module string pools ever become a measured bottleneck later, implement true zero-copy by adding an immutable `Arc<[u8]>` slice variant to `ExternalPayload` backed directly by `LoadedModule.bytes` (zero copy on boot, zero copy on `RealmTemplate` reset, zero duplication in `IBS0`).
