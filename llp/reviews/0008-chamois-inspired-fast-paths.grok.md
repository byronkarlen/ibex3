# Panel Review: LLP 0008 — Seat: Grok 4.7 (xhigh)

**Date:** 2026-12-04
**Command:** `grok -p -m grok-4.7 --effort xhigh`

I'll read the RFC, the rules, and the source it depends on, then answer only the fundamental design questions.The RFC's diagnoses are specific. I'll check them against the JSON parser and the AOT loop emitter before judging the forks.## Fundamental issues

### 1. Allocating-loop versioning does not apply to the loops used to justify it

Option 2A is a second straight-line loop body: no calls, no internal branches, and no store of a new object into an older one. The loops attached to its success bar are not that shape.

`m-alloc-obj4` is `const o = { a: i & 1, b: 1, c: 2, d: 3 }; if (o !== last) s += o.a + o.d - 3; last = o`. The `if` is a branch inside the counted loop. `loop_opt.rs` already rejects any internal label, and 2A's opcode list has no conditional jump. The new object lives in the register `last`. It is never published into an older object.

`j4-schema`, the app-shaped case named in the RFC, is computed calls `shape[k](...)`, string concatenation, and `out[k] = r.value`. A computed callee is not a `fast_leaf` (those match a known function id). `PutByVal` is not in the fast body. The existing hot `PutOwnBySlot` path calls `check_write_barrier`, and that calls `ibex_slow_write_barrier` when a nursery pointer is stored into an old object (`dispatch_abi.h`). A fast loop that includes the publishing store brings back the external call that forces Clang to reload `nursery_ptr`. A fast loop that omits it does not match schema validation or a map that builds a result array.

The iteration watermark is sound only while objects stay unpublished. The workloads that need the speedup are the ones that publish. A 700-line pass whose gate is `m-alloc-*` ≤ 3.0 ms will not fire on those gates as specified.

Keep `nursery_ptr`, `nursery_end`, `cage_base`, and the template pointer in C locals in the existing emitter, and write them back only on the slow edge before `ibex_slow_*`. A branch such as `o !== last` can stay. That is the allocation win, without a second loop body.

### 2. The five Part 1 hotspots do not explain the `j3-json-1m` bar

The gate benchmark is `JSON.parse` plus `JSON.stringify` of 4,096 records whose numbers are all small integers (`bench/workloads.mjs`). `stringify_val_fast` takes `write_i64` for those. `js_f64_to_string` does not run on the workload the ≤ 1.3 ms bar is defined on.

Shape assignment is already cached. `parse_object` bump-allocates, and `trans_cache` / `key_cache` already turn a repeated `(shape, atom)` into a slot write at the lines the RFC cites. A raw-byte predictor removes the FNV and one memcmp. Object allocation, string allocation, and per-key slot stores remain.

The stringify work that is on this path is elsewhere. Every object and array calls `apply_to_json` → `get_prop_result` for `"toJSON"` (`json.rs` around 1008). The finished buffer is then scanned for ASCII and copied into a JS string (around 736). The `Vec<u8>` clone at line 1189 is real, about eight mallocs per record, and it exists so the key can be borrowed across the recursive call. Shapes are immutable: `transition_add` allocates a new id. A shape-version invalidation protocol has nothing to invalidate for own keys.

There is no Rust-versus-C limit under this. `alloc_object_fast` and `alloc_ascii_fast` are already nursery bumps. Option 1A's cache, epoch, and prediction table are sized to a causal story that does not hold for the gate. `j3` already beats Hermes, Bun, and Node (LLP 0000). LLP 0007's path for this Caltrain-shaped payload is `SharedBytes` → Rust decode → `TypedSlab`.

Stay in Rust. Write the existing prefix into `out` before the recursive call, and copy the key into a stack buffer. Hoist one "no `toJSON` on this proto epoch" check out of the per-object walk. Single-pass the string scan. Re-measure before adding a prediction table or a VM-owned cache.

### 3. `PIC_FAST_ACCESSOR` has no object to attach to

`CellKind` runs from `BoxedDouble` through `WeakRef`. There is no `HostObject` or `NativeObj`. Host authority is an immediate `HostCap` or a `NativeFnCell`. `Pic4` is six data-property kinds (`PIC_EMPTY` through `PIC_ADD_INLINE`). `GetLength` on a typed array is already an inline load in `emit.rs`.

Option 3B adds a PIC kind for a slow host-object accessor path that is not in the VM. A getter function pointer also has nowhere legal to point. LLP 0007 forbids retaining a pointer into the moving nursery, and a pointer at a live Swift or Kotlin object is the bridge Option 3C describes. A callback that allocates or re-enters JS is a safepoint the current PIC hit path does not spill for.

This does not violate the `NOT-DOING.md` RecordView line. That line is about Contract rows, and 3B excludes them. The break is the missing representation and LLP 0007's pointer rule.

Leave `Pic4` unchanged. If one builtin property is hot, special-case it the way typed-array length is already special-cased, or store it as an ordinary data property on a frozen shape.

## Panel answers

**Part 1: Option 1A. Confidence 80.** Keep a single Rust rooting path. A C11 `json.c` plus a second temp-root stack adds a GC hazard surface and a second copy of reviver, replacer, `Proxy`, and `toJSON` behavior. Nothing in the current parser shows Rust unable to do the bumps C would do. I would not treat ≤ 1.3 ms as established by the five listed items.

**Part 2: Option 2B. Confidence 86.** Counted loops plus inlined `fast_leaf` calls match `j1` (`dot` is loop-free, call-free, `GetById` plus arithmetic, and a fast leaf's fuel cost is defined as exactly 1). The hidden trap in `AllocLoopOpt` is the publishing store: the zero-call loop cannot run the old-gen write barrier, and the barrier can GC. The bailout protocol is sound for objects that never escape the iteration's registers, which is the microbenchmark and not Excord or schema validation. If the allocation reload still shows up after 2B, promote `nursery_ptr` to a local in the existing emitter.

**Part 3: Option 3A. Confidence 90.** Defer. 3B does not violate the RecordView not-doing line. It is a new object model and a re-entrancy safepoint, aimed at a cell kind the heap does not have.

**Priority: 2B only, then stop. Confidence 74.** Extend `loop_opt.rs` for straight-line counted loops whose calls are already fast leaves. That is the one gap whose mechanism matches the benchmark. Do not build `AllocLoopOpt`. JSON gets the clone removal and the `toJSON` hoist only if a profile of a real Exact3 turn still shows stringify. Do not build accessor PICs. `j4-schema` is already tied with Chamois, and none of these options make that loop faster. `j7-u8-16m` is already a vectorized sum. The RFC's own suspicion (zero-init plus `fill`) is the thing to measure, and that measurement is not a reason to version allocating loops.
