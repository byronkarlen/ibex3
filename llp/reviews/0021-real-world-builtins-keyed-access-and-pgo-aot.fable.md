# LLP 0021 Blind Review — Fable (Seat 2, weight 2)

- **Date:** 2026-12-06
- **Command:** `claude -p --model fable --effort xhigh`
- **Reviewed:** `llp/0021-real-world-builtins-keyed-access-and-pgo-aot.research.md` + `llp/0021.000`–`0021.003`

**Verdict:** 0021.000 is mostly sound and aimed at the largest counters. I have five fundamental concerns, concentrated in 0021.001 §2.4, 0021.003, and the evidence base. This was read-only: no builds or benchmarks were run, so the timing figures are my arithmetic.

## 1. The C RegExp fuel scheme breaks deterministic fuel (0021.001 §2.4)

- **Invariant:** `crates/ibex-aot/tests/aot_integration.rs:1386-1398` asserts identical `fuel_spent` for interpreter, AOT under `IBEX_GC_STRESS=1`, and AOT with `--step-fuel 1`.
- **Conflict:** the Rust path charges matcher `steps_used` (`regexp_js.rs:204-210`). The RFC charges `1 + (slen >> 6)` in C only when the slice covers it, else falls to Rust. Under `--step-fuel 1` the slice is 1, so C never runs; normally slices are 16,384 (`vm.rs:34`), so it almost always does. The same program gets two totals.
- **Mechanism:** `vm->fuel_budget_left` is stale in the interpreter. The live count is the C local `budget`, written back only by `PREP_SLOW` (`dispatch.c:367`), and `ibex_try_call_native_fast` is called without it (`dispatch.c:599`, `:351`).
- **Same class:**
  - 0021.002 §2.2 charges `1 + src_len/64` where the existing array path charges nothing (`iter_ops.rs:1191-1205`).
  - C `join` skips the `more / 1024` charge (`array_generic.rs:716-721`) and is gated on `!vm->gc_stress`, so fuel would vary with GC mode.
- **Instead:** define one cost per builtin from JS-visible inputs, charged identically on both paths. Put the closed form in the Rust path too and pass `uint32_t *budget` into the helper.

## 2. 0021.003 optimises against a counter that is not time

- **Fuel counts events, not work.** It is decremented only at call entry (`dispatch.c:437`) and backward jumps (`dispatch_arith.inc.c:271-390`). "Top-fuel functions" are the most-entered ones, which are exactly those that cross the seam most.
- **Selection discards the call edges.** `parse_folded_profile` keeps only the leaf frame (`select.rs:374-378`), then the RFC proposes a static `call_count >= 4` discount to approximate what it threw away.
- **The C seam removes the cheap part.**
  - `ensure_verified` is a bounds check and a flag load (`modules_rt.rs:426-437`).
  - `enter_c_dispatch` is one store and a call (`aux_budget.rs:174-188`).
  - Each AOT→interpreter call still opens a fresh `ibex_dispatch_enter`, and interpreter→AOT still goes through the unlikely branch to `L_call_aot_slow` (`dispatch.c:432-435`, `:611-624`).
- **"~24 B" inline probe is six ARM64 instructions.** That cannot hold the tag, kind, shape, PIC-kind and bounds checks plus the load. In frame-backed functions `unpack_sv` is also redefined to an out-of-line helper (`emit.rs:238-243`), so the probe still makes a call.
- **Instead:** run the experiment §3 Q2 asks before designing — force `Tier::Full` on the top functions for prettier and react-dom-ssr. If that does not beat the interpreter, stop. Otherwise select on time (`select.rs:412` already accepts `.cpuprofile`) and on call-closed clusters built from the `.folded` edges.

## 3. Several "missing" fast paths already exist; the RFCs re-specify them

- **`Function.prototype.call`:** `dispatch.c:581-596` and `ibex_try_fn_call_fast` (`dispatch.c:267-349`) implement the proposed design with the same gates. The remaining 5.7k slow hits must be cases those gates reject: native targets, cross-module closures, or unverified code (`:328`). The proposal cannot move that counter.
- **`arr[Symbol.iterator]`:** the compiler already skips the protocol via `IsFastArray` (`stmt.rs:642-667`, `pattern.rs:38-77`, `dispatch_call.inc.c:211-230`), but only for:
  - non-resumable `for…of`;
  - binding patterns of up to 8 plain identifiers, with no rest.
  
  Assignment patterns always take `open_iterator` (`pattern.rs:447-451`, `:323-342`), as do resumable functions and patterns with defaults or rest. Each open costs two property loads, a `GetByVal`, a call, another load, then a call and two loads per element (`pattern.rs:359-366`). The RFC's fast path removes one of those; widening the compile-time gate removes all.
- **Epoch coupling:** `fast_array_valid_epoch` already tracks iterator identity. Folding that into `array_proto_clean_epoch` would tie it to the out-of-bounds read and append guards (`dispatch_obj.inc.c:311`, `:325`, `:441`).
- **Others:** `ArrayAppendIterable` (`iter_ops.rs:1191-1205`), `Object.keys` and `Object.assign` (`object_fast.rs:195-248`, `:357-437`) already have Rust fast paths. `invoke_callback_stepped` does not exist; `fast_array_map` uses `call_value` (`async_fast.rs:275-277`).
- **Instead:** record the reject reason of each existing fast path, as `gval_cats` does, before adding a parallel one.

## 4. The suite is measured against the wrong bar, and half of it is below the noise floor

- **Bar:** `rules/RULES.md:48` and `rules/NOT-DOING.md:7-9` set ≤ 1.0× Hermes. `bench/real-apps.mjs:3` compares only Node and Bun, and 0021 reports a gap to V8's JIT. Nothing shows these apps miss the Hermes bar.
- **Size of 0021.002:** about 30k events across five apps. At a generous 200 ns saved each, the largest single item (9,015 `ArrayAppendIterable` calls in protocols) is under 2 ms of 70 ms; most are under 1 ms. The table's own spread is 108–132 ms and 39–55 ms.
- **Fuel share as evidence:** "RegExp.test 23.2% fuel" compares regex steps with JS calls, so it is not a time share.
- **Instead:** add a Hermes column, keep the items with over 60k events in one app (symbol `ByVal`, prototype `ByVal`, getter `.length`), and defer the rest until a time profile shows them.

## 5. Getter `.length` as written can write outside the cage (0021.000 §2.3)

- **Mismatch:** the RFC says to invoke the getter "identical to `OP_GET_BY_ID`". That opcode does not use `TRY_CALL_CLOSURE`; it jumps to `L_call_getter_slow` (`dispatch_obj.inc.c:121-124`).
- **Hazard:** that label's fallback re-decodes `ip` as a 6-byte `GetById`: `rd_u16(ip + 3)` and `&ics[ip[5]]` (`dispatch.c:569-573`). `GetLength` is 3 bytes (`ibex-bc/src/spec.rs:291`). When the frame push fails (frames exhausted is guest-reachable), the slow path installs a PIC entry at an arbitrary index in a table that lives outside the cage.
- **Contract change:** `ibex_rt_obj_get_length` callers test truthiness today (`dispatch_obj.inc.c:617`, `emit_ic.rs:418`). A return of `2` needs every caller updated and an `IBEX_AOT_ABI_VERSION` bump (`abi.rs:132`).
- **Instead:** give `GetLength` its own getter label with its own fallback.

## §3 forks I checked against the code

- **.000 Q1:** sound. Bit 31 is disjoint from symbol ids (`ibex-value/src/lib.rs:346`) and integer keys are ordinary atoms (`shape.rs:478-482`). Add the new tables to `clear_all_ephemeral_caches` (`ic_cache.rs:98-105`), because intrinsic freeze mutates attributes in place (`shape.rs:563-576`).
- **.000 Q2:** dict shapes are per-object at every creation site. Delete always allocates a fresh dict shape (`object.rs:1286-1290`), so it needs no epoch. Bump only on in-place attribute change and freeze/seal (`shape.rs:673-683`, `:591-603`).
- **.001 Q1:** clearing on GC is sound. Major GC is a compacting copy (`gc.rs:58`, `:839`), so nothing is pinned.
- **.001 Q2:** a `constructor` bump is not enough. `Array[Symbol.species]` lives on the constructor's props object (`ic_cache.rs:408-419`), which is not a prototype. Keep the live check.
- **.001 Q3:** no; see issue 1.
- **.002 Q1:** the barrier is container-granular (`gc.rs:361-383`, `:678-690`). Call `remember_container` directly after the bulk copy.
- **.002 Q3:** no; see issue 4.
- **.003 Q1:** nothing essential is bypassed. Deadline, profiler and interrupt checks live in `ibex_slow_budget` (`slow.rs:65-104`). Restore `entry_fp` unconditionally, as `aot_rt.rs:413` does.

One constraint none of the RFCs budgets for: the files they name are at 1,488 (`array_generic.rs`), 1,494 (`slow.rs`), 1,478 (`select.rs`) and 1,445 (`object.rs`) lines against the 1,500 cap.
