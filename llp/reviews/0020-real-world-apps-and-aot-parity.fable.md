# LLP 0020 Blind Review — Fable (Seat 2, weight 2)

- **Date:** 2026-12-06
- **Command:** `claude -p --model fable --effort xhigh`
- **Reviewed:** `llp/0020-real-world-apps-and-aot-parity.research.md` + `llp/0020.000`–`0020.004`

---

Three of the five RFCs rest on an assumption the code contradicts; `0020.003` is the only one I'd build as written. Everything below is from reading the code — nothing was built or run.

## Issues, most serious first

### 1. `0020.002` §2.4: there is no preserved incoming-arg region for `GetFrameArg` to read
- **What the code does:** Surplus arguments share register slots with the callee's locals. The frame is sized `max(argc, nregs)` and args are copied to `new_regs[0..argc]` (`crates/ibex-vm/src/dispatch.c:327`, `:342-343`). `NewRestArray` is only correct because it runs at instruction 0, "before prologue register writes" (`crates/ibex-compile/src/arguments.rs:3-4`, `crates/ibex-vm/src/slow.rs:1454-1472`).
- **Why it is fundamental:** Any `arguments[i]` with `i >= param_count` read later in the body returns a clobbered temp. That is exactly React's `createElement` children loop, the RFC's headline case. Fixing it means relocating surplus args above `nregs` in every call path (interpreter, AOT, Rust entry, fuel pause/resume).
- **Instead:** Keep the entry-time `NewRestArray` and drop only `TagArgumentsObj` when the escape analysis passes. Read through a small index-or-`Object.prototype` accessor so non-index keys like `arguments["toString"]` stay correct. Add `LoadArgCount` for `.length`. No frame dependency, and most of the allocation win.

### 2. `0020.004` §2.1: the `await` fast-path guard is the wrong predicate, and the section is not a spec
- **Wrong guard:** The RFC attaches a direct reaction when `v` is a `PromiseCell` and `is_promise_then_clean`. That check only inspects the intrinsic `Promise.prototype.then` (`crates/ibex-vm/src/object_fast.rs:65-92`). ES2024 `Await` keys on `v.constructor === %Promise%`.
- **What breaks:** A subclass instance with an overridden `then`, or a promise with an own `constructor`, passes the RFC guard. Its `then` call and extra ticks are then skipped. Today's lowering gets this right via `Promise.resolve(val).then(...)` (`crates/ibex-compile/src/resumable.rs:1403-1411`, `crates/ibex-vm/src/promise_es2024.rs:169-174`).
- **Not a spec:** The text walks through three mutually exclusive designs ("OR even cleaner", "Better yet", "WAIT") and never commits to one.
- **Instead:** Rewrite as the single non-reentrant trampoline design. Guard on `props == 0 && proto == promise_proto` plus a per-epoch "`Promise.prototype.constructor` is pristine" check; send everything else through `promise_resolve_value`.

### 3. `0020.000` §2.1: "only record when the holder is old-gen" disables prototype caching where it matters
- **What holds:** Minor GC never moves old-gen cells (`crates/ibex-heap/src/gc.rs:661-809`), and the OOM escalation bumps `major_gcs` (`:788-791`). The soundness claim is correct.
- **What does not:** The nursery is 4 MiB (`gc.rs:25`) and class prototypes are nursery-allocated (`crates/ibex-vm/src/object.rs:144`). Any run that allocates less than 4 MiB never promotes them, so every prototype method lookup takes the Rust slow path. That likely includes the sub-millisecond `m-call*` kernels and the 9 ms Hono app, which contradicts the "0% regression" promise.
- **Instead:** Record always. Set a flag when a nursery holder is cached, and bump `proto_epoch` on minor GC only if that flag is set. Steady state is identical, with no cold window.
- **Side note:** `insert_pic` already overwrites same-shape entries (`object.rs:1315-1321`). The actual trap is the `was_full` temp-PIC branch at `crates/ibex-vm/src/slow.rs:536-544`.

### 4. `0020.000` §2.2 and `0020.002` §2.1: `PutById` add-caches have no prototype-epoch guard
- **Existing gap:** `PIC_ADD_INLINE` is recorded with epoch 0 (`object.rs:1012-1019`) and checked on shape and slot only (`crates/ibex-vm/src/dispatch_obj.inc.c:180-189`, AOT copy at `crates/ibex-aot/src/emit_ic.rs:132-134`). Installing a setter or read-only property on a prototype only bumps the epoch (`object.rs:408-448`). Per-site PICs are wiped only on lockdown or epoch high-byte wrap (`crates/ibex-vm/src/vm.rs:693-695`).
- **Consequence:** A warmed site keeps adding an own property past a later-installed setter. This is reachable under `--no-lockdown`.
- **Why it matters here:** The RFC extends the unguarded class to `PIC_ADD_OVERFLOW`. `0020.002` then argues `DefineOwnById` can drop a check that `PutById` never had.
- **Instead:** Stamp `proto_epoch` into every add entry (`Pic4`, `mega_put`, `by_val_put`) and compare it. Keep `DefineOwnById` entries out of `mega_put`. Restrict its own-slot fast path to exactly `PROP_DEFAULT`, since a non-enumerable existing property must be redefined.

### 5. `0020.001`: the compact tier is a predicate change, not a second emitter
- **Already there:** The emitter has the three switches (`frame_backed`, `use_ool_helpers`, `compact_ics`) at `crates/ibex-aot/src/emit.rs:202-203` and `:260-262`. Per-module static IC helpers are at `emit_ic.rs:55-298`.
- **Cost of `emit_compact.rs`:** Every opcode gets a third implementation, including the three that `0020.002` adds.
- **Instead:** Force the three switches on unless `loop_cfg`, `loop_opt`, `direct_num` or `fast_leaf` fires, add `minsize`, and hoist the static helpers into the runtime.
- **Ordering:** Do the hoist before `0020.000`. AOT currently hard-codes the cache layout (`& 1023u` at `emit_ic.rs:61`), so every cache change otherwise lands twice.
- **Budget accounting:** The budget measures only the module object (`crates/ibex-aot/src/select.rs:507-567`). Hoisted helper text leaves the 128 KiB count, so report it as a fixed line item.
- **Ship now:** The `break` to `continue` fix (`select.rs:955`), density ranking, and loud harness failures are correct and independent.

## A premise I could not verify

`rules/RULES.md:48` sets the bar at ≤ 1.0× Hermes, but `bench/real-apps.mjs` has no Hermes runner and LLP 0020 reports only Node. The doc's own note shows 20–38% run-to-run swings on identical code at `--samples 2`. The 10–15% time targets are therefore unmeasurable as written; the slow-path counters are the usable acceptance criteria.

## Verdicts

- **`0020.000`: REVISE.** Fix issues 3 and 4. Cut `dict_epoch` until a breakdown shows dictionary-mode hits matter: it is a global counter bumped on every dictionary add, and the in-place mutation sites are scattered (`object.rs:411-419`, `crates/ibex-vm/src/shape.rs:591-602`, `:673-682`).
- **`0020.001`: REVISE.** Ship §2.3 now; re-scope §2.1–2.2 per issue 5.
- **`0020.002`: REVISE.** §2.2 and §2.3 have no fundamental concerns and §2.1 is sound once issue 4's `DefineOwnById` restrictions are applied; cut §2.4 as written.
- **`0020.003`: READY.** No fundamental concerns. Make `ext_used_lens` replace `ExternalPayload.used_len` (`gc.rs:43`) rather than mirror it, and keep the `MAX_STRING_LEN` check in C.
- **`0020.004`: REVISE.** Rewrite §2.1 per issue 2; §2.2 and §2.3 are fine.
