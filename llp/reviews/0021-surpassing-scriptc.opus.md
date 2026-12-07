# Panel Review — LLP 0021 (opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

I found five fundamental problems. Two parts of the program are worth doing: the unboxed numeric twins (0021.000 §2.1) and the boot/RSS fixes (0021.002 §2.1–2.2). Much of the rest is aimed at the wrong target, and several claims it depends on don't hold up against the code. All evidence below comes from reading the code and the committed bench JSON; I didn't run anything.

## 1. The program measures against the wrong thing, so some targets can't be hit
- **Issue:** `rules/RULES.md` sets the bar as Hermes on the same pinned hardware. ibex3 already beats Hermes on every workload 0021 targets. On the committed Zen 5 run:

  | Workload | ibex3 | Hermes |
  |---|---:|---:|
  | `m-call0` (AOT) | 2.64 ms | 8 ms |
  | `m-alloc-obj4` (AOT) | 7.5 ms | 24.3 ms |
  | `boot-empty` | 3.54 ms | 4.08 ms |
  | `boot-empty` (Pixel 5) | 4.93 ms | 8.57 ms |

  Instead, 0021 compares against numbers `scriptc` published from a different machine and harness.
- **Why it's fundamental:** it produces goals that can't be met.
  - **Boot:** "`boot-empty` ≥2× faster" is impossible. On the same Zen 5 run, QuickJS boots in 2.94 ms, and it also builds a full JS environment at startup. So ibex3 can recover at most about 0.6 ms of its 3.54 ms. `scriptc`'s 1.8–3.6 ms overlaps ibex3's number anyway. Nobody measured `Vm::new`, although `ibex3 --print-boot-ms` exists.
  - **Scope:** 0021.003 (sub-1 MiB binaries, `no-interp`, a `scriptc` benchmark) only serves the standalone CLI carve-out from LLP 0016. Today's `NOT-DOING.md` trade explicitly kept per-app Clang AOT CLI packaging off the list, and 0021 extends it without naming a trade.
- **Instead:** set every target from Hermes/Node numbers measured on the same harness, and from what Exact3 needs. Exact3 reuses pooled environments with a 20–25 µs reset (`RealmTemplate`), so 0021.002 matters for memory per VM times pool size, not for process boot. Keep 0021.000 and 0021.002 §2.1–2.2. Drop 0021.003 and the `scriptc` benchmark, or trade for them in `NOT-DOING.md`.

## 2. 0021.000 Fork 1A turns the twins off in Exact3, the product they're for
- **Issue:** 1A runs twins only when fuel is unlimited and pausing is off (`!allow_pause_active`), and claims that is how Exact3 runs in production. It isn't. `call_value_stepped`, the call Exact3 uses (LLP 0006.001), passes `allow_pause = !reentrant` (`crates/ibex-vm/src/fuel.rs:492-500`). So every top-level Exact3 call runs with pausing on.
- **Why it's fundamental:** the headline speedup would only reach the standalone CLI. LLP 0004 says AOT exists for hot Exact3 modules.
- **Instead:** a twin has no allocation, no stores and no side effects. So rolling back to the outermost twin call is always a valid VM state, with fuel restored exactly.
  - **Pause request:** stop the twin, roll back, and pause at the call site immediately. On resume, run that call boxed so it is guaranteed to make progress.
  - **Finite fuel:** enter the twin with the total remaining fuel. If it runs out, roll back and re-run the call boxed, so it stops at exactly the point the interpreter would. Work is wasted once per run-out, since the program really does run out inside that call.
  - **Deadline or abort:** unwind with a status code, as 1A already does.

  No frames need rebuilding (1B). This is 1C done properly. The RFC's objection to 1C ("breaks exact `fuel_spent`") goes away because fuel is restored on rollback, not partly charged.

## 3. 0021.001 targets benchmarks designed to defeat it
- **Escape analysis:** `m-alloc-obj4` and `m-alloc-arr4` are written as `const o = {...}; if (o !== last) …; last = o` (`bench/workloads.mjs:282-283`). The `last` and `!==` exist to force a real allocation. The RFC's own rules count `StrictEq` and copies carried across loop iterations as escapes, so the pass would change nothing on either benchmark it is judged by. Node takes 6.18 ms here against 0.39 ms on `m-loop`, which shows V8 can't remove these allocations either. AOT already allocates inline (`crates/ibex-aot/src/emit.rs:545-560`), so the remaining gap is allocation and garbage-collection throughput.
- **TS type hints:** every hint still needs a runtime check at function entry, and that check is the same with or without a hint. Hints only change which functions get specialized, not the code produced. The RFC's example for 1B's weakness (`transform(buf: Float64Array, scale)`) is already handled without hints: `TypedNumericLoop` checks typed arrays before the loop starts. Pre-sized class shapes come from constructor bodies, not types, so they don't depend on this fork.
- **Instead:** look into allocation throughput in place of escape analysis: template copying, how much the garbage collector spends scanning roots, nursery policy. Infer numeric types from bytecode only. Keep `--aot-report`, which is cheap and useful. Hold escape analysis until a real workload shows short-lived objects that don't escape.

## 4. 0021.003's plan to strip unused code can't remove most of the binary
- **Issue:** the anchor list isn't what keeps the bulk of the binary.
  - **Builtins:** `ibex_aot_main` → `Vm::new` → `init_intrinsics` installs every builtin, and native calls go through one big match on builtin ID. Every builtin stays reachable whatever happens to the anchors.
  - **Interpreter:** `dispatch.c` is reachable from every Rust→JS entry (`enter_c_dispatch` → `ibex_dispatch_enter`, `crates/ibex-vm/src/aux_budget.rs:186`). That covers `call_value`, module startup, builtin callbacks and promise jobs.

  So `no-interp` needs a new AOT-only entry path, plus a guarantee that every function is compiled. Today `is_aot_eligible` (`crates/ibex-aot/src/analyze.rs:134`) deliberately leaves functions over 8 KiB of bytecode or 256 labels to the interpreter.
- **Why it's fundamental:** 1A's "~0.8–1.0 MiB with full ES2024" can't be reached by removing anchors and switching to size optimization. Real size cuts need 1B, which the RFC rightly rejects.
- **Instead:** make the symbol-size audit the whole deliverable and set any target from it. The likely result is a size-optimized build profile, and then stop.

## 5. ibex-aot keeps adding special-case tiers instead of one typed lowering
- **Issue:** ibex-aot already has `fast_leaf`, four hand-matched loop shapes (each commented with the benchmark it matches: `j7-u8-16m`, `m-loop`, `j1-*`), and `loop_opt_typed`. 0021 adds twins, a fifth loop shape for loops containing calls, method-call fusion and scalar replacement. Each has its own eligibility rules, fuel accounting and fallback path.

  The `m-call*` diagnosis shows the cost. The existing fast-leaf `switch(_cfid)` already skips frames for `m-call0/1/3` (`crates/ibex-aot/src/emit.rs:1189-1207`). Those loops are slow because they don't match any `loop_opt` shape, so they run boxed.
- **Why it's fundamental:** every new tier adds to what must be verified for exact fuel counts and under GC stress, and the next benchmark will need another shape.
- **Instead:** one pass per function that decides each register's type (f64, i32, bool or boxed). It checks types at entry, after calls and at loads, and has a single fallback: box the live values into `fp->regs` and resume in the existing boxed code. Twins then become "a function whose signature is all-f64 gets an unboxed entry point", and loops with calls come from the same pass. At minimum, twins should share this type inference and fallback with `loop_opt` rather than ship as one more tier.

## Forks

| Fork | My choice | Confidence |
|---|---|---:|
| 0021.000 F1: fuel and pause inside recursion | 1C with exact rollback, as in #2. Use 1A only if its gate becomes "finite fuel", not "pausing allowed". | 70 |
| 0021.000 F2: identifying the callee | 2A minus its static callee analysis. The runtime function-ID check (the existing switch, hoisted to the loop entry) is the whole mechanism. `m-call*` passes callees through `opaque()`, so neither 2A's analysis nor 2B's `CallStatic` can see them in the benchmarks they're judged by. | 80 |
| 0021.001 F1: TS hints vs bytecode only | 1B. If hints are ever needed, hand them from ibex-compile to ibex-aot in memory inside `ibex3c`, not through a `.ibc` format change. | 75 |
| 0021.001 F2: escape-analysis scope | 2A if escape analysis is built at all, but defer it. | 85 for 2A over 2B; 70 for deferring |
| 0021.002 F1: `mmap` vs growable `Vec` | 1A. First try the simpler zeroed allocation (`Box::new_zeroed_slice`): on macOS, iOS and glibc, allocations this large get pages that aren't charged to memory until touched. Keep the `DemandBuf`/`mmap` slab only if that doesn't deliver. Don't verify the "884 KiB touched at startup" claim by reasoning; the compiler may already turn `vec![Value(0); N]` into a zeroed allocation, so measure it. | 80 for 1A over 1B |
| 0021.002 F2: remaining `init_intrinsics` cost | 2C. Lazy builtins clash with frozen builtins (`lockdown_intrinsics`) and with capturing pooled environments and snapshots. A `.rodata` base environment duplicates the existing snapshot format (IBS0). Exact3 runs `init_intrinsics` once per process. | 85 |
| 0021.003 F1: how far to trim | 1A cut down to the audit plus a size-optimized build profile. No `no-interp` unless the audit and a new entry path justify it. Not 1B. | 80 against 1B; 65 for dropping `no-interp` |
