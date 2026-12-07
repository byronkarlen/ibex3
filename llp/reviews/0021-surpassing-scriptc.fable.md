# Panel Review — LLP 0021 (fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model fable --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

**Verdict:** four fundamental concerns. The direct intrinsic define and lazy tables in 0021.002 are sound; the headline targets of the other three RFCs do not survive a check against the code. I read code and committed artifacts only; nothing was built or run.

## Fundamental issues

**1. 0021.000 — the unboxed twin is gated on a mode nothing runs in.**
- **Issue:** Option 1A requires unlimited fuel and not pause-capable. The default `ibex3c --aot` binary enters through `run_aot_module` → `run_loaded_module_stepped` → `enter_closure_inner(..., true)` (`crates/ibex-vm/src/aot_rt.rs:91`, `:119`), which sets `allow_pause_active` (`crates/ibex-vm/src/vm.rs:1327`). The Exact3 carrier calls through `call_value_stepped` (`llp/0006-exact3-js-vm-integration.rfc.md:18`).
- **Why fundamental:** as written, the twin never runs for the `fib(38)` acceptance test or in the product. P1 becomes a benchmark-mode win.
- **Instead:** treat the twin as a generalisation of `fast_leaf`, which already bails with zero side effects when `budget <= 1` (`crates/ibex-aot/src/emit.rs:1036`). Let a pure helper with calls and loops spend only from the current fuel slice, commit on success, and bail to the frame path otherwise. That is exact in every fuel mode by construction, with no mode flag and no frame reconstruction. Allow in-twin refill only as an optimisation when the VM is provably non-pausable.
- **Unverified diagnosis:** the "frame push" root cause for `m-call*` is not established. `function () { return 1; }` qualifies as a fast leaf, and both call emitters try fast leaves before pushing a frame. Check whether it fires before designing a new tier.

**2. 0021.001 — escape analysis cannot fire on its own target benchmarks.**
- **Issue:** `m-alloc-obj4` and `m-alloc-arr4` do `if (o !== last) …; last = o` (`bench/workloads.mjs:282-283`). The object is identity-compared and stored across the backedge, both of which the RFC's own criteria classify as escaping.
- **Why fundamental:** the gap to Node there is allocation and GC cost, not missing scalar replacement; AOT already bump-allocates inline (`crates/ibex-aot/src/emit.rs:559`). The acceptance text quietly swaps in a new `m-alloc-struct-sum` workload written to pass.
- **Also:** intra-procedural analysis with no general inliner misses real temporaries, which cross a call (`{value, done}`, vector helpers).
- **Instead:** drop escape analysis from this program. If the 1.5–1.7× Node gap matters, profile the allocation and minor-GC path.

**3. 0021.003 — the under-1.0 MiB target is unreachable under Option 1A.**
- **Interpreter size:** the three interpreter objects on disk total 109,312 bytes (`target/release/build/ibex-vm-*/out/`), so `no-interp` saves at most about 5%.
- **Builtins:** they are kept alive by the `call_builtin` match (`crates/ibex-vm/src/builtins.rs:64`) and `init_intrinsics`, not by the `#[used]` anchors.
- **Size profile:** `release-size` already exists, and a VM plus CLI stub built with it is 2.15 MiB.
- **`no-interp` is a semantic subset:** fuel resume always re-enters the interpreter (`crates/ibex-vm/src/fuel.rs:659`). `dispatch_native.c` also cannot go to zero, because AOT code calls `ibex_try_call_native_fast` (`crates/ibex-aot/src/emit.rs:1122`).
- **Instead:** run the symbol audit and stop there.

**4. Program level — the bar was swapped from Hermes to numbers never measured on this harness.**
- **Issue:** `rules/NOT-DOING.md` derives everything from the bar of at most 1.0× Hermes. On the committed Zen 5 results every target row already clears it:

  | Workload | ibex3 | Hermes |
  |---|---:|---:|
  | `m-call0` (AOT) | 2.6 ms | 8.0 ms |
  | `m-call-method` (AOT) | 3.3 ms | 9.3 ms |
  | `m-alloc-obj4` (AOT) | 7.5 ms | 24.3 ms |
  | `boot-empty` | 3.54 ms | 4.08 ms |

- **Why fundamental:** the scriptc figures are published references. QuickJS boots in 2.94 ms on the same harness, so "`boot-empty` ≥2× faster" is below the process-spawn floor, and 3.54 ms already sits inside scriptc's quoted 1.8–3.6 ms band. No scope trade line is written, and LLP 0016 explicitly kept per-app Clang AOT packaging off the doing-list.
- **Instead:** add scriptc and `fib` to the existing `bench/run.mjs` and measure first. Keep the general AOT call cost and the 0021.002 RSS work; park the rest, or write the trade.

## Forks

| Fork | Choice | Confidence |
|---|---|---:|
| 0021.000 Fork 1 | Slice-bounded speculation with bail (closest to 1C), plus 1A's refill only as an optimisation. Not 1A as a gate; not 1B first. | 70 |
| 0021.000 Fork 2 | 2A. The same closure-ID guard already exists for fast leaves. | 85 |
| 0021.001 Fork 1 | 1B. Every hint must be entry-guarded anyway, and the guard supplies the same fact; no measured workload needs hints. | 75 |
| 0021.001 Fork 2 | 2A over 2B. | 90 |
| 0021.001 Fork 2 (timing) | Build neither now. | 75 |
| 0021.002 Fork 1 | Fixed-address, lazily zeroed (1A's property) over 1B. | 90 |
| 0021.002 Fork 1 (mechanism) | Try one `alloc_zeroed` slab before hand-rolled `mmap`, if the entry defaults are all-zero bits. macOS `calloc` laziness is unverified. | 65 |
| 0021.002 Fork 2 | 2C: stop after direct define and lazy tables. At most about 0.6 ms is left to win on Zen 5. | 85 |
| 0021.003 Fork 1 | 1A over 1B, but without `no-interp` and without the 1 MiB target. | 90 |
| 0021.003 Fork 1 (target) | 1A cannot reach 1.05 MiB. | 85 |
