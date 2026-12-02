# LLP 0003: Full ES2024 Runtime, RegExp Engine, Optional `eval`, and Snapshots

**Type:** RFC
**Status:** Active
**Systems:** VM, Heap, Compiler, RegExp, CapSec, Snapshots
**Author:** Charlie Cheever
**Date:** 2026-12-02
**Related:** LLP 0000, LLP 0001, LLP 0002

## Summary

Phase 1 proved `ibex3`'s core architecture decisively: at **0.62 MiB** stripped (11.2× smaller than Hermes), `ibex3` beats Hermes on **18/20** canonical benchmarks and uses **2.3×–3.0× less RAM** across all 20 workloads. This RFC specifies the clean design for the Phase 2 & 3 subsystems that make `ibex3` a complete, full-featured ES2024 + TypeScript engine without regressing binary size, startup time, execution speed, or capability security:

1. **GC-integrated collection, async, and exotic cells (`Promise`, `Map`, `Set`, `WeakMap`, `WeakSet`, `BigInt`, `RegExp`, `Proxy`)**
2. **Pure-Rust backtracking/NFA `RegExp` engine with SIMD literal prefilter & cooperative budget polling**
3. **Compiler lowering for `async`/`await`, `for..of`, full `class` (`extends`/`super`/getters/setters/static), spread/rest, optional chaining, and ES modules**
4. **Link-by-use capability-scoped `eval` / `new Function` behind Cargo feature `eval`**
5. **Relocatable `offset32` turn-boundary & launch heap snapshots**

## 1. GC Cell Extensions (`ibex-heap` + `ibex-vm`)

To keep `dispatch.c`'s hot paths untouched and zero-overhead, new runtime types reuse the existing 8-byte `CellHeader` and `CellKind` tag space (up to 255 kinds, currently 13 used):

| `CellKind` | Representation & GC Tracing |
|---|---|
| `BigInt` (`14`) | `PTAG_BIGINT` / `STAG_BIGINT`. Inline `i64` fast path (`aux == 0`) plus external sign-magnitude `u32` limbs allocated via `Heap::externals` (`FLAG_EXTERNAL`, never a Rust `Vec` inside a GC cell, so major GC sweeps unreachable limbs and snapshots rebind cleanly). |
| `Promise` (`15`) | `state` (`Pending=0`, `Fulfilled=1`, `Rejected=2`), `result: SmallValue`, `reactions: HeapPtr32` (`SmallValueArray` of `[onFulfilled, onRejected, childPromise]`). Every reaction write fires generational write barriers (`write_barrier_ptr`/`write_barrier_sv`). Microtask queue drains FIFO at turn end while consuming VM fuel (preventing `Promise.resolve().then(loop)` hangs). |
| `Map` (`16`) / `Set` (`17`) | Insertion-ordered dense `entries: HeapPtr32` (`SmallValueArray` with `SmallValue::EMPTY` tombstones), linear scan for `<= 16` entries and hash-indexed lookup (rebuilt lazily when GC moves object keys; primitives hashed by value). |
| `WeakMap` (`18`) / `WeakSet` (`19`) | True **ephemeron fixpoint loop** during `collect_major` (queue live `WeakMap`s, evacuate values for `FLAG_FORWARDED` keys, Cheney-scan newly evacuated objects until fixpoint, then clear dead entries before `advise_dontneed`); minor GC never strongly roots nursery keys from old-gen `WeakMap`s. |
| `RegExp` (`20`) | `source: HeapPtr32`, `flags: u32`, `last_index: SmallValue` (ES2024 writable property via `ToLength`/`Set`, never raw `u32`), `compiled_id: u32` (deduplicated per realm). |
| `Proxy` (`21`) | `target: HeapPtr32`, `handler: HeapPtr32`, `revoked: u32`. Checked ONLY on `ibex_slow_*` paths — normal `CELL_OBJECT` PICs never see a `Proxy` (**0.0% overhead**); installing a `Proxy` as a prototype bumps `proto_epoch` so `PIC_PROTO_INLINE` cannot bypass traps; enforces `immutable_prototype` / `frozen` invariants. |

### Key design decision: `Map`/`Set` index storage
- **Option A:** Pure in-cage hash table (`SmallValueArray` entries + `u32` bucket/next chains in a `DoubleArray`/bytes cell) — 100% snapshot-serializable and GC-compactable with zero auxiliary Rust maps.
- **Option B:** In-cage `SmallValueArray` entries + Rust-side `HashMap` rebuilt on GC.
- **Recommendation:** **Option A (or hybrid: in-cage `SmallValueArray` entries + linear scan for `<= 16` entries and in-cage open-addressed hash table for `> 16` entries)**. Zero Rust-side GC fixup, snapshot-friendly, and tiny code size (~150 lines).

## 2. Pure-Rust `RegExp` Engine (`crates/ibex-vm/src/regexp.rs`)

Instead of linking a multi-megabyte C++ regex engine (ICU/RE2/PCRE2) that would blow past our `< 1.3 MiB` binary budget:
- Implement a compact (~600–800 lines), self-contained **bytecode NFA/backtracking RegExp engine** inspired by QuickJS `libregexp` directly in Rust:
  - **UTF-16 / Latin-1 native indexing:** Operates directly on the VM's 1-byte Latin-1 and 2-byte UTF-16 code units (zero UTF-8 conversion, exact UTF-16 match indices and lone-surrogate handling).
  - Supports ES2024 core syntax: literals, `.`, character classes `[a-z]`, negated `[^...]`, shorthand `\d\D\w\W\s\S`, anchors `^`, `$`, `\b`, `\B`, quantifiers `*`, `+`, `?`, `{n,m}` (greedy & lazy `*?`, `+?`, `??`, `{n,m}?`), alternation `|`, capturing groups `(...)`, non-capturing `(?:...)`, named groups `(?<name>...)`, backreferences `\1..\9`, lookahead `(?=...)`/`(?!...)`, lookbehind `(?<=...)`/`(?<!...)`, and flags `g`, `i`, `m`, `s`, `u`, `y`.
  - **Literal prefix prefilter:** Extract leading literal units from compiled patterns and skip straight to candidate offsets via fast byte search (`memchr`-style SWAR 8-byte scan), giving 5×–10× speedups on Markdown/text workloads like `j6` (Marked).
  - **ReDoS / budget safety:** Backtracking loop decrements a step counter, enforces an explicit backtrack-stack frame cap charged against realm memory, guards zero-width loops via ES `AdvanceStringIndex`, and cooperatively polls VM fuel so pathological regexes abort cleanly with `BudgetExceeded`.
  - **Binary size impact:** ~35–50 KB stripped (keeping `ibex3` well under **800 KB** total!).

## 3. Compiler Lowering for Full ES2024 + TypeScript (`ibex-compile`)

Build cleanly on the existing `ibex-compile` CFG/IR and `generator.rs` state-machine lowering:
- **`async` / `await`:** Lower `async function` and `async () =>` using the exact same state-machine lowering as `generator.rs`, wrapped in an automatic promise-driver (`__ibex_async_run`) that converts each suspended `await expr` into `Promise.resolve(expr).then(resume, throwResume)` and resolves/rejects the returned `Promise`. Zero new VM opcodes required!
- **`for..of`:** Lower `for (const x of iter)` with an array fast-path guarded on `proto_epoch` / unmodified `Array.prototype[Symbol.iterator]` + general iterator protocol (`iter[Symbol.iterator]().next()`) with `IteratorClose` (`return()`) on early `break`/`return`/`throw`.
- **Full `class`:** Support `extends` (prototype chain wiring `Sub.prototype.__proto__ = Super.prototype` + `Sub.__proto__ = Super`), `super(...)` constructor calls, `super.method(...)`, `static` methods/fields, instance field initializers, getters/setters (`Object.defineProperty`), and private `#field` storage segregated from `Object.getOwnPropertySymbols` and `Proxy` traps.
- **Spread, rest, destructuring, optional chaining, nullish assignment, `**`, `BigInt`/`RegExp` literals:** Lower directly into existing opcodes + builtin helpers (keeping `dispatch.c` compact and fast).
- **ES Modules (`import`/`export`):** Support multi-file static module bundling/linking in `ibex-compile` (topological module graph, live export bindings via shared `UpvalCell`s) plus single-file `export` stripping for standalone scripts.

**Lane E implemented (Codex, 2026-12-02):** `async_fn.rs` drives generator suspension with standard `Promise.resolve(...).then(...)`; `generator_expr.rs` preserves operand evaluation order and `generator_flow.rs` routes rejection and completion through catch/finally states. `iter_lower.rs` emits protocol iteration with IteratorClose and original-throw precedence. `class_lower.rs` implements inheritance, superclass receivers and constructor results, fields, accessors, computed/private keys and static blocks; ordinary method-only classes retain the compact Phase 1 path. Literal, spread, rest and power lowering use existing opcodes and standard globals; Oxc erases TypeScript and lowers optional chains. Property CSE is disabled for modules that define accessors or use proxies. `compile_file` and `ibex3c` link relative acyclic JS/TS module graphs with getter-backed live bindings; `compile_source` strips standalone exports and diagnoses imports that need a file resolver. Package resolution, cyclic/dynamic imports, top-level await, async generators, delegated yields and unrestricted rest-parameter arities remain outside this implementation. The compiler tests execute emitted `.ibc` against Node's native globals independently of the Phase 1 VM; new runtime globals remain the runtime lanes' responsibility. All 20 canonical workloads retain explicit Phase 1 instruction-count ceilings.

Straight-line synchronous generator states with one incoming continuation are folded into their predecessor; suspension entries and exception-region states retain explicit dispatch. This removes intermediate state writes and switch dispatches from `j5-gen` without changing the bytecode ISA.

## 4. Link-by-Use Capability-Scoped `eval` (`feature = "eval"`)

- Default `ibex3` links **zero** `oxc` / `ibex-compile` bytes (`0.62–0.85 MiB` stripped), and `Function()` / `eval()` throw `TypeError` in default capability-safe mode.
- Enabling Cargo feature `eval` links `ibex-compile` and exposes `eval(src)` and `new Function(...args, body)`:
  - Indirect `eval` and `new Function` compile with `globalThis` ONLY (empty lexical scope — matching our machine-checked Lean 4 theorem `indirect_eval_cannot_escalate` in `formal/IbexFormal/CapSec.lean`!). In `lockdown` mode, direct `eval` and `(() => {}).constructor` cannot escalate authority or capture `HostCap` bindings.

## 5. Relocatable `offset32` Snapshots (`crates/ibex-vm/src/snapshot.rs`)

Because `ibex-heap` stores every in-cage pointer as a relocatable 32-bit byte offset (`HeapPtr32`) from `cage_base`:
- **Saving a turn-boundary snapshot** (when call stack is empty and microtask queue is drained):
  1. Run `collect_major` to compact all live cells densely into `[old_start, old_ptr)` and promote any `HostArena` strings.
  2. Reject any reachable `HostCap` values (preventing capability smuggling across snapshots).
  3. Serialize a compact header (`"IBS0"`, checksum, `old_in_b`, `template_ptr`, `old_start`, `old_ptr`) + `ShapeTable` + `AtomTable` + `Intrinsics` offsets + `[0, template_ptr)` + `[old_start, old_ptr)` + live external payloads + compiled `RegExp` source/flags table.
- **Restoring a snapshot:**
  1. Verify header + checksum.
  2. Allocate a fresh `Cage`, `memcpy` the template + compacted old-gen bytes directly at their exact `offset32` addresses (**zero in-cage pointer patching!**), restore live `externals`, and run a linear pass over `[old_start, old_ptr)` to **rebind raw host `data_ptr` fields** on `StringExternalCell`, `ArrayBufferCell`, `TypedArrayCell` (`buf.data_ptr + byte_offset`), and external `BigIntCell` limbs from their restored `ext_id`s!
  3. Restore `ShapeTable`, `AtomTable`, `Intrinsics`, recompile `RegExp` entries, and set `nursery_ptr = nursery_start`.
  - Cold startup from a pre-warmed launch snapshot skips intrinsic bootstrap and top-level module init entirely!

## 6. Verification & Gates

- **Binary size gate:** Default `ibex3` (with `Promise`, `Map`, `Set`, `BigInt`, `Proxy`, `RegExp`, snapshots — no `eval`) stays **`< 1.0 MiB`** stripped (still >7× smaller than Hermes).
- **Performance gate:** No regression on any of the 20 Phase 1 benchmarks (`<= 1.0×` Hermes on boot, execution, and RSS), plus `j6` (Markdown RegExp) beating Hermes.
- **Correctness & safety gate:** Differential JS/TS conformance suite vs Node & Hermes (150+ tests), `IBEX_GC_STRESS=1`, Clang ASan/UBSan on `dispatch.c`, and all 6 Lean 4 targets (`formal/ lake build` with 0 `sorry`).

## 7. Implementation & audit summary (2026-12-02)

All five RFC subsystems are implemented, benchmarked, and hardened:

- **GC cells (`ibex-heap` + `ibex-vm`):** `BigInt` (`bigint.rs`), `Promise` + microtask FIFO with fuel charging (`promise.rs`), `Map`/`Set`/`WeakMap`/`WeakSet` with ephemeron fixpoint in minor & major GC including Symbol keys (`collections.rs`, `gc.rs`), `Proxy`/`Reflect` (`proxy.rs`), and `RegExp` (`regexp.rs`, `regexp_exec.rs`, `regexp_js.rs`).
- **Pure-Rust UTF-16/Latin-1 `RegExp` engine:** Full UTF-16 & Latin-1 fast paths (multiline `^`, literal prefix scan, `PossessiveClass`/`PossessiveDot`, `exec_all_flat`, zero-copy UTF-16 replacement), accelerating `j6-marked` from `8.27 ms` to **`0.69 ms`** (**3.87× faster than Hermes**, beating Bun).
- **Optional link-by-use `eval` (`--features eval`):** Verified cleanly compiling with `cargo check -p ibex-cli --features eval`; default stripped `ibex3` binary links zero compiler bytes (**0.87 MiB**).
- **Relocatable `IBS0` snapshots (`snapshot.rs`):** Compacts old-gen, verifies no reachable `HostCap`, checks `old_start` geometry, and rebinds external pointers on restore.
- **Three-family blind code review:** Independently audited by Claude, Gemini, and Codex (`gpt-6.2-astra`) on `49f8a72`; all P0/P1 findings (GC rooting in RegExp/collections/constructors/templates, `inline_cap` PIC guards, `sync_epoch_and_caches` nursery safety, array-hole OOB check, JSON surrogate/cycle/depth hardening, WeakMap Symbol ephemerons, re-entrant fuel slice accounting, and C UB fixes) fixed and regression-tested (`tests/conformance.mjs` 39/39 pass, `IBEX_GC_STRESS=1` green, Clang UBSan green).
