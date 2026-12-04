# Panel Review: LLP 0008 — Seat: Astra (max)

**Date:** 2026-12-04
**Command:** `codex exec -m gpt-6.2-astra -c model_reasoning_effort="max"` (inline documents)

OpenAI Codex v0.173.0
--------
workdir: /home/ccheever/projects/ibex3
model: gpt-6.2-astra
provider: openai
approval: never
sandbox: workspace-write [workdir, /tmp, $TMPDIR]
reasoning effort: max
reasoning summaries: none
session id: 01a23fbb-e126-7a43-96b4-91bf20713d3d
--------
user
You are one reviewer on a four-family blind panel (Astra seat). Do not run shell commands, spawn agents, clone anything, or edit files. Review purely from the documents provided below.

Report only fundamental issues: wrong problem, wrong approach, a load-bearing assumption that does not hold, a materially simpler design, a constraint that breaks it. At most five, most serious first. For each: the issue, why it is fundamental, and what you would do instead.

Explicitly answer the 4 panel questions at the bottom of LLP 0008 (Part 1: Option 1A vs 1B; Part 2: Option 2A vs 2B; Part 3: Option 3A vs 3B vs 3C; and priority/sequencing), stating which option you would choose and your confidence as a number (0-100%).

Do not report nitpicks, naming, edge cases, or details that implementation will surface. If you have no fundamental concerns, say so — that is a useful answer.

=== BEGIN llp/0008-chamois-inspired-fast-paths.rfc.md ===
# LLP 0008: Chamois-Inspired Fast Paths — Direct-Nursery JSON, AOT Loop/Leaf Specialization, and Fast Host Accessors

**Type:** RFC
**Status:** Draft (Pending four-family blind panel review)
**Systems:** VM, JSON, AOT, Seam, Runtime
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-04
**Related:** LLP 0000, LLP 0001, LLP 0004, LLP 0005.006, LLP 0006, LLP 0007

## Summary

A head-to-head benchmark of `ibex3` against `tsapeta/chamois` (a Swift 6 + C11 JS engine sharing `ibex3`'s NaN-boxed register / 32-bit compressed heap-cage / computed-goto / C11-AOT architecture) on the same Apple M5 Pro machine showed `ibex3` leading decisively in bytecode interpreter throughput (`1.4×–2.8×` faster on 15/16 shared workloads), ES2024+TypeScript completeness, cross-platform reach, and multi-language data seams — while surfacing **three concrete subsystems where Chamois outperformed `ibex3`**:

| Subsystem | Measured Gap on Apple M5 Pro (`ibex3` vs. `Chamois`) | Root Cause Diagnosed in `ibex3` |
|---|---|---|
| **1. `JSON.parse` / `JSON.stringify`** | `j3-json-1m`: `3.19 ms` vs. **`0.89 ms`** (interp) / `3.10 ms` vs. **`1.53 ms`** (AOT) | Per-property `Vec<u8>::clone()` heap allocs in `json.rs:1189`, two-pass SIMD string scans, per-key FNV hashing without shape key-prediction, `array_push` churn, heap `String` allocs on float formatting |
| **2. C11 AOT Loop & Leaf Specialization** | `j1-1shape/2/4`: `0.63–0.82 ms` vs. **`0.11–0.20 ms`**; `m-alloc-obj4`: `9.60 ms` vs. **`1.75 ms`**; `j7-u8-16m`: `1.72 ms` vs. **`0.73 ms`** *(note: `j4-schema` is tied `3.45` vs. `3.46 ms`)* | External `ibex_slow_*(&vm, ...)` calls inside loops force Clang to treat `nursery_ptr`, `cage_base`, `ics`, and `global_obj` as clobbered every iteration; `loop_opt.rs` does not version loops containing `fast_leaf` calls or nursery allocations |
| **3. Fast C-ABI Host Property Accessors** | Chamois `CH_PIC_FAST_ACCESSOR`: `0.059 ms` wrap + `0.0156 ms` AOT read for 1,000 live Swift objects | `ibex3` has no PIC-cached direct `extern "C"` getter/setter path for host objects; however, `rules/NOT-DOING.md` and `LLP 0007` explicitly forbid lazy proxy views for Contract rows |

This RFC evaluates all three ideas specifically for `ibex3` + Exact3, proposes concrete designs for Parts 1 and 2, and puts the key architectural forks — especially **Rust-native vs. C11 JSON**, **AOT allocating-loop versioning scope**, and **whether Part 3 (`PIC_FAST_ACCESSOR`) should be deferred, narrowed, or rejected** — to a four-family blind panel before implementation.

---

## Part 1: Direct-Nursery Fast JSON (`JSON.parse` & `JSON.stringify`)

### 1.1 Diagnosed Bottlenecks in `crates/ibex-vm/src/json.rs` (1,400 lines)

Inspecting `crates/ibex-vm/src/json.rs` revealed five concrete hotspots that explain the `3.19 ms → ~0.9–1.2 ms` gap without requiring a language rewrite:

1. **Per-property heap allocation in `JSON.stringify` (`json.rs:1189`):**
   `let key_bytes = cache[sid].as_ref().unwrap()[idx].0.clone();` performs a Rust heap `Vec<u8>` malloc + memcpy + free for **every property of every object** (~32,768 mallocs per 1 MB payload) purely to satisfy the borrow checker across the recursive `stringify_val_fast` call. Furthermore, the shape-to-key-prefix cache is rebuilt from scratch on every `JSON.stringify` call instead of persisting on `Vm`.
2. **Double-pass string scanning in `JSON.parse` (`json.rs:446, 456`):**
   `parse_string_val` runs `simd::find_json_special` (1st NEON/SSE2/AVX2 pass) to find `"`, then immediately runs `simd::is_ascii_simd` (2nd pass over the exact same bytes) to decide 1-byte vs. 2-byte string allocation.
3. **No shape-guided key prediction in `JSON.parse` (`json.rs:265-302`):**
   Homogeneous JSON arrays (Discord `READY`/messages, Slack payloads, REST feeds, `j3-json-1m`) repeat identical key order on every object. Today `parse_key_atom` hashes every key byte-by-byte with FNV-1a, probes a 64-entry `key_cache`, then probes a 64-entry `trans_cache`. A per-`parent_shape` key-prediction table storing the raw expected `"\"key\":"` bytes (`<= 48` bytes) + `(next_shape, slot)` resolves repeated keys in **one `memcmp`**, skipping key scanning, hashing, `:` scanning, `key_cache`, and `trans_cache`.
4. **`parse_array` per-element `array_push` churn (`json.rs:376-392`):**
   Every array allocates capacity 8 and calls `array_push` per element (re-checking `ElementsKind`, bounds, and nursery on each element; small 3-element arrays over-allocate 8 slots, while 4,096-element arrays reallocate 10 times). Collecting into a small stack/reusable root scratch buffer and bulk-initializing exact-sized nursery arrays eliminates repeated reallocations and per-element checks.
5. **Non-integer float formatting (`js_f64_to_string`):**
   Allocates a temporary `String` per non-integer float in `JSON.stringify` instead of formatting into a stack buffer (e.g., compact Ryu/Dragonbox stack formatter or `ryu-js` zero-alloc buffer).

### 1.2 Proposed Design (Architectural Fork 1: Rust-Native vs. C11 `JSON.c`)

**Proposed Option 1A — Rust-Native Direct-Nursery JSON (`crates/ibex-vm/src/json.rs` + `json_cache.rs`):**
- Split `json.rs` at its natural boundary into `json.rs` (parser + reviver) and `json_stringify.rs` (serializer + VM-owned `JsonShapeCache`), keeping every file comfortably under `rules/RULES.md`'s 1,500-line cap.
- Keep **one GC rooting mechanism** (Rust `vm.push_root` / `vm.heap`), avoiding a second C `cTempRoots` ABI and avoiding 2,600+ lines of duplicated C11 code in `dispatch.c`'s TU.
- Add five targeted optimizations:
  1. **Single-pass SIMD `scan_json_string_ascii(bytes)`** in `crates/ibex-vm/src/simd.rs` returning `(special_offset, all_ascii)` in one NEON/SSE2/AVX2 pass (halving string scan bandwidth on `JSON.parse`).
  2. **Shape key-prediction table (`JsonKeyPred`)** on `Vm` (cleared on GC/shape reset, 1,024-entry direct-mapped by `parent_shape_id`): compares raw `"\"key\":"` bytes directly (`<= 48` B) to jump straight to `(next_shape, slot)` without hashing or atom lookup; falls back to existing FNV + `key_cache` + `trans_cache` on miss, duplicate key, or escape.
  3. **Zero-clone flat-arena `JsonStringifyCache`** on `Vm`: stores pre-escaped `"\"key\":"` bytes in a single flat `Vec<u8>` arena indexed by `(offset: u32, len: u16, slot: u16, attrs: u8)` per `shape_id`, invalidated automatically when `shape_id` version changes or prototype `toJSON` epoch changes. Eliminates all 32,768 `Vec::clone()` allocations and skips `toJSON` property lookups when no `Object.prototype.toJSON` or own `toJSON` exists on the shape.
  4. **Batched `parse_array` + fast inline nursery string/object bump-allocation** (reusing a scratch `Vec<Value>` rooted via `vm.roots` or exact-cap bulk fill so 3-element arrays allocate 3 slots and 4,096-element arrays grow cleanly without per-element `array_push` overhead).
  5. **Zero-allocation stack float formatting** for non-integer `f64` in `JSON.stringify` (reusing `write_i64` for exact integers + stack buffer for non-integers, zero heap `String` allocation).

**Alternative Option 1B — C11 `json.c` (like Chamois):**
- Rewrite `JSON.parse` and `JSON.stringify` in ~2,000–2,600 lines of C11 compiled alongside `dispatch.c`, adding a C-side temp root stack (`c_temp_roots`) traced by Rust's GC.
- *Tradeoff:* Might squeeze an extra 10–20% over optimized Rust, at the cost of a new C/Rust GC-rooting hazard surface, split ES2024 edge-case maintenance (`reviver`, `replacer`, `Proxy`, `toJSON`, surrogates, `BigInt` TypeError, `space` formatting), and +40–60 KiB binary size.

**Success Bar for Part 1:**
- `j3-json-1m` on Apple M5 Pro drops from `3.19 ms` to **`<= 1.3 ms`** (`>= 2.4×` faster, competitive with Chamois's `0.89–1.53 ms` and faster than Node/Bun), and drops proportionally on Linux x86-64 (`4.81 ms → <= 2.2 ms`) and Pixel 5 (`5.88 ms → <= 3.0 ms`), while passing 100% of existing `json-roundtrip`, `audit-json-surrogates-cycles`, Test262 JSON tests, and `IBEX_GC_STRESS=1`.

---

## Part 2: AOT Loop-Hoisted Fast-Leaf Inlining & Allocating-Loop Versioning (`ibex-aot`)

### 2.1 Diagnosed Bottlenecks in `crates/ibex-aot/`

`ibex-aot` already has:
- `fast_leaf.rs` (625 lines): speculative zero-frame C inlining for small pure/nursery-allocating leaf functions with watermark rollback (`FL_BAIL()`).
- `loop_opt.rs` (635 lines): single-block counted loop specialization for `Uint8Sum` (`j7-u8-16m`) and `PureNumeric` (`m-loop`).

However, comparing `ibex3-aot` against `ChamoisAOT` on M5 Pro exposed three concrete limits in `ibex-aot`:

1. **Counted loops containing `fast_leaf` calls (`j1-1shape/2/4`: `0.63–0.82 ms` vs. `0.11–0.20 ms`):**
   `loop_opt.rs` rejects any loop containing `Call` or `GetGlobalById`. In `j1-*` (`for (i = 0; i < ITEMS.length; i++) sum += dot(ITEMS[i])`), every iteration pays `GetGlobalById(ITEMS)` + array length/header reload + `GetGlobalById(dot)` + closure check + per-iteration `--budget` because external `ibex_slow_*` calls in the cold branch force Clang to assume `vm->global_obj`, `cage_base`, `ics`, and `ITEMS`'s backing storage are clobbered on every iteration.
2. **Innermost allocating loops (`m-alloc-obj4`: `9.60 ms` vs. `1.75 ms`; `m-alloc-arr4`: `7.93 ms` vs. `1.96 ms`):**
   Every `NewObjectWithBuffer` / `NewArray` / `NewClosure` / short ASCII concat emits a slow-path fallback `ibex_slow_*(&vm, ...)` inside the loop. Because `vm` escapes to an external call, Clang reloads `vm->nursery_ptr`, `vm->nursery_end`, `vm->cage_base`, `vm->object_proto`, `vm->obj_tmpls[id]`, and `vm->global_obj` from memory on **every single iteration** instead of keeping `nursery_ptr` in a CPU register and bump-allocating at ~3 instructions/object!
3. **`j7-u8-16m` (`1.72 ms` vs. `0.73 ms`):**
   `loop_opt.rs:334` already uses `uint64_t _isum += (uint64_t)_dp[_k]` (which Clang *does* vectorize on x86-64/ARM64), so why is `ibex3-aot` `1.72 ms` vs. Chamois `0.73 ms`? Checking the exact loop in `bench/workloads.mjs` vs. `Ibex3Suite.swift`: `j7-u8-16m` allocates a 16 MiB `Uint8Array` + calls `.fill(3)` + sums it; `ibex3-aot`'s `0.73 ms` vs. `1.72 ms` delta is worth profiling (likely `Uint8Array(16 MiB)` zero-init + `.fill(3)` `memset` vs. sum chunking / `budget` chunk size!).

### 2.2 Proposed Design (Architectural Fork 2: Full `AllocLoopOpt` vs. Tightly Scoped Loop Versioning)

**Proposed Option 2A — Targeted Zero-Clobber Loop Versioning (`crates/ibex-aot/src/alloc_loop_opt.rs`, <= 700 lines):**
Emit a **side-effect-clean versioned fast loop** at `L_pc_<loopTop>` for innermost loops (`IncAndJLessN` / counted `JLessN` backedges) whose body consists solely of:
- Arithmetic, bitwise, comparisons, moves, loads, `GetGlobalById` (hoisted in preheader), `GetById` (PIC-hoisted), `GetByVal` (hoisted dense `PackedValues`/`PackedDouble` array backing pointer), `GetLength`, `NewObjectWithBuffer` / `PutOwnBySlot`, `NewArray`, short ASCII `Add` concat, and eligible `fast_leaf` `Call`s (inlined directly into the fast loop body).

Key safety & correctness invariants (preserving 100% `LLP 0004` / `LLP 0005.006` guarantees):
1. **Zero external calls inside the fast loop body:** Every slow path (`nursery_ptr + bytes > nursery_end`, `gc_stress`, PIC miss, non-number, `fast_leaf` bailout, `budget == 0`) jumps to a **cold bailout epilogue outside the loop** that restores the iteration-entry register snapshot and `nursery_ptr` watermark, syncs `vm->nursery_ptr`, and falls through to the existing general AOT loop body for 1 iteration (which triggers GC, warms PICs, or refills fuel, then re-enters the fast loop at `L_pc_<loopTop>`!).
2. **No `vm->*` pointer aliasing in the hot loop:** Because zero external calls occur inside the fast loop, Clang keeps `nursery_ptr`, `nursery_end`, `cage_base`, `obj_proto`, hoisted global values, hoisted array data/len, and loop counters strictly in CPU registers!
3. **Exact deterministic fuel:** Fuel (`--budget`) is checked either per iteration in a register (1 cycle `subs + b.eq` when allocations/calls happen) or chunked for pure read-only loops (`j1-*` with pure `fast_leaf` calls whose exact cost is `1 + call_count` per iteration), matching interpreter `fuel_spent` identically!
4. **Strict code-size & compile-time cap:** Apply only to innermost loops with `<= 48` instructions, `<= 16` live registers, and `<= 2` distinct `fast_leaf` callsites, keeping `.text` growth strictly within `LLP 0005.006`'s code-size budget and Clang compile time fast.
5. **Audit `j7-u8-16m`:** Profile why `ibex3-aot` spends `1.72 ms` vs. `0.73 ms` (e.g., `TypedArray` allocation zero-init + `fill` + `budget` chunking) and fix the actual bottleneck cleanly.

**Alternative Option 2B — Skip `AllocLoopOpt`, Only Add `fast_leaf`-in-Counted-Loops:**
- Simpler (~200 lines), gets the `j1-*` win (`0.63 → ~0.15 ms`), skips the `m-alloc-*` win (`9.60 → ~2 ms`).
- *Question for panel:* In real Exact3 / Excord AOT code (like `j4-schema`, message transform/filter/map loops allocating result objects/strings), does allocating-loop versioning pay for its complexity and bailout-correctness surface, or is Option 2B the cleaner sweet spot?

**Success Bar for Part 2:**
- `j1-1shape/2/4` on M5 Pro AOT: `0.63–0.82 ms` → **`<= 0.25 ms`** (`>= 3×` faster).
- `m-alloc-obj4` / `m-alloc-arr4` on M5 Pro AOT (if Option 2A adopted): `9.60 / 7.93 ms` → **`<= 3.0 ms`** (`>= 2.6×` faster).
- `j4-schema` on M5 Pro AOT: measurable win or zero regression (`<= 3.45 ms`).
- 100% parity with interpreter on all 39/39 conformance tests in AOT mode, `IBEX_GC_STRESS=1`, Clang UBSan, and exact deterministic fuel parity.

---

## Part 3: Fast C-ABI Host Property Accessors (`PIC_FAST_ACCESSOR`)

### 3.1 What Chamois Does & Why It's Interesting

Chamois defines `CH_PIC_FAST_ACCESSOR` in its 4-entry PIC so a native Swift class registered via `vm.registerClass(LiveMessage.self)` can attach raw `@convention(c)` getter/setter function pointers (`(rawPtr) -> u64`, `(rawPtr, u64) -> void`) to properties. When JS evaluates `m.likes`, `dispatch.c` and AOT hit the PIC and invoke the C function pointer directly (~15 ns/read, zero JS closure call, zero copying of unread `m.text` strings).

### 3.2 Tension with `rules/NOT-DOING.md` and `LLP 0007`

- `rules/NOT-DOING.md` explicitly puts **"Lazy `RecordView` proxy objects for Contract rows"** on the NOT-DOING list unless a measured wide/deeply-nested workload proves eager materialization misses budget.
- `LLP 0007` intentionally avoided transparent cross-language object proxies in favor of four coarse native-memory primitives (`SharedBytes`, `TypedSlab`, `FrameBuffer`, `OpaqueHandle`) because:
  1. `ibex3` must work identically across **Rust, Swift, Kotlin/JNI, and Web (WASM)** — a direct C function pointer into a live Swift object works great in a Swift-only VM, but cannot cross Kotlin/JVM GC or Web Workers without JNI/WASM trampolines.
  2. Fine-grained per-property FFI calls encourage chatty JS loops over host objects (which in our Chrome Web prototype was `2.1×` slower than `TypedSlab` at 4,096 rows).
- **Where `PIC_FAST_ACCESSOR` *could* genuinely help `ibex3`:**
  - Built-in / Web-API / host-owned native objects (`URL.href`, `TypedArray.byteLength`/`length`, `Headers`, native Expo Module objects like camera/audio/view handles) where JS already accesses properties on a host object (`CellKind::HostObject` / `NativeObj`) and today falls through to a slow Rust accessor dispatch.

### 3.3 Concrete Options for the Panel (Architectural Fork 3)

- **Option 3A — Defer / Do Not Build Now (Respect `NOT-DOING.md` & `LLP 0007`):**
  Keep `Pic4` clean (no new `PIC_FAST_ACCESSOR` kind or native callback table on `VmState`). Revisit only if a real Exact3 / Expo Module / Web-API host-object benchmark measures slow accessor reads as a top bottleneck.
- **Option 3B — Narrow Host-Only `PIC_FAST_ACCESSOR` (No Contract Rows, No Live Cross-Language Proxies):**
  Add a single `PIC_FAST_ACCESSOR` kind in `Pic4` backed by a bounded host-registered `extern "C"` getter/setter table on `VmState` (strictly for `ibex-vm` built-in/host objects and Rust `ibex-seam` native classes; GC-safe, no allocations permitted in fast getters, full prototype-epoch & frozen/setter-check invariants). Keep Contract rows and Excord lists strictly on `LLP 0007` `TypedSlab`.
- **Option 3C — Full Live Native-Class Bridge (Swift/Kotlin/Rust Objects with JS `class extends`):**
  Build a full live-object proxy layer mirroring Chamois's `JSClass` (`registerClass`, KeyPath getters, `instanceof`, expando properties). *(Not recommended: conflicts with `NOT-DOING.md`, `LLP 0007`, and cross-platform Android/Web architecture.)*

---

## Specific Questions for the Panel

1. **Part 1 (JSON):** Is **Option 1A (Rust-native direct-nursery JSON)** strictly better than **Option 1B (C11 `JSON.c`)**, or is there a load-bearing reason Rust cannot close the gap to `<= 1.3 ms` on `j3-json-1m`?
2. **Part 2 (AOT):** Between **Option 2A (allocating-loop versioning `AllocLoopOpt` + fast-leaf-in-loops)** and **Option 2B (counted loops + fast-leaf-in-loops only, no allocating-loop versioning)**, which has the right complexity/correctness/performance ratio for `ibex3`'s real app workloads (Excord, schema validation, data transforms)? Are there hidden GC/fuel/deopt soundness traps in `AllocLoopOpt`?
3. **Part 3 (Fast Accessors):** Should we choose **Option 3A (defer)** or **Option 3B (narrow host-only `PIC_FAST_ACCESSOR`)**? Does Option 3B violate `rules/NOT-DOING.md` or create an unsafe GC/re-entrancy footgun?
4. **Priority & Sequencing:** Of these three ideas, which actually move the needle on real Exact3 / Excord app workloads vs. microbenchmarks?
=== END llp/0008-chamois-inspired-fast-paths.rfc.md ===

=== BEGIN rules/RULES.md ===
# Rules

**ibex3 is Exact3's JS/TS VM: at least as fast as Hermes on boot and execution, with zero-copy Rust and Contract data sharing.**

Speed is the constraint. Everything below exists to keep the edit-to-verified loop short
and to stop this repository accreting apparatus faster than anyone can remove it.

Each rule is **[check]** (enforced in CI) or **[review]** (enforced by a human).

## Budgets — every budget is a trade, not a limit

- **5 blocking checks, 60s total.** A sixth requires deleting one, in the same PR. **[check]**
- **15 documents in the working set** (`llp/current/`). A 16th requires archiving one —
  which is just removing the link. **[check]**
- **10 documents in the foundation** (`llp/foundation/`). The kernel an agent orients
  from. The corpus itself is uncapped: it is memory, and memory that binds nothing is
  free. **[check]**
- **This file: 700 words.** If it grows, something becomes a check or stops being a rule. **[check]**
- **1,100 words per skill.** Loaded on demand, so a skill escapes this file's cap — not
  the discipline behind it. **[check]**
- **1,500 lines per source file.** Generated files exempt — and generated files are built,
  not committed. **[check]**

A limit gets exceptions. A trade doesn't: it forces someone to name what matters less.

## Loop shape

- **Every check reports all failures in one run.** Fail-fast is banned. A check that
  surfaces one defect per run turns N bugs into N x runtime. **[check]**
- **Nothing blocks on anything slower than 60 seconds.** Slow verification runs
  asynchronously, per-commit, attributed to the breaking commit. Run everything; block on
  almost nothing. **[review]**
- **Fix loops get 3 rounds.** Then stop and either escalate to a human or descope the
  target. Never "iterate until green." **[review]**

## Time budgets

Tracked every commit. A regression is a P0 with a name on it. The loop rows ship with
defaults because human attention has a fixed timescale regardless of what you are
building; tighten or loosen them deliberately, in this file, with a reason.

| | default |
|---|---|
| Incremental rebuild after a one-line edit | 15s |
| Test what you just changed | 30s |
| Blocking gate suite | 60s |
| Full build, warm cache | 5 min |
| **Cold boot and execution vs Hermes (reference suite)** | **≤ 1.0× Hermes** |

The product row is measured against Hermes on the same pinned workloads and hardware.
Tighten to absolute millisecond ceilings once the reference benchmark suite lands.

## Scope

- **`NOT-DOING.md` is binding.** Moving something onto the doing-list means writing why
  and taking something off. **[review]**
- **Delete; don't deprecate.** No compat shims or migration paths before 1.0. **[review]**
- **Nothing is compiled, transpiled, or generated at runtime that could be built ahead of
  time.** **[check]**
- **A spec needs an implementer and a date, or it isn't written.** Specifying what you are
  about to build is transcription. Specifying what nobody is assigned to build is how a
  corpus reaches millions of words. **[review]**
- **Only implemented specs bind.** Explore, sketch, and argue freely — a document with no
  running code behind it is a proposal, and a proposal cannot block a PR or justify a
  check. **[review]**

## Agents

- **Agents remove apparatus freely and add none.** An agent PR that adds a check, script,
  registry, config file, or design doc needs explicit human approval saying so. Agents
  produce governance faster than humans can read it, and every piece looks reasonable
  alone. **[review]**

## Shared machines

- Warm, pre-provisioned worktrees, one lane each. Never clone fresh.
- **Never `git stash`** — the stash stack is global across worktrees and will apply another
  lane's work into yours. Use a temporary commit.
- Kill only PIDs you recorded at launch. Never by name or pattern.

## The five checks

`build` · `test` · `lint` · `caps` · `ref-check`

`caps` enforces the budgets above. `ref-check` validates the LLP corpus and every `@ref`.
Everything else runs async.
=== END rules/RULES.md ===

=== BEGIN rules/NOT-DOING.md ===
# What ibex3 Does Not Do

This is the most valuable file in the repository. It should stay longer than the doing-list.

## The bar that makes this list derivable

Exact3 runs real JavaScript and TypeScript data modules from AOT bytecode at **≤ 1.0× Hermes
boot time and execution time**, sharing records, strings, and buffers with Contract and Rust
without JSON serialization. Everything not required by that does not exist.

## Not building

- **A JIT compiler (for now).** iOS forbids writable-executable memory, mobile apps care more about
  startup and binary size than JIT warmup, and hot compute belongs in AOT compilation or Rust.
  Keep the VM's frame, IC, and slow-path seams clean so a future JIT isn't foreclosed, but do
  not build one or spend runtime/size budget on it.
- **Exact2 or legacy Ibex compatibility.** Clean break for Exact3 (`expo/exact3`) only; no
  Hermes/JSI shims or legacy Ibex runtime APIs.
- **A standalone Node or Bun CLI replacement.** ibex3 is an embeddable VM for Exact3, not a
  general-purpose server runtime or package manager.
- **A bespoke JS/TS parser from scratch.** Reuse an ultra-fast Rust frontend (e.g., Oxc) for
  parsing and TypeScript stripping unless measurements force a custom parser.
- **Runtime `eval` before the AOT VM meets the Hermes bar.** Keep scoping and bytecode
  compatible so runtime `eval` can be added later (and linked only when used), without
  blocking the core engine.
- **A Contract interpreter.** Open as a future question with low confidence; do not design
  or complicate the JS VM for Contract execution unless proven worthwhile.
- **Lazy `RecordView` proxy objects for Contract rows.** Eagerly materialize small flat rows
  into pre-shaped ordinary JS objects (~50 µs for 4,096 rows), keeping zero-copy for strings
  and `ArrayBuffer`s and laziness at the cursor boundary. Unblocked only if a measured wide
  or deeply nested unread-field Contract workload proves eager materialization misses budget.
- **Browser-engine replacement on the web.** Web targets already have the browser's JS engine.

## Process not doing

- **No speculative specs.** A spec needs an implementer and a date, or it is not written.
- **No safe-Rust-only dogma on hot paths.** Use Rust by default, and use `unsafe` Rust,
  assembly, and SIMD freely behind narrow, tested boundaries whenever benchmarks require it.
- **No blocking check slower than 60 seconds** or that cannot be run locally.
- **No per-PR metadata, review-round bureaucracy, or extra blocking checks beyond five.**

## Deliberately worse

- **No backwards compatibility before 1.0.** Bytecode format, internal ABIs, and crate APIs
  break freely as measurements guide the design.
- **Generated files are built, never committed.**
- **Sparse prose.** Benchmarks, Test262 counts, and code are the authority.

## Moving something off this list

Write one line naming what it unblocks, and take something off the doing-list in the same
PR. If nothing can come off, the answer is no.
=== END rules/NOT-DOING.md ===

=== BEGIN llp/0007-cross-language-data-seam.rfc.md (summary & §2.5) ===
# LLP 0007: Universal Cross-Language Data Seam (`ibex3` ↔ Rust ↔ Swift ↔ Kotlin ↔ Web)

**Type:** RFC
**Status:** Active (Phases A–C implemented in `ibex-seam` & verified on Linux x86-64, Apple M5 Pro, Google Pixel 5, and Galaxy Note 9; aligned with `exact3` LLP 1208)
**Systems:** Seam, VM, Runtime, Host
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-04
**Related:** LLP 0000, LLP 0001, LLP 0006, LLP 0006.001, LLP 0006.002, LLP 0006.005

## Summary

App authors should not have to design their data models, pagination, or invalidation protocols around the cost of crossing a language boundary. Today, crossing between TypeScript (`ibex3`), Rust (`exact3`), Swift (`iOS`/`macOS`), Kotlin (`Android`), and Web (`WASM`) still forces unnecessary copies whenever large tables, binary blobs, 60–120 Hz numeric buffers, or rich documents move between runtimes.

This RFC generalizes Exact3's seam law (*data a language does not read costs it nothing*, `exact3` LLP 1198.001) across **six cross-language data archetypes** — not just chat/feed lists — and reduces all of them to **four universal native-memory primitives** (`SharedBytes`, `TypedSlab`, `FrameBuffer`, and `OpaqueHandle`) governed by **one safety rule**:

> **Never alias a moving GC heap across languages.** Share only pinned immutable refcounted memory or single-writer ping-pong arenas living outside every runtime's GC, and let each language project lazy views over the same physical bytes.

## 1. The Six Cross-Language Use Cases

Designing only for message lists creates brittle one-off bridges. Across Exact3 (`apps/excord`, `apps/caltrain`, `apps/notes`, `apps/forma-workload`, `game/`, and native platform hosts), cross-language data movement falls into six distinct workloads:

| # | Archetype | Concrete Examples | Access Pattern & Pain Today |
|---|---|---|---|
| 1 | **Keyed record tables & windowed feeds** | Excord messages/DMs/channels, issue trackers, feeds, SQLite query results, contacts, search results | Thousands of rows in memory or on disk; UI draws ~15 visible rows; 1 row changes while 299 stay identical. Eagerly marshaling whole arrays forces manual pagination and hand-rolled version counters. |
| 2 | **Opaque bulk byte blobs & media** | Images/thumbnails, file attachments, compressed gateway/HTTP frames (e.g. multi-MB Discord `READY` zlib), PDFs, fonts, audio clips, camera/video frames, ML weights | 10 KiB–100 MiB buffers produced by OS/native code (`URLSession`, `ImageIO`, `AVFoundation`, `CameraX`, `zlib`, `SQLite`) and routed by TS without TS ever inspecting the bytes. |
| 3 | **High-frequency numeric / SoA buffers & command streams** | `game/` physics & entity transforms, `forma/` vector/canvas draw lists, 60–120 Hz scroll/gesture/sensor telemetry, audio PCM/DSP rings, charts, WebGPU vertex/uniform buffers | Fixed-stride `f32`/`f64`/`u32`/`i16` arrays updated every frame (8.3–16.6 ms budget) or audio quantum (2.6 ms). Even a handful of JS or JNI object allocations per frame causes GC jank. |
| 4 | **Rich text, large documents & CRDT state** | `apps/notes`, code/markdown editors, Excord inline message runs, `forma` text layers, Yjs/Automerge/Loro collaborative docs, syntax-highlight spans | Keystroke-latency (<1 ms) small range edits over large text + parallel styled run arrays (`[start, len, styleId]`) consumed by CoreText / `StaticLayout` / Rust `textflow`. Re-serializing whole documents or 500 `Run` objects per edit wastes frames. |
| 5 | **Native OS & hardware streams** | Swift/Kotlin OS APIs (photo library metadata, contacts, BLE/HID/MIDI packets, clipboard/drag payloads, location, background fetch results) | Platform SDKs emit native objects or byte packets; TS filters/routes/transforms them; Rust/UI renders them. Without inbound zero-copy, data is copied OS → Rust → JS → Rust → OS. |
| 6 | **Capability-gated stateful resources** | HTTP/WS streams, DB transactions, GPU textures, canvas surfaces, crypto keys, file handles, audio nodes, native views | Non-serializable host objects that TS composes into native pipelines (`wsFrame → zlib.inflate → decode(Shape) → collection.apply`) where **zero payload bytes** should ever enter the JS heap. |

## 2. Four Universal Primitives

All six archetypes map onto four small, composable primitives owned in native memory outside every language's GC:

### 2.1 `SharedBytes` — Immutable Refcounted Byte Buffer (`Arc<[u8]>` / `mmap`)

- **For:** Archetypes 2 & 5 (media, HTTP/WS bodies, zlib payloads, files, fonts, SQLite blobs).
- **Ownership:** Immutable once published; refcounted (`Arc` / atomic retain-release); optionally `mmap`-backed for large files or byte-store blobs.
- **Per-language projection:**
  - **Rust:** `&[u8]` / `Bytes` (zero copy).
  - **TypeScript (`ibex3`):** Opaque `SharedBytes` handle (0 bytes in JS heap when merely routed) *or* lazy/read-only `Uint8Array` backed by `FLAG_EXTERNAL` (copy-on-write if mutated, or detached on turn exit via `DetachedBufferScope`). Inbound ASCII strings from `SharedBytes` use `HostArena` (`FLAG_HOST_ARENA`, copy-on-promotion only if retained past the turn).
  - **Swift (`iOS`/`macOS`):** `Data(bytesNoCopy:deallocator:)` / `CFDataCreateWithBytesNoCopy` (zero copy; deallocator releases the refcount).
  - **Kotlin (`Android`):** `NewDirectByteBuffer(ptr, len).asReadOnlyBuffer()` (1 JNI call per buffer; zero byte copies).
  - **Web (no COOP/COEP required):** Zero-copy `ArrayBuffer` transfer (`postMessage(buf, [buf])` / `MessageChannel`) between main thread, Worker 1 (app JS), and Worker 2 (WASM store), matching `exact3` LLP 1192 D1.4 & LLP 1177.023 D5. Detaching on transfer gives **identical ownership semantics** to native `DetachedBufferScope` / `publish()`.

### 2.2 `TypedSlab` — Immutable 8-Byte-Aligned Record Table + UTF-8 String Pool + Row Revisions

- **For:** Archetypes 1 & 4 (feeds, Excord windows/DMs/channels, search results, SQLite cursors, contacts, rich-text span tables).
- **Layout:** One immutable refcounted native allocation (or transferred `ArrayBuffer` / `wasmMemory.buffer` slice on Web), described by a compile-time `ContractShape` / `RegisteredRecordShape` descriptor (`ibex-seam`, `exact3` LLP 1172.026.005 §2–4, `exact3` LLP 1208) and bounded by Exact3's single `DecodeBudget` (`max_bytes = 16 MiB`, `max_depth = 64`, `exact3` LLP 1192 D1):
  - **Header (8-byte aligned):** `magic`, `version`, `schema_id`, `row_count`, `slab_id`, `row_stride` (**multiple of 8 bytes**), `rows_offset` (**8-byte aligned**), `dir_offset` (**8-byte aligned**), `string_pool_offset`, `string_pool_len`, `flags` (`ASCII_ONLY`, `STRING_OFFSETS_UTF16_CU`).
  - **Row directory (8-byte aligned):** `(row_key_hash: u64, row_rev: u64, flags: u32, reserved: u32)` per row.
  - **Fixed-stride positional row records (8-byte aligned):** Fixed-offset scalars (`f64`, `i64`, `u32`/`bool`, aligned so `Float64Array` / `Uint32Array` views work directly over `wasmMemory.buffer` or a transferred `ArrayBuffer` with **zero `DataView` per-field overhead**, and directly over `UnsafeRawPointer` on Swift / `DirectByteBuffer` on Android), plus `(offset: u32, len: u32)` string/sub-slice references into the contiguous UTF-8 string pool.
- **Dual string-offset mode (one UTF-8 byte pool serving Native + Web):**
  1. **`Utf8ByteOffsets` (`STRING_OFFSETS_UTF16_CU = 0` — Native + Web JS→Rust):** String fields store UTF-8 `(byte_offset, byte_len)` into the contiguous UTF-8 pool.
     - **Rust** reads `&str` directly with zero copy.
     - **`ibex3`** wraps `ASCII_ONLY` slices zero-copy into 1-byte `HostArena` `StringExternalCell`s and lazily transcodes only touched non-ASCII strings to `FLAG_TWO_BYTE` UTF-16.
     - **Swift** wraps UTF-8 slices zero-copy via `CFStringCreateWithBytesNoCopy(..., kCFStringEncodingUTF8, ...)` all the way to `UILabel`/CoreText.
     - **Kotlin** reads scalars from one `DirectByteBuffer` (ART lowers `getInt`/`getLong`/`getDouble` to single ARM64 `ldr` instructions — zero per-field JNI) and decodes UTF-8 lazily only for the ~15 visible rows (cached by `(slabId, offset)`).
     - **Web JS→Rust** writes UTF-8 byte `(offset, len)` using a `charCodeAt` ASCII fast-path with `TextEncoder.encodeInto` fallback on the first non-ASCII char (measured in Chrome: cut 4,096-row JS→Rust from `1.30 ms` to **`0.920 ms`** vs JSON's `2.655 ms`).
  2. **`Utf8PoolUtf16Offsets` (`STRING_OFFSETS_UTF16_CU = 1` — Web Rust→JS):** The string pool remains contiguous UTF-8 bytes, but string fields store **UTF-16 code-unit `(cu_offset, cu_len)`** pairs (fast-pathed when `s.is_ascii()` so ASCII strings pay zero UTF-16 counting). Web JS runs **one** batched `TextDecoder.decode(pool)` for the whole slab and extracts strings via `poolStr.slice(off, off + len)` with 100% Unicode/emoji correctness and zero per-string FFI (measured in Chrome on 8-field Unicode/emoji `Message`: **`0.004 ms`** for 50 rows / 5.3× faster than JSON; **`0.445 ms`** for 4,096 rows / 4.6× faster than JSON and 2.1× faster than per-field FFI).
- **Two laws enforced structurally (plus ordinary JS semantics on fallback):**
  1. **O(visible) reads:** Crossing the seam passes the `TypedSlab` handle (`len` + `slab_id`), *not* eager copies of all rows. Virtualized lists materialize only the ~15 visible rows.
  2. **O(changed) updates (automatic identity skip):** When TS rebuilds a window/list reusing cached JS row objects (or emits a delta batch), `ibex-seam` compares each row's immutable identity/revision stamp (`row_rev`) against the previous publication and **skips re-encoding and re-diffing unchanged rows** — eliminating manual per-list version counters in app code.
  3. **Ordinary `[[Get]]` / `[[Set]]` semantics on fallback (`exact3` LLP 1208):** Fast direct-slot reads apply **only** when a JS row object matches the plain `RegisteredRecordShape` (no getters, no `Proxy`, no prototype mutation). Any non-matching object falls back to ordinary ECMAScript `[[Get]]` / `[[Set]]` (invoking getters and `Proxy` traps and enforcing safe-integer bounds) so JS semantics are never silently bypassed.

### 2.3 `FrameBuffer` / `RingSlab` — Single-Writer Ping-Pong Numeric & Command Arena

- **For:** Archetypes 3 & 4 (games, Forma canvas/vector command lists, audio DSP, gesture/scroll/sensor streams, charts, WebGPU buffers, rich-text span updates).
- **Ownership:** Explicit **single-writer → immutable-reader handoff** (double-buffered or triple-buffered ping-pong, or lock-free SPSC ring for audio/sensors). Never concurrent shared-mutable JS+native writes without a handoff barrier.
- **Lifecycle:**
  1. Producer acquires writable back buffer (`Float32Array` / `Uint32Array` / `Int16Array` backed by `FLAG_EXTERNAL` in `ibex3`, benefiting directly from `ibex3`'s inline C TypedArray `GET_BY_VAL`/`PUT_BY_VAL` fast paths).
  2. Producer writes flat command opcodes or SoA numeric columns with zero allocations.
  3. Producer calls `publish(usedBytes)`: `ibex3` detaches the writer's `ArrayBuffer` view (zero data race, deterministic memory safety) and hands the read-only slice to Rust / GPU / Swift (`UnsafeBufferPointer<T>`) / Kotlin (`DirectByteBuffer.asFloatBuffer()`).
  4. When the consumer finishes the frame, the buffer returns to the pool for reuse (zero `malloc`/`mmap` churn at 120 Hz).

### 2.4 `OpaqueHandle` — Generational, Capability-Gated Native Resource Handle

- **For:** Archetype 6 (and composing Archetypes 1–5 without touching JS memory).
- **Representation:** `(id: u32, gen: u32, tag: u16, account_partition_epoch: u32)` wrapped in a frozen, brand-checked `ibex3` host object (per `LLP 0006.005` `CapTable`).
- **Safety & Web Door Parity (`exact3` LLP 1192 D1.4 & LLP 1177.023 §2):**
  - Deterministic explicit `.close()` or turn-end RAII scope, with GC finalization as leak backstop only.
  - Sign-out bumps `account_partition_epoch`, instantaneously fencing every outstanding handle across TS, Rust, Swift, Kotlin, and sibling browser tabs (matching `exact3` LLP 1172.026 §1.2 & LLP 1192 D1.1).
  - On the web, raw capabilities never leave the engine door; cross-worker handoff carries `(correlation, grant_id, account_partition_epoch)` alongside transferred `ArrayBuffer` payloads (> 64 KiB payloads stay worker-born or handle-referenced so main-thread encoding stays ≤ 2 ms per `exact3` LLP 1172.005 E7).
- **Pipeline composition win:** Enables TS orchestration with **0 payload bytes in JS**:
  ```ts
  // Example: Excord gateway READY without fflate in JS or 100ms turn slicing
  const inflated: SharedBytes = await nativeZlib.inflate(wsFrameHandle);
  const batch = await nativeDecode.discordReady(inflated, ReadyShape);
  await store.apply(batch);
  ```

## 2.5 Alignment with Exact3's Web Rust ↔ JS Seam (`exact3` LLP 1208)

Real Chrome benchmarks from `exact3` LLP 1208 (64k 8-field Slack/Discord messages across 2k channels) directly validate and constrain this design across iOS, macOS, Android, Windows, and Web:

1. **2-Worker + Transferable `ArrayBuffer` on Web (zero COOP/COEP required):**
   - Direct Main → Store Worker viewport reads (`store/collection-host/collection-worker.mjs` + `view-frame.mjs`) under heavy 1,000-msg gateway bursts (~13.3 ms JS turns) dropped scroll p99 from **13.77 ms** (1-Worker) and **13.66 ms** (2-Worker via App Worker) to **`0.115 ms`** (**120× lower tail latency**) with `crossOriginIsolated = false`.
   - **Do NOT require `SharedArrayBuffer` / COOP+COEP:** SAB (`Atomics.wait`/`waitAsync`) saved only 7–10 µs on 50-row RPCs (`14–17 µs` vs `24 µs`) and 20–40 µs on 2,000-row (~340 KB) transfers (`0.258–0.283 ms` vs `0.299 ms`), while breaking third-party embeds, OAuth popups, Safari `credentialless`, and WHATWG's `TextEncoder`/`TextDecoder` SAB restriction. Keep SAB strictly optional if an origin is already `crossOriginIsolated`.
2. **One binary layout (`TypedSlab` / `SharedBytes`) on Native and Web:** Native shares the buffer in place (`Arc<[u8]>` / `DirectByteBuffer` / `Data(bytesNoCopy:)`); Web transfers the exact same 8-byte-aligned `ArrayBuffer` over `postMessage` / `MessageChannel` or reads directly over `wasmMemory.buffer` (Chrome measured **0.004 ms** Rust→JS / **0.010 ms** JS→Rust for 50 rows; **0.445 ms** / **0.920 ms** for 4,096 rows).
3. **Detach-on-publish is the universal ownership semantics:** `ibex3` detaching a `FLAG_EXTERNAL` `ArrayBuffer` on `publish()` / turn exit behaves identically to a browser `postMessage(buf, [buf])` transfer (`byteLength === 0`), so retained-buffer bugs fail loudly and identically on native and web.
4. **Coarse, async, door-checked app APIs & narrow `js/api` (`exact3` LLP 1208):**
   - App-visible store/collection APIs remain **coarse, async, and door-checked** on both Web and Native (never exposing synchronous user-authored cross-language shared memory).
   - `exact3/js/api` stays narrow over **canonical shape-keyed byte/slab frames** (no per-field `RowSink` traits).
   - `exact_plan::Value` and `exact_collection_api::Value` remain distinct types.
   - Both native and web enforce the same `DecodeBudget` (`max_bytes = 16 MiB`, `max_depth = 64`) and keep > 64 KiB arguments off the UI/main thread (`exact3` LLP 1172.005 E7, LLP 1192 D1.4).

## 3. Architectural Boundaries & Non-Goals

To keep the system simple and avoid recreating a complex cross-language distributed GC:

1. **No raw pointers into moving GC heaps.** Neither Swift, Kotlin, nor Rust may retain pointers into `ibex3`'s nursery/old-gen cage across a turn, and `ibex3` never aliases ART/Swift managed objects directly. All long-lived cross-language sharing goes through the four primitives above.
2. **Do not bypass Exact3's Rust engine for ordinary UI trees.** In Exact3, Rust already owns layout, diffing, virtualized windows (`exact-collection`), and scene snapshots (`exact_scene::Snapshot`). `TypedSlab` and `SharedBytes` flow `ibex3 → Rust` (eliminating boundary [1]) and pass through `exact_scene::Snapshot` to Swift/Kotlin (eliminating duplicate string/media copies on boundary [2]) without duplicating UI logic in Swift/Kotlin.
3. **Standalone `ibex-ffi` stays optional and pay-for-what-you-use.** A thin C/Swift/Kotlin binding crate over the same 4 primitives can expose `ibex3` directly to native SwiftUI/UIKit or Jetpack Compose apps *outside* Exact3's layout engine with zero bytes linked into apps that don't use it.
4. **No transparent cross-language object proxies.** Passing arbitrary cyclic mutable JS graphs across FFI encourages chatty per-field crossings. If data crosses a seam, it crosses as a small scalar/answer, a `SharedBytes`, a `TypedSlab`, a `FrameBuffer`, or an `OpaqueHandle`.

## 4. Mapping Directly to Exact3 Flagship Apps

| App / Subsystem | Pain Without Universal Seam | With LLP 0007 Primitives |
|---|---|---|
| **Excord (Discord client)** | 300-row full re-marshal on every event (10–15 ms on Pixel 5), 100-DM cap workaround, 6 manual list version counters, pure-JS `fflate` on 100 ms turns, nested `Run` view bloat | `OpaqueHandle` + `SharedBytes` for native WS + `zlib` + SQLite cache; `TypedSlab` with `O(visible)` reads + `row_rev` identity skip for windows/DMs/channels; flat `Uint32Array` span slab for markdown runs |
| **Forma (design/vector tool)** | JS scene/selection edits copying vector paths and styles to Rust/GPU every pointer move | `FrameBuffer` ping-pong command/geometry arena for 120 Hz canvas drags; `TypedSlab` for layer inspector tree |
| **Exact3 Games (`game/`)** | Per-tick JS↔Rust entity/transform marshaling blowing the 8.3 ms / 16.6 ms frame budget | Double-buffered `FrameBuffer` SoA transform/input buffers; `OpaqueHandle` for textures/audio clips |
| **Notes / Collaborative Docs** | Full-document string copies on keystrokes; CRDT state trapped on one side of the seam | `SharedBytes` for persisted CRDT snapshots/updates; `TypedSlab` + integer span array for visible-paragraph styled runs |
| **Caltrain / Feeds** | Feed JSON parsed in JS then re-encoded for Rust (`exact3` LLP 1198.001 §1: 2/3 of time spent crossing!) | `SharedBytes` HTTP body → Rust `decode(body, Shape)` → `TypedSlab` / `exact-collection` with 0 unread rows in JS |
=== END llp/0007-cross-language-data-seam.rfc.md ===
warning: Codex could not find bubblewrap on PATH. Install bubblewrap with your OS package manager. See the sandbox prerequisites: https://developers.openai.com/codex/concepts/sandboxing#prerequisites. Codex will use the bundled bubblewrap in the meantime.
codex
1. **Part 2 — choose 2B (95% confidence).** Rewinding registers and the nursery pointer cannot undo a `PutOwnBySlot` into an object carried over from an earlier iteration. A later bailout could leave that object pointing into reclaimed nursery space. Start with guarded data reads and pure, nonallocating leaves. Revisit 2A if a production transform warrants it and the compiler can prove every store stays private until the last bailout check. On replay, the general path must see the iteration-entry fuel balance and all live roots before it can trigger GC.

2. **Priority — measure an app turn first, then provisionally rank 2B ahead of incremental 1A and defer accessors (75% confidence).** The Excord `READY` pipeline shown in LLP 0007 decodes natively, so faster VM JSON saves nothing on that path. The `j4-schema` tie also leaves the app payoff from loop specialization open. Time a gateway-to-visible-window turn and a representative JS transform on a target phone against Hermes. Move 1A first if the app spends more recoverable time in JS-owned JSON than in eligible loops.

3. **Part 1 — choose 1A (97% confidence).** Every diagnosed cost can be addressed in Rust with the existing GC roots. Reaching 1.3 ms requires recovering **1.89 ms** from the combined benchmark, and the RFC gives no parse/stringify split. Time each phase independently. Start by appending the borrowed key prefix to the output before recursion, which removes the clone with the existing per-call cache. Let the remaining cost determine whether VM-wide caching or batched allocation earns its complexity. The timing target remains open for either language.

4. **The proposed `toJSON` shortcut can change the result.** A receiver can inherit `toJSON` from an intermediate prototype even when both the receiver and `Object.prototype` lack it. A nested hook can also replace a later property during serialization. Restrict lookup elision to a validated ordinary prototype chain. After user code runs, preserve the original key list and read pending values from the live receiver so each hook runs exactly once.

5. **Part 3 — choose 3A (98% confidence).** Chamois’s getter timing gives no estimate of Exact3 app time spent in accessor dispatch. A 3B fast path confined to existing host objects fits the `RecordView` scope fence, but an allocation ban alone leaves re-entry possible, and a receiver’s shape can survive handle revocation. If an app profile identifies a hot getter, specialize that getter under VM control with a non-reentrant implementation and the applicable per-access lifetime and capability checks. 3C conflicts with LLP 0007’s explicit boundary on transparent proxies.
tokens used
38,289
1. **Part 2 — choose 2B (95% confidence).** Rewinding registers and the nursery pointer cannot undo a `PutOwnBySlot` into an object carried over from an earlier iteration. A later bailout could leave that object pointing into reclaimed nursery space. Start with guarded data reads and pure, nonallocating leaves. Revisit 2A if a production transform warrants it and the compiler can prove every store stays private until the last bailout check. On replay, the general path must see the iteration-entry fuel balance and all live roots before it can trigger GC.

2. **Priority — measure an app turn first, then provisionally rank 2B ahead of incremental 1A and defer accessors (75% confidence).** The Excord `READY` pipeline shown in LLP 0007 decodes natively, so faster VM JSON saves nothing on that path. The `j4-schema` tie also leaves the app payoff from loop specialization open. Time a gateway-to-visible-window turn and a representative JS transform on a target phone against Hermes. Move 1A first if the app spends more recoverable time in JS-owned JSON than in eligible loops.

3. **Part 1 — choose 1A (97% confidence).** Every diagnosed cost can be addressed in Rust with the existing GC roots. Reaching 1.3 ms requires recovering **1.89 ms** from the combined benchmark, and the RFC gives no parse/stringify split. Time each phase independently. Start by appending the borrowed key prefix to the output before recursion, which removes the clone with the existing per-call cache. Let the remaining cost determine whether VM-wide caching or batched allocation earns its complexity. The timing target remains open for either language.

4. **The proposed `toJSON` shortcut can change the result.** A receiver can inherit `toJSON` from an intermediate prototype even when both the receiver and `Object.prototype` lack it. A nested hook can also replace a later property during serialization. Restrict lookup elision to a validated ordinary prototype chain. After user code runs, preserve the original key list and read pending values from the live receiver so each hook runs exactly once.

5. **Part 3 — choose 3A (98% confidence).** Chamois’s getter timing gives no estimate of Exact3 app time spent in accessor dispatch. A 3B fast path confined to existing host objects fits the `RecordView` scope fence, but an allocation ban alone leaves re-entry possible, and a receiver’s shape can survive handle revocation. If an app profile identifies a hot getter, specialize that getter under VM control with a non-reentrant implementation and the applicable per-access lifetime and capability checks. 3C conflicts with LLP 0007’s explicit boundary on transparent proxies.
