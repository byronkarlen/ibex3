# LLP 0015: End-to-End Formal Verification of the `ibex3` Security & Containment Boundary

**Type:** RFC
**Status:** Active (Phases 0–1 implemented & verified on 2026-12-05; Phases 2–3 remain non-binding exploratory roadmap gated on Phase 0–1 data — see `§7`, `TCB.md`, `VERIFICATION.json`, and `./scripts/verify-proofs.sh`. Revised after Pass 1 and Pass 2 blind 5-seat / 4-family panel reviews by Neon, Fable, Astra `gpt-6-astra max`, Opus, and Grok 4.7 — see `llp/reviews/0015-end-to-end-formal-verification.{neon,fable,astra,opus,grok}.md` and `llp/reviews/0015-end-to-end-formal-verification.pass2.{neon,fable,astra,opus,grok}.md`.)
**Systems:** Verification, Security, Heap, VM, Bytecode, AOT, Seam, Compiler
**Author:** Charlie Cheever
**Implementer:** Charlie Cheever / Antigravity
**Date:** 2026-12-05
**Revised:** 2026-12-05 (Pass 1 + Pass 2 synthesis across all 5 seats: reframed proof level honestly to offline-reproducible source-level verification with `rustc`/Clang/LLVM/Verus/Z3/`dispatch*.c` explicit in `TCB.md`; upgraded `T1b` to a complete In-Cage-Attacker Sandbox Model covering masked/≥40 GiB-guarded scaled offsets, EPT with table-owned lengths + `ibex-seam` turn-local arena table, and bounds-checking every cage-indexed host table including `vm->funcs[_fn_id]`; closed the live `CallBuiltin(u16)` arbitrary-`.ibc` escape and replaced dynamic `CallBuiltin(405)` with static `ResolveHostCap(dst, manifest_idx)` while clarifying VM-granularity vs. intra-realm package `T3` principals; fixed `Local<'a>` to a short-borrow API paired with `Handle<'scope>`, `NonNull<VmState>` C re-entry token, and realistic C↔Rust TCB boundaries; resolved `T1a`'s `panic = "abort"` vs. `unwind-ffi` profiles, `T2`'s semi-space headroom + kernel-vector accounting + memory-vs-time split, and lint-enforced zero-static/no-unwrap rules; added a 1-week Phase 0 Verus Feasibility Spike including a compositional safe-API proof and bit-vector `f64` checking; added a per-phase Claims Ledger and planned `LLP 0002` amendment upon spike completion.)
**Related:** LLP 0000, LLP 0001, LLP 0002, LLP 0004, LLP 0005.001, LLP 0005.002, LLP 0005.006, LLP 0006.005, LLP 0007, LLP 0013

## 1. Summary & Motivation

No production-speed JavaScript/TypeScript engine has ever shipped with a continuously checked, offline-reproducible formal proof of memory safety, resource containment, and capability isolation. V8, JavaScriptCore, and SpiderMonkey are multi-million-line C++ engines with multi-tier JITs; QuickJS and Hermes are smaller C/C++ engines with zero machine-checked proofs; safe-Rust engines (Boa, Nova) do not verify GC/NaN-boxing/capability invariants and do not hit Hermes-class throughput.

`ibex3` has an unusual architectural opening — serving **Exact3 on mobile devices** (`rules/RULES.md`: `≤ 1.0× Hermes`, ~1.4 MiB binary, zero-copy Rust/Contract seam) while also enabling **high-assurance embedded & agent sandboxes**:
- **Zero JIT:** No runtime code emitter, W^X memory, or speculative deopt tiers.
- **Small, zero-third-party-dependency runtime core (~64.1K LOC, `libc` only):**
  - `crates/ibex-value` — 682 LOC Rust (3 `unsafe` lines, 0 external deps)
  - `crates/ibex-bc` — 4,220 LOC Rust (1 `unsafe` line, depends only on `ibex-value`)
  - `crates/ibex-heap` — 2,904 LOC Rust (160 `unsafe` lines, `ibex-value` + `libc`)
  - `crates/ibex-vm` — 53,491 LOC Rust (1,254 `unsafe` lines) + 2,799 LOC C (`dispatch*.c`, `dispatch_abi.h`), 0 external Rust deps in default config
- **Explicit containment & capability primitives already built:** `max_heap_bytes`-sized VA cage (`cage.rs`), sealed 8-byte-aligned `HeapPtr32`, 4-pass `.ibc` verifier, generational copying GC, `max_heap_bytes` poisoning, deterministic `--fuel` + bounded `nested_overdraw_cap`, frozen primordials (`FLAG_FROZEN | FLAG_IMMUTABLE_PROTO`), `CapTable`, and ~33 µs `RealmTemplate` resets.

This RFC specifies a **credible, staged, offline-reproducible formal verification architecture** for `ibex3`'s security and containment boundary. Per `rules/RULES.md`, **only Phases 0 and 1 (dated, budgeted, spiked, and piloted)** are near-term executable work; **Phases 2 and 3 are explicitly non-binding exploratory roadmap** gated on measured Phase 0–1 data.

---

## 2. Honest Diagnosis: Six Concrete Trust Gaps on `HEAD`

Code audit across `HEAD` (verified during Pass 1 and Pass 2 panel reviews) identifies six concrete gaps that must be closed directly:

1. **Source-vs-Model & Unvendored Proof Gap.**
   `formal/IbexFormal/` (~6K LOC Lean 4, `0 sorry`) verifies hand-written *models*, not live Rust/C code, and is not wired into `scripts/verify-async.sh`. `formal/aristotle/` holds three historical audits pinned to `4aad5cc` — verifying **Rust MIR (`MiniRust.SepLogic`) and C11 source (`C2lean`/Cerberus)** under partial-correctness contracts (not compiled machine instructions, not termination), depending on external libraries (`Spec.Rust`, `SepLogic.Public`, `Mathlib`) absent from `formal/lakefile.toml`.
2. **Live `.ibc` Capability Escape (`CallBuiltin(u16)`).**
   `crates/ibex-bc/src/verify.rs:448` performs zero validation on `CallBuiltin`'s `u16` `builtin_id`, and `crates/ibex-vm/src/slow.rs:1248-1275` (`ibex_slow_call_builtin`) dispatches *any* `BuiltinId` with `bound_cap = 0`. Crafted `.ibc` bytecode can directly invoke `InvokeHostCap (7)`, `InvokeExternalNative (459)`, `BoundCallback (160)`, `Print (1)`, or `Eval (333)`, bypassing `CapTable` and grants.
3. **Unchecked Cage-to-Host Escapes & Wide C↔Rust Trust Seam.**
   - `crates/ibex-vm/src/dispatch.c:58-63` (`TRY_CALL_CLOSURE`) reads `_fn_id` from an in-cage `ClosureCell` and indexes `vm->funcs[_fn_id]` with zero bounds check (direct arbitrary code execution on cage corruption).
   - `crates/ibex-heap/src/cage.rs` maps `max_heap_bytes` (e.g., 64 MiB on iOS) with no offset mask, while C and Rust decode `cage + u32` (and scaled `cage + st_off + 16 + idx * 8u` up to **36 GiB** past `cage_base` at `dispatch_obj.inc.c:216,367,498`), AND `StringExternalCell`, `ArrayBufferCell`, `TypedArrayCell`, and `BigIntCell` store raw native `data_ptr`s inside the cage (`cell.rs:223,268,280,292`).
   - C trusts Rust layouts, capacities, and freeze invariants across far more than two PIC branches: `dispatch_obj.inc.c:76-85,155-172,210-225,396-412,481-569`, `dispatch_arith.inc.c:58-110` (`OP_GET/PUT_GLOBAL_BY_ID`), `dispatch_abi.h:719-723,772-774,791-865` (`inline_pic_*`, template builders), and `dispatch.c:320-439` (`Map`/`Set`/`Array.includes`).
4. **Scattered `unsafe`, Forgeable `Copy` Values, Aliased C Re-Entry & `panic = "abort"`.**
   `crates/ibex-vm/src/` spreads **1,254 `unsafe` lines across >40 built-in files**, with `Value(pub u64)`, `HeapPtr32::new(offset)`, `HostCap(pub u32)`, and `RootScope::get_ptr` exposing unbranded `Copy` values. `vm.rs:467,1427,1446` holds `&mut Vm` and `Box<VmState>` live across `ibex_dispatch_enter` while `slow.rs:26-30` mints aliased `&mut Vm` on re-entry. Both release profiles set `panic = "abort"` (`Cargo.toml:32`) while `ibex-vm/src` contains ~1,089 `.unwrap()` calls (`HeapPtr32::new` asserts in release).
5. **Unbounded Safe-Rust Allocations, Semi-Space Headroom, Uncharged Kernel Queues & Unmetered Loops.**
   `ibex-vm/src` has ~480 Rust-side `Vec`/`String`/temp allocation sites (`json_stringify.rs:252`, `regexp_exec.rs`, `string_ops.rs`, etc.) and 151 `format!` calls bypassing `Heap::charge_aux`; `gc.rs:104-106` reserves `nursery_end + 2 * old_space_size` (~2× `max_heap_bytes` peak during major compaction); guest-growable kernel vectors (`vm.rs:247-259`: `handles`, `microtasks`, `bound_callbacks`, `promise_settled`, `combinator_remaining`, `Heap::remembered`, `RegExpCache`) are uncharged; `fuel.rs:159` permits `nested_overdraw_cap`; and built-in loops / deep native recursion are not uniformly metered.
6. **Process-Global Statics & Ambient Sinks.**
   `host.rs:353` (`OnceLock<RwLock<...>>`), `ws_bridge.rs` / `fetch_bridge.rs` global `Mutex` maps, `aot_rt.rs:201` (`std::env::args()`), `SystemTime::now()`, and `host.rs:1014` direct console output sit outside `Vm` / `CapTable`.

---

## 3. Target Architecture: Theorems, Host Contract & Per-Phase Claims Ledger

**Verified Configuration:** The formally verified configuration is **interpreter-only (`.ibc` bytecode)** — already `ibex3`'s default shipping artifact (`LLP 0005.006`). Selective native AOT (`ibex-aot`) stays opt-in outside the formal theorem boundary (covered continuously by `--step-fuel` differential checks, UBSan, and `IBEX_GC_STRESS=1`) until a local, deterministic IR-level validator exists.

**Functional Semantics Boundary:** We **do not** mechanize the 850-page ES2024 prose spec (`Date`, `RegExp`, `Intl`, `Array.prototype.sort`). **Official Test262 (~98.76% raw ES2024 on `HEAD`, target ≥ 99%)** governs JS conformance. Formal verification targets **safety, cage containment, resource containment, and capability non-interference**.

### 3.1 Explicit Host Contract (Precondition for `T1`–`T3`)

1. **Invariant-Preserving, Bounded Callbacks:** Host `CapCallback`s registered in `CapTable` preserve host memory safety, do not unwind across FFI, and complete within host bounds or honor `vm.is_cancelled()`.
2. **Authenticated Policy Inputs:** The host enforces the `LLP 0013` approved policy digest and `exact-grants` three-gate admission (`app ∧ pkg ∧ session`).
3. **Declared Observation Channels:** All host-observable guest outputs (including `console` / `print` when installed) are mediated through `CapTable` or explicitly omitted in strict isolated mode.

### 3.2 Target Theorems (Source-Level, Offline-Reproducible — Achieved Progressively Across Phases)

| ID | Target Theorem (Attacker Boundary) | Principal & Exact Scope |
|---|---|---|
| **T1b** *(Primary Host-vs-Guest Containment)* | **In-Cage-Attacker Sandbox Containment:** Even assuming **arbitrary attacker-controlled bytes inside the guest cage** (i.e., even if the moving GC or a built-in has an unproved integrity bug), no `unsafe` Rust or C operation reads/writes host memory outside the cage or invokes host authority beyond the VM's own grants. Requires: (1) every cage-relative address masked to power-of-two cage size (mobile, if within Hermes budget) OR backed by a 4 GiB cage + **≥ 40 GiB unmapped guard** (64-bit servers, covering `u32 + 8 * u32` = 36 GiB scaled indexing), (2) **External Pointer Table (EPT)** storing both `ptr` and `byte_len` outside the cage (no raw `data_ptr` in cage cells; cage-resident offsets/lengths clamped to table length), and (3) **bounds checks on every out-of-cage host table indexed from cage integers** (`vm->funcs[_fn_id]`, `shapes`, `atoms`, `mod_strings`, `externals`, `CapTable`). | **VM / Cage principal.** Holds independently of GC or built-in proofs! *(Mobile caveat: if power-of-two masking fails Phase 0 benchmarks on iOS, mobile claims only EPT + host-table bounds checks, NOT full `T1b` offset containment.)* |
| **T1a** *(Full In-Cage Integrity)* | **Kernel Memory Safety & Panic Policy (Source-Level):** For any arbitrary `ibc: &[u8]` and `ibs: &[u8]`, the verified Rust kernel + sound safe-API boundary never triggers UB, dangling-pointer deref, or tag confusion across moving GC. **Explicit Panic Policy:** (a) Default mobile/Exact3 (`panic = "abort"`): **zero memory corruption prior to abort** (internal panic is a fail-closed availability outcome, not UB); (b) Optional hardened server profile (`unwind-ffi`, `panic = "unwind"` + `catch_unwind` at every `extern "C"` / VM entry + lint-banned `.unwrap()` in `ibex-builtins`): guest faults poison the VM and return `VmError::InternalFault` without terminating the host process. | **Full heap integrity** (prerequisite for intra-realm package isolation). Requires Phase 2. |
| **T2** | **Resource Containment (Split: Memory Structural, Time Metered):** (a) **Memory (structural):** Under the Host Contract, total VM live bytes (cage + external buffers + `HostArena` + `AtomTable` + `SymbolTable` + **guest-growable kernel vectors** + **built-in `VmScratch` allocations**) never exceed `max_heap_bytes`, with semi-space GC compaction headroom explicitly budgeted (either inside `max_heap_bytes` or declared as bounded `≤ 2×` peak RSS in `VmConfig`); OOM poisons the VM irreversibly (uncatchable by guest `try/catch`/`finally`). (b) **Time & Stack (metered/tested):** Native Rust recursion is bounded by `max_rust_depth`; bytecode execution halts within `fuel + nested_overdraw_cap`, and built-in loops check fuel/deadlines (enforced by metered helpers, lint, and fuzzing — explicitly not a `#![no_std]` compiler theorem). | Memory cap structural once `VmScratch` + kernel-vector charging land; time/loops enforced empirically + via metered helpers. |
| **T3** | **Capability Non-Interference & VM-State Turn Isolation:** Under the Host Contract, guest execution can induce external host effects *only* through a live, non-revoked `CapTable` entry; no arbitrary `.ibc` can invoke privileged `BuiltinId`s or forge a `HostCap`; frozen/immutable-proto cells cannot be mutated through the kernel's sole mutator; and `Vm::reset_from_template` restores **all VM-owned state** (so under equivalent host inputs, Turn $N+1$ is independent of Turn $N$, modulo declared hardware side channels). | **Phases 0–1: VM / Cage principal** (mutually distrusting principals run in separate VMs via ~33 µs `RealmTemplate` resets). **Phase 2+: Intra-realm per-package `T3`** (explicitly requires `T1a` heap integrity because `NativeFnCell.bound_cap` lives in-cage). |
| **T5** | **Bytecode-Verified Capability Ceiling + Narrowed Package-Policy Gate:** (1) `ibex-bc::verify_function` enforces the non-privileged `CallBuiltin` allowlist and validates static `ResolveHostCap(dst, manifest_idx)` against `CapManifest` (**arbitrary `.ibc` cannot exceed the artifact's declared capability ceiling — zero trust in `ibex-compile`**). (2) Build-time `T5(2)` verifies the extracted pure `PackagePolicy` state machine (invoked by `crates/ibex-compile/src/resolver.rs`, not `resolver_graph.rs`) enforcing `allowed_imports`, relative-path package confinement, and per-`PackageId` non-aliasing. *(Honest boundary: intra-bundle package attribution still trusts `ibex-compile` unless bytecode later adds authenticated per-package principals.)* | `T5(1)` runtime-enforced in `ibex-bc`; `T5(2)` build-time policy core verified in Verus. |

### 3.3 Per-Phase Claims Ledger (Anti-Overclaiming Rule)

No release or documentation may claim a theorem before its phase completes:

| Phase | Binding? | Exact Delivered Claims & Verified Components | Still Unproved / Assumed |
|---|---|---|---|
| **Phase 0** (2026-12) | **Yes (Executable)** | Live `CallBuiltin` escape closed; `vm->funcs[_fn_id]` + all cage-indexed host tables bounds-checked; EPT removes raw `data_ptr` from cage (incl. `ibex-seam`); `ibex-web-core`/host statics moved onto `Vm` + exhaustive `Vm` reset; kernel vectors charged; `T1b` server guard-cage + ASan cage-corruption fuzzer; **1-week Verus spike** + **3-file `Local<'a>`/`VmScratch` pilot** data. | `dispatch*.c`, GC, built-ins unproved; full `T1a`/`T2`/`T3` NOT yet claimed. |
| **Phase 1** (2026-12) | **Yes (Executable, gated on Phase 0 Verus spike)** | **Offline Verus proofs on `HEAD`** for `ibex-value` (ints + bit-vector SMT `f64`), `ibex-bc` (Passes 1–4 + `CallBuiltin` allowlist + `ResolveHostCap`), `CapTableCore`, `PackagePolicy` (`T5(2)`), and EPT lookup bounds (`T1b` out-of-cage core); Lean 4 `IbexFormal` wired into `scripts/verify-async.sh`; `TCB.md` + `VERIFICATION.json` + OSS-Fuzz live. **VM-granularity `T1b` (server) + verified out-of-cage capability/verifier core.** | Moving GC (`ibex-heap`), `dispatch*.c` bodies, built-in memory/time bounds, intra-realm per-package `T3`. |
| **Phase 2** (TBD) | **No (Exploratory — gated on Phase 0–1 data)** | Full `#![no_std]` + `#![forbid(unsafe_code)]` `ibex-builtins` migration + `VmScratch` budgeted allocator + lint-enforced zero statics/unwraps; Verus verification of `ibex-heap` GC & `RealmTemplate` reset; CN checks on shared `dispatch_{call,obj,arith}.inc.c` bodies. **Full `T1a`, structural memory `T2`, intra-realm `T3`.** | `rustc`, Clang/LLVM, Verus/Z3, GNU computed-goto dispatch glue, hardware side channels. |
| **Phase 3** (TBD) | **No (Exploratory)** | Optional local deterministic IR-level AOT translation validator (`T4`), `exact-grants` Verus proof (tracked in `exact3`), external third-party audit of `TCB.md` + theorem statements, optional multi-prover `1.0+` LTS audits. | Hardware ISA & microarchitectural side channels (Spectre/timing). |

---

## 4. Detailed Architecture

### 4.1 `T1b` In-Cage-Attacker Sandbox Model (Primary Host Boundary)

Making `T1b` the primary host-vs-guest boundary solves two problems at once: (1) it delivers real host containment **before** a multi-month moving-GC proof exists, and (2) it shrinks `dispatch*.c`'s host-safety obligation from an unwriteable cross-language GC invariant down to **local, syntactic checks**!

1. **Every cage-derived offset is contained:**
   - **64-bit Server/Agent (`VmConfig::hardened_va_cage`):** Reserve a 4 GiB cage followed by a **≥ 40 GiB `PROT_NONE` guard region** (covering worst-case `u32 + 16 + idx * 8u` ≈ 36 GiB scaled indexing in `dispatch_obj.inc.c:216,367,498`).
   - **iOS/Mobile (`max_heap_bytes` power-of-two cage):** Benchmark masking the final computed cage offset `base + (off & (len - 1))` at every C and Rust decode site during Phase 0. If masking fits the `≤ 1.0× Hermes` budget, mobile gets full `T1b` containment too; if not, mobile honestly declares EPT + host-table bounds checks without `T1b` offset containment.
2. **External Pointer Table (EPT) covering `ibex-seam` from day one:**
   - Remove raw `data_ptr` from `StringExternalCell`, `ArrayBufferCell`, `TypedArrayCell`, and `BigIntCell`. Each holds an `ext_id: u32` indexing a kernel-owned table `(ptr, byte_len, kind, generation)`. Every external byte access reads **both `ptr` and `byte_len` from the table** and clamps cage-resident offsets/lengths against table `byte_len`.
   - For Exact3's zero-copy Contract-row fast paths (`crates/ibex-seam/src/lib.rs:312-398` `FLAG_HOST_ARENA` strings and `direct.rs`/`views.rs`), back `FLAG_HOST_ARENA` strings with an **O(1)-reset turn-local bump table** (zero per-string GC sweep overhead) so zero-copy Contract scans stay `< 1 ms` for 4,096 rows.
   - **Phase 0 benchmark kill criterion applies directly to `T1b`** — explicitly measuring interpreted `TypedArray` loops and the 4,096-row `ibex-seam` Contract benchmark.
3. **Exhaustive out-of-cage host-table bounds checks:**
   - Audit and bounds-check *every* host table indexed by a cage-resident integer: `vm->funcs[_fn_id]` (`_fn_id < vm->num_funcs` in `dispatch.c:62-63`), `shapes`, `atoms`, `mod_strings`, `externals`, `CapTable`, and `external_native_registry`.
4. **ASan Cage-Corruption Fuzzer:** Add a dedicated fuzz harness that randomly mutates bytes inside the guest cage mid-execution under AddressSanitizer to continuously verify `T1b`.

### 4.2 Honest C↔Rust Kernel TCB & Sound Short-Borrow `Local<'a>` API (Piloted First)

1. **Realistic Kernel TCB Definition:** Every module whose heap-cell invariants C trusts without re-checking stays **inside `ibex-kernel`**: `ibex-value`, `ibex-bc`, `ibex-heap`, `dispatch*.c/h`, `vm.rs`, `slow.rs`, `snapshot.rs`, `cap_table.rs`, `realm_template.rs`, `root.rs`, `simd.rs`, plus `shape.rs`, core `object.rs`, core `array.rs`, `collection_hash.rs`, and template builders (or systematically add C-side bounds, `CellKind`, and `FLAG_FROZEN` checks across *all* `dispatch*.c` / `dispatch_abi.h` sites including `OP_GET/PUT_GLOBAL_BY_ID`, `inline_pic_*`, `Map/Set`, and `Array.includes` before moving any of them out).
2. **Sound Short-Borrow `Local<'a>` + `Handle<'scope>` API (Fixing Pass 2's Borrow-Soundness Bug):**
   - Seal `Value(u64)`, `HeapPtr32(u32)`, and `HostCap(u32)` constructors kernel-private.
   - **No fixed-brand `Copy` values surviving `&mut self`:** Tie `Local<'a>` to the **short borrow of `GcContext`** (`fn get<'a>(&'a self, h: Handle<'_>) -> Local<'a>`, `fn alloc<'a>(&'a mut self, ...) -> Local<'a>`). Because allocating/GC-capable mutators (`obj_set_slot`, `alloc_*`) take `&mut self` + `Handle<'scope>` (returning a fresh `Local<'a>`), Rust's borrow checker statically rejects holding any `Local<'a>` across any allocating call!
   - **Zero raw `&ObjectCell` borrows into the `mmap` cage** (`LLP 0005.001`): all reads/writes pass through inline kernel accessor methods enforcing `CellKind`, `FLAG_FROZEN | FLAG_IMMUTABLE_PROTO`, and the write barrier.
   - **Miri-Clean Single-Active-Context C Re-Entry:** Replace `Box<VmState>` + live `&mut Vm` across `ibex_dispatch_enter` (`vm.rs:467,1427,1446`, `slow.rs:26-30`) with `NonNull<Vm>` / `NonNull<VmState>` (`UnsafeCell`), moving a unique active-context token out of `VmState` before entering C and restoring it on return — validated under **Miri** using a Rust dispatch mock.
3. **Reordered Phase 0 Pilot with Quantitative Kill Criteria:**
   - Pilot on **3 genuine higher-level built-in files** (NOT kernel `object.rs`): **`object_es2024.rs`**, **`json.rs`**, and **`array_generic.rs`** — testing `Local<'a>`, `Handle<'scope>`, `VmScratch` budgeted allocator, and `NonNull<VmState>` re-entry.
   - **Explicit kill criteria:** Stop wholesale ~45K LOC built-in migration if (a) built-in benchmarks regress `> 5%` or *any* of the 21 workloads exceeds `1.0× Hermes`, (b) pilot files exceed `1.5×` source LOC or `2×` rooting-line density relative to baseline, or (c) Phase 0's Verus compositional safe-API spike fails to prove the exported API safe for arbitrary ordinary Rust callers.
   - **Clean fallback if killed:** Retain the **In-Cage-Attacker Sandbox Model (`T1b`) + VM-granularity `T3` (~33 µs `RealmTemplate` isolation)** + continuous Verus proofs of the out-of-cage kernel (`ibex-value`, `ibex-bc`, `CapTable`, EPT, `PackagePolicy`) + OSS-Fuzz — delivering strong Host-vs-Guest containment with zero 45K-LOC built-in rewrite!

### 4.3 Structural Crate-Graph Hardening for `T2` & `T3`

- **Crate isolation (`ibex-builtins`):** `#![no_std]` + `#![forbid(unsafe_code)]`, depending only on `core` + `ibex-kernel`. Because `#![no_std]` alone still permits `core::sync::atomic` statics, `.unwrap()` panics, infinite loops, and deep recursion:
  - Enforce **zero `static` items** and **banned `.unwrap()`/`.expect()`** in `ibex-builtins` via the existing `lint` check (`clippy` — zero 6th blocking check!).
  - Route built-in temporary buffers (`Vec`, `String`, `format!`, `RegExp`, `JSON.stringify`) through `VmScratch` / fallible `VmVec` backed by `Heap::charge_aux`; replace `std` `HashMap` / `f64` transcendentals with `no_std`-compatible kernel/core helpers.
  - Charge **all guest-growable kernel vectors** (`vm.rs:247-259`: `handles`, `microtasks`, `bound_callbacks`, `promise_settled`, `combinator_remaining`, `Heap::remembered`, `RegExpCache`) via `Heap::charge_aux`, and align `gc.rs:104-106`'s semi-space geometry with `T2`'s documented memory bound.
  - Move `ibex-web-core` bridges (`ws_bridge.rs`, `fetch_bridge.rs`) and `host.rs`'s external-native registry onto `Vm`, route console output through `CapTable`, and write `reset_from_template` as an **exhaustive struct destructure of `Vm`**.

### 4.4 Offline-Reproducible Toolchain, Phase 0 Verus Spike & Honest `TCB.md`

1. **1-Week Phase 0 Verus Feasibility Spike (Gating Phase 1):**
   Before committing Phase 1 to Verus — and before amending Active foundation `LLP 0002` — run a time-boxed 1-week spike proving:
   - Verus compiles cleanly against this workspace's `rust-toolchain.toml` / `edition = "2024"` with all `vstd`/macro annotations gated behind `#[cfg(verus_keep_ghost)]` so the shipping core runtime retains **zero third-party dependencies**.
   - Verus proves: (a) `ibex-value` integer bit-level properties (paired with **bit-vector SMT checking** via Kani/CBMC/Z3 for IEEE-754 `f64::to_bits` / `-0.0` / `try_from_f64_smi` rather than hollow `external_body` axioms), (b) Pass 1 + Pass 4 core of `crates/ibex-bc/src/verify.rs`, (c) extracted pure `CapTableCore` (decoupled from `Box<dyn FnMut>`), and (d) **one representative compositional allocation/rooting/re-entry proof** establishing that every exported safe-API precondition follows from ordinary Rust types or runtime checks.
   - **Kill / pivot criterion:** If Verus's pinned `rustc` or `vstd` fights `edition = "2024"` or cannot verify `verify.rs` / `CapTableCore` cleanly within 1 week, pivot Phase 1 to Lean 4 (pure extracted cores for `ibex-value`, `ibex-bc`, `CapTableCore`, `PackagePolicy`) + Kani bit-vector model checking for `unsafe` kernel slices.
   - **Foundation Alignment:** Upon passing the spike, amend Active foundation `LLP 0002` in the same PR so `llp/foundation/` and `LLP 0015` never contradict each other.
2. **Bridging the Rust↔C & Spec↔Spec Seam:**
   - Keep GNU computed-goto `dispatch.c` untouched for `≤ 1.0× Hermes`, and **explicitly list all of `dispatch*.c`** (not just `goto *jt[*ip]`) as a named assumption in `TCB.md` until proved.
   - Generate shared layout/well-formedness predicates for Verus and Lean 4 from `LLP 0005.002`'s single-source ISA table.
   - Make the kernel heap-well-formedness predicate **executable** and assert it at every C→Rust transition in `IBEX_GC_STRESS=1` and fuzz builds.
   - Wire `cd formal && lake build` + `lean_differential` into `scripts/verify-async.sh` immediately so `formal/IbexFormal/` (`Verifier`, `Gc`, `CapSec`, `ShapePic`, `CoreIsa`) runs continuously as the independent executable ISA oracle.
3. **Non-Blocking Release Policy & Complete `TCB.md` (`rules/RULES.md` Compliant):**
   - Zero 6th blocking check; zero >60s local loop. Proofs run async per commit with breaking-commit attribution.
   - Every tagged release ships **`VERIFICATION.json` + `TCB.md` + `./scripts/verify-proofs.sh`** reporting exact Git SHA, binary SHA-256s, which per-phase theorems checked green offline on `HEAD`, and which remain stale/unproved.
   - **`TCB.md` explicitly lists every remaining assumption:** `rustc`, Clang/LLVM, **Verus + Z3**, `core`, **all unproved `dispatch*.c` bodies + computed-goto glue**, OS `mmap`/`mprotect`, CPU ISA faithfulness, host `CapCallback`s, and **hardware microarchitectural side channels (Spectre/Meltdown/timing — mutually adversarial multi-tenant secrets in one address space MUST still pair `ibex3` with OS process isolation)**.

---

## 5. Governance & Performance Budget (`rules/RULES.md` + `rules/NOT-DOING.md`)

- **Exact3 Mobile First:** `ibex3`'s primary product bar remains `≤ 1.0× Hermes` on devices with zero-copy Contract/Rust sharing (`rules/NOT-DOING.md`). `dispatch.c` and `simd.rs` remain C/`unsafe` where benchmarks require them.
- **Performance Budget (Phase 0):**
  - Hot `dispatch.c` workloads: **≤ 2% noise ceiling** (zero regression).
  - Built-in-heavy workloads (`j3-json-1m`, `j6-marked`), interpreted `TypedArray` loops, and 4,096-row `ibex-seam` Contract scans (`< 1 ms`): **≤ 5% bounded budget** with measured justification, AND **every one of the 21 pinned workloads strictly `≤ 1.0× Hermes`**. Any intentional ≤ 5% slow-path trade is recorded explicitly alongside its benchmark receipt per `rules/RULES.md`.
- **Cross-Repo Boundary:** `exact-grants` lives in `expo/exact3`; verifying `exact-grants` is tracked as a separate `exact3` milestone, not a Phase 1 deliverable inside `ibex3`.

---

## 6. Phased Execution Plan

### Phase 0 — Live Security Fixes, `T1b` Containment, Verus Spike & 3-File Pilot (2026-12, Implementer: Charlie Cheever / Antigravity)
1. **Close live `.ibc` & cage-index escapes:** Enforce non-privileged `CallBuiltin` allowlist in `verify.rs` + `ibex_slow_call_builtin`; add static `ResolveHostCap(dst, manifest_idx)` (or verify fail-closed runtime manifest check); bounds-check `vm->funcs[_fn_id]` (`dispatch.c:62-63`) and every cage-indexed host table (`shapes`, `atoms`, `mod_strings`, `externals`, `CapTable`); add C PIC bounds checks across `dispatch_obj.inc.c`, `dispatch_arith.inc.c`, `dispatch_abi.h`.
2. **`T1b` Cage Containment + Benchmark Gate:** Implement EPT (removing raw `data_ptr` from all 4 cell types + turn-local bump table for `ibex-seam` `FLAG_HOST_ARENA` strings), optional 64-bit server 4 GiB + ≥ 40 GiB guard cage, mobile power-of-two offset-masking benchmark test, and ASan cage-corruption fuzzer.
3. **State Hygiene & Kernel Accounting:** Move `ibex-web-core` bridges + `host.rs` external-native registry onto `Vm`; route console sink via `CapTable`; rewrite `reset_from_template` as an exhaustive destructure of `Vm`; charge guest-growable kernel vectors (`vm.rs:247-259`, `Heap::remembered`, `RegExpCache`) via `Heap::charge_aux` and document/fix `gc.rs:104-106` semi-space headroom.
4. **1-Week Verus Feasibility Spike:** Prove `ibex-value` ints (+ bit-vector SMT `f64`), `verify.rs` Pass 1 + Pass 4 core, `CapTableCore`, and one compositional safe-API allocation/rooting/re-entry path under `#[cfg(verus_keep_ghost)]`; decide Verus vs. Lean+Kani pivot; amend `LLP 0002` upon passing.
5. **3-File Safe-API & `NonNull<VmState>` Pilot:** Implement Miri-validated `NonNull<VmState>` C re-entry + short-borrow `Local<'a>` / `Handle<'scope>` / `VmScratch` on **`object_es2024.rs`**, **`json.rs`**, and **`array_generic.rs`**; measure benchmark, LOC, and `unwind-ffi` binary-size impact against the quantitative kill criteria in `§4.2`.

### Phase 1 — Continuous Offline Verification of Out-of-Cage Kernel & Verifier (2026-12, gated on Phase 0 Spike)
1. Wire `cd formal && lake build` + `lean_differential` + executable C→Rust heap-well-formedness assertions into `scripts/verify-async.sh`.
2. Ship continuous offline Verus proofs (or Lean+Kani fallback) for `ibex-value`, `ibex-bc` (Passes 1–4 + `CallBuiltin` allowlist + `ResolveHostCap`), `CapTableCore`, EPT lookup bounds, and `PackagePolicy` (`crates/ibex-compile/src/resolver.rs`).
3. Ship `TCB.md`, `VERIFICATION.json`, `./scripts/verify-proofs.sh`, and OSS-Fuzz / `cargo-fuzz` harnesses.
4. **Data gate before Phase 2:** Measure proof-repair overhead (minutes per kernel PR over 2 weeks) and decide whether to proceed with Phase 2 or stop at the Phase 0–1 `T1b` + VM-granularity isolation tier.

### Phases 2–3 — Exploratory Roadmap (Non-Binding Until Phases 0–1 Return Data)
- **Phase 2:** Complete `#![no_std]` + `#![forbid(unsafe_code)]` `ibex-builtins` migration + `VmScratch` + lint-enforced zero statics/unwraps; verify `ibex-heap` GC & `RealmTemplate` reset; CN verification on portable `dispatch_{call,obj,arith}.inc.c` bodies; unlock full `T1a`, structural memory `T2`, and intra-realm per-package `T3`.
- **Phase 3:** Optional local deterministic IR-level AOT validator (`T4`), `exact-grants` proof in `exact3`, independent third-party audit of `TCB.md` + theorem statements, and optional multi-prover `1.0+` LTS audits.

---

## 7. Measured Phase 0–1 Receipts & Phase 2 Data Gate (2026-12-05)

All binding Phase 0 and Phase 1 deliverables are implemented, machine-checked offline, and benchmarked with zero third-party dependencies added to the core runtime (`ibex-value`, `ibex-bc`, `ibex-heap`, default `ibex-vm`):

### 7.1 Security, Containment & State Hygiene Landed
- **Live `.ibc` & C/AOT escapes closed:** Single-source 30-ID `(bid, argc)` `ibex_bc::is_allowed_call_builtin(bid, argc)` enforced in `verify.rs`, `slow.rs::ibex_slow_call_builtin`, Lean 4 (`Verifier.lean`, explicitly covering IDs `0,1,2,7,160,333,459,555,566` for all `argc`), and Verus (`verifier_proofs.rs`); Pass-4 `PutOwnBySlot` tightened to fresh `NewObject*` only AND `ibex_slow_put_own_slot` rejects frozen/non-extensible/non-Object cells (verified by crafted `.ibc` `NewObject -> PutById -> CallBuiltin(ObjectFreeze) -> PutOwnBySlot` test); C & AOT bounds and `FLAG_FROZEN` guards across `dispatch.c` (`vm->funcs[_fn_id]`), `dispatch_native.c`, `dispatch_coll.c` (`Map`/`Set`), `dispatch_obj.inc.c`, `dispatch_arith.inc.c`, `dispatch_abi.h`, `ibex-aot/src/{emit.rs,emit_ic.rs,loop_opt.rs}`.
- **`T1b` Cage Containment:** Kernel-owned External Pointer Table (`crates/ibex-heap/src/ept.rs`) removes raw `data_ptr` from all 4 cell types (`StringExternalCell`, `ArrayBufferCell`, `TypedArrayCell`, `BigIntCell`), encodes non-zero 8-bit generation tags into GC-managed handles (rejecting recycled-slot ABA), invalidates host-borrowed arena EPT entries immediately on every minor/major GC, clamps ALL 9 C string fast paths + concat + `GetByVal` + Rust `string_parts` against EPT bounds via `str_raw_view` (preventing corrupted `header.extra` out-of-cage reads), and enforces `ta.ept_handle == ab.ept_handle`; `VmConfig::hardened_va_cage` reserves 44 GiB (`4 GiB` cage + `40 GiB` `PROT_NONE` guard covering 36 GiB scaled indexing) and fails closed on non-64-bit / non-Unix platforms.
- **State hygiene & O(1) `T2` kernel accounting:** Removed remaining mutable statics in `ibex-web-core` (`compression.rs`, `subtle_crypto.rs`); routed `BuiltinId::Print` uniformly via `HostEnv::console` + added `HostEnv::sandboxed(...)` / `HostConsole::silent()`; rewrote `reset_from_template_inner` as a compile-time-checked exhaustive destructure of `Vm` and `VmRoots`; charged `handles`, `microtasks`, `bound_callbacks` (with O(1) running `bound_preset_bytes`), `promise_settled`, `combinator_remaining`, `Heap::remembered`, `RegExpCache` (with O(1) running `tracked_bytes`), and `ExternalPointerTable` (`capacity_bytes`) via `Heap::charge_aux` (`crates/ibex-vm/src/aux_budget.rs`) with pre-growth checks and zero hot-path loops.
- **Miri-validated C re-entry & 3-file `Local<'a>`/`VmScratch` pilot:** Replaced `Box<VmState>` with `StateBox(NonNull<VmState>)` + `NonNull<Vm>` single-active-context C re-entry unified across all 3 C/AOT entry points (`enter_closure_in`, `resume_with_fuel`, `ibex_aot_dispatch_interpreted`) via `Vm::enter_c_dispatch`/`enter_aot_fn` and validated on the re-entry harness under **both Miri Stacked Borrows and Miri Tree Borrows (`-Zmiri-tree-borrows`)**; added short-borrow `Local<'a>` and `Drop`-checked `T2`-budgeted `VmScratch` (`crates/ibex-vm/src/root.rs`), piloted on `object_es2024.rs`, `json.rs`, and `array_generic.rs` (aggregate pilot delta **`1.01×` baseline LOC**, well under `1.5×` kill criterion); added executable `Vm::assert_heap_wf()` asserted on every C→Rust slow-path transition under `IBEX_GC_STRESS=1` (`test262-core` 107/107, `real-libs` 5/5).

### 7.2 Machine-Checked Offline Proof Ledger (`./scripts/verify-proofs.sh`)
- **Verus (`0.2026.11.29`, Rust `1.100.0`):** **120 verified obligations, 0 errors**, 0 cheats (`assume`/`admit`/`assume_specification`/`external_body`/`external`/`truncate`) across 6 modules (`value_proofs`, `ept_proofs` with generation-checked handles & borrowed-arena GC invalidation, `cap_table_proofs` matching extracted `CapTableCore`, `package_policy_proofs`, `verifier_proofs`, `safe_api_rooting_proofs`).
- **Z3 `QF_FPBV` (`4.16.0`):** **5/5 `unsat`** (`formal/z3/ieee754_value.smt2`) discharging exact IEEE-754 `Float64` bit-level `Value::from_f64`, canonical NaN, `-0.0` preservation, and 29-bit `Smi` round-trip with zero axioms.
- **Lean 4 (`v4.34.1`):** 13 jobs, **20 audited headline theorems** (`formal/CheckAxioms.lean`), **0 `sorryAx`**, 0 user-declared axioms, 0 unexpected axioms (strictly allowlisting kernel axioms + per-theorem `bv_decide` LRAT witnesses), plus `lean_differential` executable parity tests.
- **Fuzzing, Sanitizers & Proof-Gate Self-Test:** `TCB.md`, `VERIFICATION.json`, `./scripts/verify-proofs.sh`, `./scripts/verify-proofs.test.sh` (planted-cheat self-test), `scripts/verify-async.sh` integration, Apple Clang C ASan+UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all`) and Rust Nightly LLVM ASan (`-Z sanitizer=address`) cage-corruption verification, and `crates/ibex-vm/tests/llp0015_fuzz.rs`.

### 7.3 Performance Receipts (Release, Apple Silicon arm64)
- **`ibex-seam` 4,096 six-field rows zero-copy (`RowWriter + RecordView`, with generation-checked EPT & GC-invalidated borrowed arena handles):** `Contract->JS = 0.065 ms`, `JS->Rust = 0.060 ms`, **`total = 0.125 ms`** (`8.0×` faster than `< 1.0 ms` ceiling; `8.14×` over `ContractValue`).
- **21-workload `ibex3` suite (`bench/run.mjs --engines ibex3`, `2.03 MiB` binary):** `j7-u8-16m = 73.95 ms` (vs. arm64 baseline `76.874 ms`, `-3.8%`, `10.9×` faster than Hermes `803 ms`), `m-loop = 4.68 ms` (vs. baseline `4.851 ms`, `-3.5%`), `boot-empty = 4.12 ms` (`3.7 MiB` RSS), `j3-json-1m = 1.36 ms`, `j4-schema = 2.57 ms`, `j5-gen = 0.42 ms`, `j6-marked = 1.21 ms`. Zero regressions across hot `dispatch*.c` and EPT slow paths; all workloads stay strictly `≤ 1.0× Hermes`.

### 7.4 Phase 2 Go/No-Go Data Gate
- **Verus spike & 3-file pilot passed all quantitative gates** (zero runtime dependencies, `1.01×` pilot LOC vs. `1.5×` ceiling, zero performance regression, Miri Stacked + Tree Borrows clean).
- **Decision:** Keep **Phases 0–1 (`T1b` server containment + VM-granularity `T3` + offline Verus/Z3/Lean out-of-cage kernel proofs)** as the active shipped assurance tier now. Hold Phase 2 (`#![no_std]` 45K-LOC built-ins rewrite, moving-GC Verus proof, CN on `dispatch*.c`) as a separate gated future decision once 2 weeks of real proof-maintenance velocity on kernel PRs is observed.
