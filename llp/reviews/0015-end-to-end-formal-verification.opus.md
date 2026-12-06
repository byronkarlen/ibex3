# Panel Review — LLP 0015 (opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

# LLP 0015 panel review: one seat's findings

**Verdict:** The direction is right: theorems stated at the attacker boundary, no attempt to formalize the full ES2024 spec, and proofs kept off the blocking checks. The core argument doesn't hold, though. The RFC says a small proved kernel plus `#![forbid(unsafe_code)]` everywhere else gives T1–T3 on release binaries. I checked the code and found four places where that breaks; a fifth problem is a conflict with the project's own rules.

## 1. The kernel is drawn around `unsafe` lines, but safety depends on what the `unsafe` code trusts

- **Evidence:**
  - `dispatch_obj.inc.c:76–83`: two inline-cache fast paths (`PIC_OWN_OVERFLOW` and `PIC_PROTO_INLINE`) read memory at an offset built from `e->slot` with no bounds check. The only guard is a shape-ID or `proto_epoch` match.
  - Those cache entries are written by Rust in `object.rs:632–643` and `:806`, using slot numbers from `shape.rs`, which has **zero** `unsafe` lines.
  - So a logic bug in safe Rust becomes an out-of-bounds read in C.
  - The same applies to the ~40 `ibex_slow_*` callbacks that C calls in the middle of dispatch, and to the 27 `CellKind` layouts the GC traces.
- **Why it's fundamental:**
  - `forbid(unsafe_code)` only isolates code whose results the unsafe code doesn't rely on.
  - The real trusted set includes shapes, the inline-cache fill code, object layouts, strings, the snapshot validator, `simd.rs` (1,460 LOC by itself) and the slow-path ABI. That is about 20K LOC, not 7–9K.
  - Rust's type soundness is not a machine-checked theorem about rustc.
  - The split also adds a new obligation: proving the `NoGc`/`GcRef` API is sound for *any* safe caller. None of the named tools provides that. Aeneas handles safe Rust only. Verus and Aristotle prove contracts about specific functions.
- **Instead:**
  - Define the kernel as "everything whose output C or `unsafe` code uses without re-checking it."
  - Shrink that set by adding cheap re-checks where C trusts Rust. The inline-slot path already does `sl < meta>>16`; add the same one-compare check for the overflow length and the proto holder.
  - State T1 honestly: the kernel is proved; the safe layer is trusted through rustc plus fuzzing.
  - Treat the `NoGc` refactor as code hygiene, not as a proof step.

## 2. No demonstrated tool can do the Tier 2 "release-binary" proofs

- **The archived Aristotle proofs are about source code, not machine code.**
  - `ibex-value/Properties.lean` imports `Rust2Lean` and `MiniRust.SepLogic`.
  - `ibex-aot/GenU8Sum.lean` uses `C2lean` with Cerberus `ctype`, a formal model of C source.
  - "x86-64 release" means release-mode settings (overflow checks off, 64-bit pointers), not compiled code.
  - So nothing supports "eliminates rustc/Clang/LLVM miscompilation", or T4's claim about compiled native code.
- **The offline verifier isn't independent.** `formal/aristotle/README.md` says the Rust/C-to-Lean libraries are "archived externally". `lean4checker` would check the proofs against translators and semantics that are neither shipped nor checked.
- **The CompCert/CN fallback doesn't cover the shipped interpreter.** The shipped `dispatch.c` uses GNU computed goto (`goto *jt[*ip]`, `dispatch.c:19`). CompCert rejects it, so only the non-shipped `switch` build could be compiled that way.
- **The scale-up is untested.** Going from three small slices (6–9 properties each) to a moving GC, an interpreter and the FFI, on every release and on two ISAs, is a jump of orders of magnitude.
- **Instead:**
  - State the theorems at source level against named semantics (MiniRust, Cerberus C).
  - Put the translators and semantics libraries in `TCB.md` and in the proof bundle.
  - Keep the compiler trusted, backed by differential testing and UBSan.
  - Limit binary-level checking to AOT output, where per-function translation validation is realistic.

## 3. T3, and the fuel half of T2, don't follow from the kernel, and the non-goals rule out proving them

- **`forbid(unsafe_code)` doesn't stop safe Rust from using ambient authority or global state.** Today's code has:
  - `host.rs:353`: a process-wide `static REG: OnceLock<RwLock<…>>` shared by every Vm in the process. That is a cross-tenant channel.
  - `aot_rt.rs:201`: `std::env::args()`.
  - `realm_template.rs:29`: a global atomic.
  - `SystemTime::now()` in `host.rs`.
- **Turn isolation needs every piece of mutable state built-ins can reach.** `reset_from_template_inner` only rewinds atoms and shapes under conditions (`realm_template.rs:564–581`).
- **Proving T3 as stated would mean modeling the effects of all ~45K LOC of built-ins**, which §5 excludes. "Halts within fuel" likewise needs a work bound for every built-in (sort, JSON, string operations).
- **Instead, make T3 structural:**
  - Put the safe layer in `#![no_std]` + `forbid(unsafe_code)` crates.
  - Those crates depend only on `core`, `alloc` and the kernel API, and have no `static`s.
  - All state is reached through `&mut Vm`.
  - Host effects go only through one kernel-owned `CapTable` entry point.
  - These are facts about the crate graph, so the existing `lint` check can enforce them without a sixth check.
- **Then prove only kernel lemmas:**
  - `HostCap` values can't be forged.
  - Reset restores every field of `Vm`. Write it as an exhaustive destructure so that adding a field breaks the build.
- **Restate the fuel guarantee** as "fuel plus a per-built-in step bounded by heap size," enforced by lint and fuzzing rather than by a theorem.

## 4. The "4 GiB cage" doesn't exist, so nothing contains a bug that slips through

- **Evidence:**
  - `cage.rs:3–5`: the cage is sized to `max_heap_bytes` (for example 64 MiB) to stay within iOS address-space limits.
  - `gc.rs:105` computes the cage length from the nursery and old-space sizes.
  - Cells store raw native pointers inside the cage: the `data_ptr` fields at `cell.rs:223/268/280/292`.
- **Why it matters:**
  - Any corruption inside the cage can reach arbitrary process memory: a missed root, a stale cache entry, a wrong slot.
  - T1 is therefore all-or-nothing. One unproved defect anywhere in a ~20K-LOC trusted set means the host is compromised.
  - The T1 statement and the threat model in LLP 0006.005 both assume a 4 GiB cage.
- **A much simpler protection for the host boundary.** The RFC's motivating users (multi-tenant and agent hosts) run on servers, where address space is cheap, so a V8-style sandbox works:
  - On server targets, reserve 4 GiB plus a guard region covering the largest offset.
  - Move `data_ptr` into an external-pointer table outside the cage, keyed by the `ext_id` that already exists.
  - Treat every byte in the cage as attacker-controlled.
- **The host-boundary theorem becomes:** no `unsafe` or C code forms an address outside the cage from data inside it, except through a bounds-checked table.
  - That obligation covers only the `unsafe` sites.
  - It still holds if the GC or rooting has bugs.
  - It doesn't need the GC to be proved correct.
- **Full memory safety stays a goal for protections inside the guest** (frozen primordials, package isolation). It just stops being the only thing between the guest and the host.

## 5. It conflicts with the project's binding rules

- **Different product.** The bar in `RULES.md` and `NOT-DOING.md` is Exact3 running on devices. The RFC is motivated by in-process multi-tenant agent hosts replacing microVMs, which is a different product.
- **Contradicts `NOT-DOING.md`.**
  - It says "No safe-Rust-only dogma on hot paths. Use `unsafe` Rust … freely behind narrow tested boundaries."
  - Phase 0 forbids `unsafe` across JSON, string, typed-array and RegExp code.
  - LLP 0000 says "performance slightly outweighs verifiability."
- **No trade.** Nothing is taken off the doing-list in exchange.
- **No credible date.** The rules require an implementer and a date. Phases 2–4 are multi-person-year research (seL4 took roughly 20 person-years for about 9K lines of C, with no moving GC). For most of the document the date isn't credible, which makes it the speculative spec the rules forbid.
- **Instead:**
  - Cut 0014 down to what has an implementer now:
    - the redrawn kernel with re-checks (#1);
    - structural T3 (#3);
    - the containment layout (#4);
    - continuous Tier 1 proofs for `ibex-bc`, `ibex-value` and `CapTable`;
    - refreshed, pinned Aristotle audits.
  - Move Phases 2–4 to a research note with no binding status.
  - Make the `NOT-DOING.md` trade explicitly.

## Forks

| Fork | Position | Confidence |
|---|---|---|
| **1. Scope** | Safety, containment and refinement plus Test262; no ES2024 functional semantics. The real credibility gap isn't missing semantics. It's that T3 as written needs a model of built-in effects (#3). | **85** |
| **2. Architecture** | **(A)**, but only with the kernel redrawn around trusted invariants and re-checks added where C trusts Rust. `NoGc` is hygiene, not a proof step. (B) is intractable. (C) risks the Hermes bar and still leaves C trusting safe-Rust invariants. | **60** |
| **3. Toolchain** | **(A)** Lean as the single trust root, only if Aristotle's Rust/C-to-Lean translators and semantics libraries are pinned and shipped in the bundle. Otherwise **(B)**: Verus for the Rust kernel, with C covered by differential testing and UBSan. Not (C): it's a 20K-LOC rewrite. | **55** |
| **4. Release gate** | Continuous Tier 1 source proofs plus periodic pinned audits. No hard release gate tied to an external service and research-grade tooling. | **85** |
| **5. Perf budget** | Allow up to 5% on slow-path built-ins, with `dispatch.c` left untouched. LLP 0001's table shows ibex3 1.38–7.54× faster than Hermes on every workload (`j3-json-1m` 1.86×, `j6-marked` 3.87×), so 5% doesn't threaten the bar. Record it in `RULES.md` as a named trade, since a regression is otherwise "a P0 with a name on it." | **70** |
