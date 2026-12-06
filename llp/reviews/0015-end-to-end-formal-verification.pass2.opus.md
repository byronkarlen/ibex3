# Panel Review — LLP 0015 (Pass 2, opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 2)

---

# LLP 0015 Pass 2 review: four fundamental issues

The revision fixes most of what Pass 1 objected to. One structural problem is left. The RFC treats the External Pointer Table as the whole host-containment story, but the code doesn't support that. Each of the four issues below follows from it.

## 1. `T1b` does not hold on mobile, and the Table is not the only escape route

**The issue.** The RFC's "Payoff" paragraph in §4.2 says any single cage bug can corrupt only the guest's own heap. On `HEAD` there are two other ways out of the cage besides raw `data_ptr`:

- **Unmasked 32-bit offsets.** `Cage::reserve` sizes the cage to `max_heap_bytes` (`crates/ibex-heap/src/cage.rs:17-22`). Every pointer is decoded as `cage_base + u32` with no mask. `ptr_to_raw` checks the range only under `debug_assertions` or GC stress (`crates/ibex-heap/src/gc.rs:238-246`). C does the same thing in the hot paths: `cage + ov_off + 16 + e->slot*4` and `cage + e->aux_u32` (`dispatch_obj.inc.c:76-84`), and `cage + (uint32_t)callee_v` (`dispatch.c:58`). With a 64 MiB iOS cage, one corrupted in-cage offset can reach up to 4 GiB past the reservation, into host memory.
- **Host tables indexed by values read from the cage.** `vm->funcs[_fn_id]` takes `_fn_id` from the high 32 bits of a closure cell's header in the cage, with no bounds check (`dispatch.c:62-63`). `FuncExecMeta` contains `code` and an `aot_fn` function pointer. A corrupted closure header can therefore send the interpreter to forged bytecode or a forged function pointer. The Table doesn't help here.

**Why it's fundamental.** `T1b` is meant to be the defense that holds while the moving GC and 45K lines of built-ins are still unproven. As drawn, it only holds in the optional server mode. Mobile, the primary target in `RULES.md`, gets no containment.

**What I'd do instead.** Make the sandbox invariant the main theorem, stated as: no address is formed from cage bytes except through a masked cage offset or a bounds-checked out-of-cage table.
- On mobile, use a power-of-two cage and mask the final computed offset at every decode site, in both C and Rust.
- List every out-of-cage table that can be indexed from cage data (`funcs`, the External Pointer Table, `mod_strings`, the shape and atom tables, `CapTable`, and so on) and bounds-check each one.
- Benchmark the extra AND in `dispatch.c` as the real Phase 0 performance gate.
- If the mask doesn't fit the Hermes budget, say plainly that mobile has no `T1b`.

## 2. Per-package isolation lives inside the cage, so `T3`/`T5` depend on work deferred to Phase 2

**The issue.** `T1b` concedes that in-cage corruption can happen and says it is contained to "the guest's own heap." But under LLP 0013 the guest heap belongs to several principals:
- Packages share one realm and get per-package capabilities through `HostCapResolve(pkg_id, …)`.
- A capability is a `NativeFnCell` in the cage. Its generation is stored as a 16-bit tag in `header.aux` (`cap_table.rs:92-96`), or as a `#capId` private field.

Any GC, rooting, or built-in bug that corrupts the cage lets package A forge or read package B's capability. `CapTable` generation checks don't stop this, because B's capability is live and valid.

**Why it's fundamental.** `T3`'s claim that nothing can forge a `HostCap`, and `T5(2)`'s per-package non-aliasing, both need full in-cage heap integrity. That means the GC, every built-in's rooting, and the C opcode bodies, all of which are in the non-binding Phase 2. So Phases 0–1 can prove nothing about the headline agent-sandbox property.

**What I'd do instead.** For Phases 0–1, state `T3` with the VM/cage as the principal: mutually distrusting principals get separate VMs, which the ~33 µs `RealmTemplate` reset makes affordable. Mark isolation between packages in one realm as dependent on heap integrity (fuzzed, not proven), and make heap integrity the explicit gate for any package-level claim.

## 3. The Verus–C boundary has no written contract

**The issue.** C changes the heap's invariants directly:
- It bump-allocates in the nursery (`dispatch_call.inc.c:50-52`).
- It writes slots and inline-cache (PIC) entries.
- It caches `cage`, `regs` and `fp` across slow calls.

Verus's ghost permissions can't pass through C. A Verus proof of `ibex-heap` therefore reduces to "safe if `dispatch.c` preserves invariant I", and I is never written down anywhere C is checked against. CN on the portable switch build is optional and in Phase 2.

Separately, "without forcing rewrites" is optimistic. Verus doesn't check existing `ptr_to_raw(p) as *mut XCell` code as written. That code has to be rewritten inside `verus!{}` using `vstd` raw-pointer permission tokens, which is a kernel rewrite comparable to the Aeneas cost the RFC was trying to avoid.

**What I'd do instead.** If issue 1 is adopted, C's obligations shrink to local, syntactic ones:
- every cage access is masked;
- every host-table index is bounds-checked;
- register and frame indexes come from verified bytecode.

These can be checked with simple CN specs, or even a lint over the shared opcode bodies. Verus then only needs to cover the out-of-cage kernel: the `.ibc` verifier, `CapTable`, the External Pointer Table, `exact-grants`, and fuel and budget accounting. Full heap-invariant proofs become optional integrity work.

## 4. The `Local<'gc>` pilot targets a property the sandbox gives more cheaply

**The issue.** The design mixes up two mechanisms.
- An invariant (generative) lifetime brand alone doesn't stop a `Local` from being held across a call that can trigger GC, because the brand stays the same for the whole context.
- Only a shared borrow of the scope, with allocating calls taking `&mut`, stops that. That is the Nova and gc-arena approach. It is very viral: every value that must survive an allocation has to be rooted.

Nova can live with its safe `unbind` escape hatch because its heap is index-based and bounds-checked, so a stale handle is a logic bug, not undefined behaviour.

**Why it's fundamental.** §4.1 already requires kernel accessors to validate `CellKind`. If they also mask the offset and check size, a stale `Local` becomes a guest-integrity bug, not host memory unsafety. The 45K-line migration then stops being needed for host safety (`T1a`). It only matters for heap integrity, which is issue 2.

**What I'd do instead.** Run the pilot in this order:
1. Validating accessors plus the sandbox mask everywhere.
2. Measure the integrity bugs that remain under `IBEX_GC_STRESS` fuzzing.
3. Adopt the branded API only if isolation between packages in one realm is a goal.

The kill criterion should test whether the branded API is needed, not only whether it fits the performance budget.

## Also: the verified configuration isn't the one that ships

The first line of `RULES.md` makes zero-copy Rust and Contract data sharing the product. `ibex-seam` writes through raw `data_ptr` (`direct.rs:143-185`, `views.rs`), yet the RFC puts it outside the verified runtime. The External Pointer Table redesign should treat `ibex-seam`'s zero-copy views as in scope for `T1b` from the start. Otherwise the theorems describe a build Exact3 doesn't run.

## Verdicts on the §7 questions

| # | Question | Verdict | Confidence |
|---|---|---|---|
| 1 | Verus + Lean 4 oracle split | **Right tools, wrong seam.** Verus for the out-of-cage kernel and the `.ibc` verifier, with Lean `IbexFormal` as the differential oracle, is sound. The fatal seam is the unwritten C heap contract, not the choice of tools. Fix it by making C's obligations the local sandbox invariant (issue 3). | 0.55 that this is the right foundation as written; ~0.8 after the issue 3 change |
| 2 | `T1b` + 3-file `Local<'gc>` pilot | **No, it doesn't resolve Pass 1 cleanly.** `T1b` fails on mobile because offsets aren't masked, and it misses host-table escapes such as `funcs[fn_id]`. The pilot targets a property the sandbox should provide. | 0.8 in this "no" |
| 3 | Ready for `Accepted` | **Not yet.** Phase 0 items 1–4 (PIC re-checks, moving `data_ptr` out of the cage, bridges onto `Vm` with an exhaustive reset, `CapManifest` in `ibex-bc`) are good on their own merits and could land now as ordinary hardening. Accept 0014 once `T1b` is restated as a masked sandbox invariant over all cage-derived accesses, `T3`'s principal is fixed for Phases 0–1, and the pilot is reordered. | 0.7 |
