# Panel Review — LLP 0015 (grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -p -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

I'll review the RFC against the repository, read-only, and check the load-bearing claims about the runtime, unsafe surface, and existing proofs.The safety-and-containment target is the right ceiling. The plan does not establish it. Pillar A’s borrow-checker argument is false of this VM, and the proof pipeline does not close the model-versus-binary gap it diagnoses.

## 1. The borrow checker does not see the stack that runs guest code

`dispatch.c` keeps the cage, instruction pointer, registers, and fuel in hardware registers and calls Rust through `unsafe extern "C"` entry points. Each one mints a fresh `&mut Vm` with an unbounded lifetime:

```25:29:crates/ibex-vm/src/slow.rs
unsafe fn vm_from_state<'a>(state: *mut VmState) -> &'a mut Vm {
    let vm = unsafe { &mut *((*state).vm_ptr as *mut Vm) };
    vm.heap.nursery_ptr = vm.state.nursery_ptr;
    vm
}
```

Those entries re-enter the interpreter. `ibex_aot_dispatch_interpreted` holds that `&mut Vm` and calls `ibex_dispatch_enter` on the same `VmState`; the inner slow path calls `vm_from_state` again. `RootScope::vm()` does the same from Rust (`slow.rs` calls `scope.vm().call_value(...)`). Two live `&mut Vm` borrows alias, and an outer `GcRef` or `&ObjectCell` stays on the outer Rust frame while the inner call allocates and moves objects. Rust will not reject that. The two borrows were created from raw pointers in two unsafe shims, with a C frame between them.

`GcRef<'gc, ObjectCell>` / `GcMut` also brings back the `cell_ref` views that LLP 0005.001 removed. The cage is one `mmap` sized to `max_heap_bytes` (`crates/ibex-heap/src/cage.rs`), also written by C. Real `&T` / `&mut T` into that mapping are not made safe by a lifetime brand. `string_parts` already returns `&[u8]` into the cage; generalizing that pattern is a new undefined-behavior source sitting inside the supposed safe API.

**Instead:** keep `dispatch.c`. Make the safe layer a branded index plus a root handle, and dereference only inside the kernel. Make re-entry a kernel operation whose type ends the outer context (a closure or an explicit re-entry token) so an outer frame cannot retain a cell view or a live `&mut Vm` across `ibex_dispatch_enter`. One active mutable context, including across the C shim.

## 2. `#![forbid(unsafe_code)]` does not yield T1–T3

Rust’s soundness theorem says safe code does not introduce undefined behavior if every unsafe abstraction it uses is sound and the FFI boundary is not violated. That is not what these theorems say.

- **T1.** Safe builtins panic (`unwrap`, bounds checks, allocation failure). The C ABI is `extern "C"`, not `C-unwind`, and the production entries do not `catch_unwind`. A panic through `dispatch.c` is undefined behavior. Tier 2 proving the microkernel binary does not stop that.
- **T2.** `max_heap_bytes` and `charge_aux` cover the cage, external buffers, `HostArena`, atoms, and symbols. Builtins also allocate with `String` and `Vec` on the global allocator (`json.rs`, `heap_string_to_rust`). Safe Rust is allowed to do that. Those bytes are outside the accounting the kernel proof would cover, so a guest can still exhaust process memory. T1’s “4 GiB cage” is also the wrong bound: the mapping is `max_heap_bytes` on purpose, to avoid a 4 GiB reservation.
- **T3.** Freeze bits, prototype flags, and `CapCallback` (`Box<dyn FnMut(&mut Vm, ...)>` in `cap_table.rs`) are ordinary safe operations. `FLAG_FROZEN` is set from `object.rs` and `descriptor.rs` today. Memory safety does not stop a safe builtin from clearing a freeze bit or invoking a callback. Same-crate visibility means `forbid(unsafe_code)` does not hide a privileged mutator.

The “~8K LOC plus theorem statements” audit is the trusted computing base for memory safety of a sound API, not for T2 or T3 as written. Charon → Aeneas will not turn the remaining ~45K LOC into those theorems. This VM is cyclic, re-entrant, and full of `dyn FnMut` callbacks. Aeneas’s successes are pure, non-re-entrant Rust. LLP 0002 already limited extraction to value encoding, the verifier, and shape/IC logic.

**Instead:** state T2 and T3 as properties of a kernel API that builtins cannot bypass. One mutator, which applies the write barrier and rejects frozen and immutable-proto writes. Capability minting and invocation only on kernel functions that the builtin crate cannot call. Every guest-induced allocation, including temporaries, goes through `charge_aux` (a crate-local allocator, or no global `Vec`/`String` in that crate). Builtin loops run only through a kernel iterator that charges fuel. Then the 45K LOC is outside the theorem because a violation is not expressible, which is the property worth proving. Test262 and fuzzing stay on builtin semantics.

## 3. The two proof stacks do not close the gap in Section 2

`formal/IbexFormal/` is a hand-written model, checked with `0 sorry`, and tied to the binary by differential testing. The Aristotle archive is three point audits at `4aad5cc`: value tagging (6/7 proved, one real counterexample), the bytecode verifier, and three concrete AOT loops. `formal/aristotle/ibex-aot/SUMMARY.md` says general proofs over the emitter remain open. Those results do not scale, as a workflow, to a Cheney collector, `dispatch.c`, realm reset, and a per-function certificate for every later AOT compilation.

Tier 1 (source extraction) and Tier 2 (a separately authored binary spec) can both check while proving different statements. That is the drift that already invalidated `4aad5cc`. `lean4checker` checks a proof term. It does not check that the term is the English T1–T3, or that the lifter bound the term to the shipped ELF. Computed-goto `dispatch.c` (`IBEX_USE_CGOTO`) is also outside CompCert and typical ISO-C verifiers, so Fork 3B’s C path cannot be the shipping hot path without opening the same gap on the portable `switch` build.

**Instead:** one Lean statement of the attacker-boundary theorem. Prove it for the pure kernel (value, verifier, cap lattice, accounting, GC model) and use binary proof only where it discharges that same statement. Differential testing, `IBEX_GC_STRESS=1`, and UBSan remain the assurance for `dispatch.c` until a binary proof is against that statement. A release bundle carries a proof only when the checker accepts it for those exact binary hashes.

## 4. T4 quantifies over every emitted function; the method does not

T4 asks for a machine-checked, step-for-step refinement certificate for every native function `ibex-aot` emits, including safepoints and exact `--step-fuel` parity. The archived proofs are three fixed loops, partial correctness, under a `fuel_budget_left >= 1` precondition, on one historical compiler output. Selective AOT emits new C for user programs. An interactive binary prover per function is not a release check, and it is not a validator you can re-run offline without the prover.

**Instead:** keep the shipping AOT guarantee as the one you already run continuously: interpreter versus AOT `--step-fuel` differential checks under UBSan and GC stress (`scripts/verify-async.sh`). Treat a once-proved validator for the fixed loop-optimization patterns as a later, separate theorem. Do not make “every future emitted function” a release theorem until that validator exists.

---

## Forks

1. **Safety, containment, capability isolation, and Test262, without a mechanized ECMAScript semantics.** Confidence **0.84**. There is no credibility gap from leaving `Date`, `RegExp`, and `Array.prototype.sort` semantics to Test262. There is a gap if T3 claims builtin non-interference beyond what the kernel API enforces. State T3 as unforgeable caps, freeze and immutable-proto enforced in the only mutator, realm reset, and no ambient authority.

2. **(A)** Keep `dispatch.c`. Put builtins behind a safe API. Confidence **0.73**. The API has to be the branded-index and re-entry design above. (B) leaves the proof intractable. (C) gives up the register-pinned computed-goto kernel that the Hermes margin depends on.

3. **(A) Lean 4 as the single checker, on a much smaller workload.** Confidence **0.64**. Aeneas only for the pure crates LLP 0002 already named. Aristotle only when it discharges the same Lean statement for a kernel slice. (B)’s Z3 trust root is larger, and CompCert/CN cannot be the proof of the computed-goto binary you ship. (C) rewrites a working engine in the proof language and fights the speed constraint.

4. **Continuous Tier 1 on that pure kernel, plus hash-pinned Tier 2 audits, not a hard gate on every tag.** Confidence **0.70**. A synthesis gate, before proofs re-check automatically, will stall tags or water down the statements. Publish `ibex3-proof-bundle` only when `lean4checker` accepts it for the hashes of that release; otherwise ship with no binary-proof claim. Promote re-checking to a release gate after it is push-button.

5. **Allow up to about 5% on builtin-heavy workloads, with `dispatch.c` unchanged and the suite still at or under 1.0× Hermes.** Confidence **0.82**. The committed 21-workload geomean is **0.50×** Hermes, so the product rule in `rules/RULES.md` has margin. A 2% self-regression ceiling on `j3-json-1m` and `j6-marked` will reject the confinement refactor for noise. Stop if any workload loses the Hermes comparison or the hot dispatch path moves.
