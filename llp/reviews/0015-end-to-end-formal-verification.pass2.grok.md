# Panel Review — LLP 0015 (Pass 2, grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -p -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 2)

---

I'll review the revised RFC against the code and the Pass 1 notes, read-only, and only flag fundamental problems.The safe-API and mobile-cage claims still do not hold. Three structural gaps block acceptance.

## 1. `Local<'gc>` does not keep a moving heap sound

`Local<'gc>` is specified as a `Copy` wrapper around `Value`, branded with the same invariant `'gc` as `GcContext<'gc>`. That brand does not borrow the context. This compiles and still uses the old bits after a collecting allocation:

```rust
let a: Local<'gc> = ctx.get();
let _ = ctx.alloc(); // Cheney evacuation rewrites roots, not copies of a
use(a);
```

`&mut self` only lasts for the call. `'gc` does not change, so the copy stays typed and live. `Heap::evacuate_cell` in `crates/ibex-heap/src/gc.rs` forwards objects to new offsets. A `Copy` of a `HeapPtr32` is not a root, and this repository has already shipped that bug (`issues/closed/20261202-native-arguments-moving-gc.md`). `Handle` lookup that returns another `Local<'gc>` has the same shape: the slot is updated, the returned copy is not.

The same hole crosses C. `vm_from_state` in `crates/ibex-vm/src/slow.rs` mints a fresh unbounded `&mut Vm` on every `extern "C"` entry. An outer frame suspended inside `ibex_dispatch_enter` is invisible to that mint. A Rust lifetime cannot suspend it.

**Instead:** tie `Local<'a>` to the borrow, not to the context brand: `fn get<'a>(&'a self, ...) -> Local<'a>` and `fn alloc<'a>(&'a mut self) -> Local<'a>`. Values that must survive a safepoint go into `Handle`s and are re-read afterward. Across C, take a unique token out of `VmState` before `ibex_dispatch_enter` and put it back on return, so only one `&mut Vm` exists. Pilot that API on the three files.

## 2. `T1b` is false for the cage you actually ship

`Cage::reserve` maps `max_heap_bytes` (64 MiB by default) because a 4 GiB reservation does not fit iOS. `dispatch_obj.inc.c` then forms addresses as `cage + ov_off` and `cage + e->aux_u32`. A corrupted `u32` lands anywhere in `[cage_base, cage_base + 4 GiB)`, which is host address space, not the guest heap.

The proposed one-compare, `slot < (meta >> 16)`, does not make those loads in-bounds. On the overflow path the dangerous value is `ov_off` taken from the object. On the proto path it is `aux_u32`. Both are cage-resident, and so is the capacity the compare trusts. A consistent but wrong header still passes, so `shape.rs` and `object.rs` stay in the memory-safety trusted computing base (TCB). The 4 GiB guard cage is specified as optional and off for Exact3, which is the configuration that needs containment. The external-pointer table fixes a different hole (`data_ptr` on `StringExternalCell`, `ArrayBufferCell`, `TypedArrayCell`, and `BigIntCell`). It does not contain `cage + offset32`.

**Instead:** one decompression rule at every cage-relative site, `base + (off & (len - 1))` with `len` a power of two, or an explicit `off < cage.len` check against the kernel-owned length. That is the mobile theorem. Keep the 4 GiB reservation as a server-only backstop. Keep the external-pointer table, and take both the pointer and the length from the table entry, never from cage-resident `byte_len` or `byte_offset`.

## 3. `panic = "abort"` breaks "poison the VM, do not kill the host"

Release and `release-size` both set `panic = "abort"` in `Cargo.toml`. `T1a` says a guest fault returns `VmError` and does not abort the host. `catch_unwind` cannot turn a panic into `VmError::InternalFault` under that profile. `#![no_std]` and `#![forbid(unsafe_code)]` do not forbid panics: a safe index, `unwrap`, or `assert` in unverified built-in code aborts the process. Phase 0–1 deliberately leaves that code outside the proof. `HeapPtr32::new` already `assert`s in release.

**Instead:** pick one and write it into `T1a`. Either the host must survive, in which case the FFI crate uses `panic = "unwind"`, catches at every `extern "C"` entry, and the size delta is part of the Phase 0 budget. Or the binary stays abort-on-panic, and the theorem is that the kernel does not corrupt host memory before abort. In-process Exact3 then does not get host survival from this RFC.

## Pass 2 verdicts

**1. Verus for the Rust kernel, Lean 4 as an executable ISA oracle, C dispatch trusted.** Yes. This is the right split. It is not a fatal seam if `T1a` stays a Verus proof of the Rust kernel under an explicit TCB that includes the computed-goto dispatcher, `rustc`, Clang/LLVM, and Verus/Z3. The Lean model checks behavior by differential execution. It does not certify the Verus specs or the C image. Confidence: **0.72**.

**2. External-pointer table, optional 4 GiB cage, and a three-file `Local` / `VmScratch` pilot.** No. The pilot and its kill criterion are the right way to stage the refactor. The soundness claim is not resolved: the `Local<'gc>` brand does not survive Cheney collection, and the optional 4 GiB cage does not establish `T1b` for the iOS-sized mapping. The external-pointer table is the right fix for raw host pointers inside cells, and it is not a substitute for in-cage offset containment. Confidence: **0.80**.

**3. Ready to mark Accepted, with Phases 0–1 binding and Phases 2–3 exploratory.** No. The host contract, interpreter-only boundary, async release manifests, and the Phase 0/1 versus Phase 2/3 split are sound. Acceptance should wait until the safe API is the short reborrow plus a C re-entry token, `T1b` is a checked or masked decompression on the cage you ship, and `T1a` matches `panic = "abort"`. Confidence: **0.74**.
