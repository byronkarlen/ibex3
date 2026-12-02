# Restoring a launch snapshot restarts the realm’s deterministic random sequence

**Status:** Closed
**Resolution:** Persist and restore Vm::rng_state in IBS0 v3 snapshots so Math.random() continues deterministically.
**Systems:** VM, Snapshots, Determinism
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified through the CLI. Initialize a module with `console.log(Math.random()); globalThis.next=function(){return Math.random()};` and save a launch image after initialization. The first draw is `0.052790873358508184`. Calling `next` in the uninterrupted realm produces `0.33112028100185353`. Loading the image and calling the same entry gives the first draw again.

`crates/ibex-vm/src/builtins.rs:989` advances `vm.rng_state`. The snapshot writer at `crates/ibex-vm/src/snapshot.rs:173` omits it, and restore constructs a VM seeded by `crates/ibex-vm/src/vm.rs:592`. Persist the deterministic generator’s continuation state. A restored branch and the uninterrupted branch should produce the same next draws after initialization.

Reviewed at `ce00904`.
