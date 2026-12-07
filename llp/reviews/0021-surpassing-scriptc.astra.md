# Panel Review — LLP 0021 (astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -s read-only -m gpt-6.2-astra -c model_reasoning_effort="max"`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

### Fundamental findings

1. **0021.003 would remove the implementation of fuel resume.** Even when every function is AOT-compiled and `eval` is disabled, `resume_with_fuel` enters the interpreter at the saved bytecode PC. The full-AOT integration test requires repeated pauses, the same output, and the same fuel count. Generated AOT code also calls helpers in `dispatch_native.c`. I would use `release-size` and measure what the linker can discard while retaining resume. Removing the interpreter requires a working native resume path. [Fuel resume](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/fuel.rs:654) · [Full-AOT parity test](/Users/ccheever/projects/ibex3/crates/ibex-aot/tests/aot_integration.rs:191) · [Shared native helpers](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch_native.c:12)

2. **0021.000’s proposed pause guard disables unboxed recursion on the ordinary AOT CLI path.** `run_aot_module` uses the stepped entry, which sets `allow_pause_active` for the top-level turn even with unlimited fuel. Checking fuel alone creates the opposite problem because an attached interrupt handle can request a pause during recursion. I would enable twins when fuel is unlimited and a resumable pause is unreachable for that turn. That admits the ordinary CLI run with no handle. Keep exact fuel charging, deadline and abort polling, and the existing VM frame, register, and native-depth limits. [AOT entry](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/aot_rt.rs:91) · [Turn state](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/vm.rs:1326) · [Interrupt handling](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/interrupt.rs:161)

3. **0021.001’s preinstalled class shape can change a JavaScript result.** On a fresh class, an initializer `x = "y" in this` evaluates to `false` when `y` is declared later. Installing the final shape at allocation makes it `true`, even though `this` never escapes. Constructor assignments can also invoke inherited setters. I would reserve slot capacity and preserve the point at which each own property becomes visible. The compiler already emits field definitions in source order. [Class field lowering](/Users/ccheever/projects/ibex3/crates/ibex-compile/src/class.rs:512) · [Inherited setter handling](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/object.rs:919)

4. **The headline workloads do not establish the proposed call and allocation bottlenecks.** `m-call0/1/3` use tiny leaves that already qualify for frame-free dispatch. Both allocation benchmarks compare object identity and store each allocation in `last`, which lives outside `benchMain`. The proposed escape analysis must reject both. LLP 0005.006 already deferred these optimizations pending application profiles. I would keep the allocation cases as controls, identify an eligible hot site in an Exact3 workload, and extend the existing pinned-Hermes runner to measure actual `scriptc` static and dynamic builds on the same host. The research table currently mixes published figures and QuickJS stand-ins. [Workloads](/Users/ccheever/projects/ibex3/bench/workloads.mjs:248) · [Fast-leaf dispatch](/Users/ccheever/projects/ibex3/crates/ibex-aot/src/emit.rs:1193) · [Prior AOT decision](/Users/ccheever/projects/ibex3/llp/0005.006-selective-aot-and-code-verification.rfc.md:15) · [Product benchmark rule](/Users/ccheever/projects/ibex3/rules/RULES.md:48)

5. **0021.002 derives its 884 KiB RSS saving from allocation sizes.** Disassembly of the existing macOS release AOT archive shows `calloc` for the 512 KiB register stack and explicit zeroing for the frame array. Prototype-epoch changes also write across the lookup caches regardless of their backing. I would first reuse `put_own_prop_with_attrs` to remove descriptor churn, then measure dirty pages, page faults, and time across `new_empty`, intrinsic installation, and lockdown. The frame array is the first place I would try a fixed-address zeroed allocation. [Release archive](/Users/ccheever/projects/ibex3/target/release/libibex_aot_rt.a) · [Cache invalidation](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/vm.rs:662) · [Existing property helper](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/object.rs:380)

### Fork choices

| Fork | Choice | Confidence |
|---|---|---:|
| 0021.000 F1 · Fuel | **Modified 1A.** Gate on whether the turn can actually pause. Use materialized frames for finite fuel or a reachable pause. | 98 |
| 0021.000 F2 · Callee identity | **2A.** Guard the resolved closure and any captures the twin assumes. Hoist only side-effect-free data-slot or lexical-cell reads. | 95 |
| 0021.001 F1 · TS hints | **1B.** Select candidates from bytecode and guard incoming values, including at exported functions. | 92 |
| 0021.001 F2 · Escape analysis | **Restricted 2A.** Start with temporaries dead before every safepoint and side exit. Defer loop-carried materialization. | 98 |
| 0021.002 F1 · VM storage | **Keep fixed buffers first.** Choose **1A** if measured faults justify a slab. Stable addresses preserve active and paused frame pointers. | 94 |
| 0021.002 F2 · Intrinsics | **2C.** Stop after direct property definition and measured storage improvements. | 94 |
| 0021.003 F1 · Binary trimming | **Reduced 1A.** Use `release-size` and verified dead stripping. Retain the interpreter and shared native helpers. | 99 |
