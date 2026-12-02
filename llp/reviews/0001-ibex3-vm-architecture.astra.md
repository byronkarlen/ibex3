**Reviewer family:** GPT (gpt-6-astra, reasoning effort max)
**Provider / runtime:** codex CLI (`codex exec -m gpt-6-astra -c model_reasoning_effort="max"`)
**Date:** 2026-12-02
**Redacted:** no
**Method:** cli-runner (panel pass 1, commit `ca0de1e76b6d993b2adfbf056d574ab20b2d2d19`)

---

I would **revise before architecture lock** (confidence: **0.95**). Three fundamental concerns:

1. **The mandatory 4 GiB cage assumes virtual-address availability that iOS does not provide by default (§3.2).**

   Hermes explicitly uses segmented compressed pointers on iOS because large virtual-address reservations require special entitlement support. This makes the proposed reservation a deployment dependency on a primary platform; committing fewer physical pages does not resolve it. [Hermes memory modes](https://github.com/meta/hermes/blob/static_h/doc/blog/2025-11-06-hermes-memory-modes.md).

   **I would choose** a reservation sized to the configured heap cap, using `base + offset` without 4 GiB alignment. Prove that reservation on the minimum supported iOS devices and intended entitlements before fixing the representation. Make the full cage optional. **Confidence: 0.96.**

2. **The implementation ordering postpones the dominant known performance risk until after architecture lock (§7).**

   The RFC attributes roughly 4.5× overhead in the previous experiment to compiler output, yet requires microkernel parity before starting the production compiler and representative workloads. Those kernels cannot establish whether the chosen ISA, call windows, caches, and collector work well with actual generated code and application allocation patterns. Phase 2 eventually measures this, but only after substantial commitment.

   **I would choose** an early, narrow path from real JS through Oxc, bytecode generation, execution, and the Contract seam, including one representative allocation-heavy workload. Develop the compiler and interpreter together; use microkernels to diagnose costs without making their universal parity a prerequisite for obtaining application evidence. **Confidence: 0.94.**

3. **Frozen intrinsics do not establish the compatibility or cache invariants claimed for them (§§3.3, 5).**

   Freezing `Object.prototype` changes ordinary application behavior: assigning `obj.toString = fn` on a fresh object fails when the inherited property becomes non-writable. Testing a mutable-intrinsics configuration does not establish compatibility of the shipped configuration. This follows directly from [ECMAScript property assignment semantics](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-ordinarysetwithowndescriptor).

   Separately, an immutable cached holder does not imply an immutable lookup path. An intermediate mutable prototype can acquire a shadowing property while the receiver’s shape and ROM holder remain unchanged. Consequently, the proposed holder-based epoch-check elimination is insufficient.

   These assumptions affect the language contract and the property-access performance argument.

   **I would choose** an explicitly specified hardened Exact3 profile, with compatibility and performance measured in that actual profile. Keep full ECMAScript mode separately supported, and retain prototype-chain guards or dependency invalidation unless the entire relevant lookup path is proven stable. **Confidence: 0.99.**

---

## Pass 2 — 2026-12-02

**Reviewer family:** GPT (gpt-6-astra, reasoning effort max)
**Provider / runtime:** codex CLI (`codex exec -m gpt-6-astra -c model_reasoning_effort="max"`)
**Date:** 2026-12-02
**Redacted:** no
**Method:** cli-runner (panel pass 2 on revised LLP 0001)

1. **Prototype lockdown does not establish the proposed module capability boundary (§5).** Constructors, namespace objects and global bindings remain mutable under the stated rules. A module can replace `Object.freeze`, for example, and intercept a capability-bearing record another module subsequently freezes. The intercepted capability is genuine, so unforgeability does not help. This matters whenever differently trusted modules share a realm. Established hardening designs protect the complete shared intrinsic graph. [Endo hardening model](https://docs.endojs.org/documents/guide.html)

   **I would choose:** complete hardening of shared intrinsics and built-in global bindings, retaining the proposed override-safe behavior where needed. Define module loading and shared globals as part of that security boundary before claiming module-level capability isolation. **Confidence: 0.96.**

2. **The containment boundary stops short of native execution and allocation (§§3.2, 3.4, 6).** Back-edge and call-entry checks cannot enforce an execution budget while one native operation is running. A backtracking regexp can exhaust that budget without returning to dispatch; `regress` explicitly provides no linear-time guarantee. Similarly, the stated memory accounting does not establish bounds for register stacks, shape/IC tables or imported libraries’ working memory. These are fundamental embedding guarantees, and they constrain dependency selection and helper APIs. [Regress architecture](https://docs.rs/regress/latest/regress/#comparison-to-regex-crate)

   **I would choose:** one resource-budget contract covering the interpreter, native built-ins and optional compiler: cooperative polling inside expensive native operations, explicit stack limits, and allocation accounting for all realm-attributable memory. Require imported engines to support that contract; QuickJS’s RegExp interface already exposes timeout and allocator hooks. Design this into the Phase 1 helper boundary. **Confidence: 0.97.** [QuickJS RegExp interface](https://raw.githubusercontent.com/bellard/quickjs/master/libregexp.h)
