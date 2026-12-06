# Panel Review — LLP 0015 (astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -s read-only -m gpt-6-astra -c model_reasoning_effort=max`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

I would revise the RFC before accepting its end-to-end guarantee. Five fundamental concerns, most serious first:

1. **The proposed binary-proof chain is not established by the existing artifacts.** The archive contains contracts expressed through `Mir.Fn` and `C2lean`; its supporting proof libraries are [archived externally](/Users/ccheever/projects/ibex3/formal/aristotle/README.md:3). That evidence does not establish independently checked correspondence to shipping machine instructions. Binary hashes and `0 sorry` cannot supply that correspondence. The proposed alternatives also have different guarantees: CompCert proves its own C-to-assembly translation in Rocq/Coq, with assembling and linking outside that proof—not arbitrary Clang output. [CompCert’s documented guarantee](https://compcert.org/man/manual001.html).

   **Instead:** Make the first milestone a reproducible, offline-checkable proof of a representative optimized Rust/C execution path, including its ABI and GC boundary. Enumerate every translation and library assumption. Establish this before the wholesale migration or mandatory binary certificates; retain compiler trust wherever the correspondence remains unproved.

2. **`NoGc` does not enforce rooting as described.** It prevents a borrowed `GcRef` from spanning collection, but does not prevent copying an unbranded offset, dropping the reference, allocating, and obtaining a new reference from that stale offset. [`RootScope::get_ptr`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/root.rs:74) returns precisely such a `HeapPtr32`; [`Value`](/Users/ccheever/projects/ibex3/crates/ibex-value/src/lib.rs:109) is also an unbranded, publicly constructible bit pattern. Alignment and `CellKind` checks cannot establish freshness or object identity after reuse. This defeats the central claim that the proposed facade makes missed roots impossible.

   **Instead:** Define the complete safe API first: opaque pointer-bearing values branded to the relevant heap and collection epoch, rooted handles across safepoints, and no safe route from arbitrary or stale bits to trusted references. Prove that API sound for arbitrary safe callers, then benchmark representative reentrant built-ins before migrating 45K lines.

3. **The small memory-safety kernel does not establish hard resource containment.** Safe Rust can allocate outside the cage, recurse, or loop without consulting fuel. For example, [`JSON.stringify`](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/json_stringify.rs:252) builds a native `Vec` before allocating its resulting VM string. Proving bounds on the named live-byte accounts would still leave temporary buffers, collection workspace, and other native allocations outside the advertised containment guarantee. Section 4.1 acknowledges built-in obligations, but the two proof tiers do not close them.

   **Instead:** Specify an actual resource bound, including temporary allocations and GC headroom. Require reservation before guest-controlled allocation and prove bounded work between fuel checks throughout built-ins. Either enforce those obligations through restricted interfaces or include the relevant built-in code in the verification scope. `forbid(unsafe_code)` cannot substitute for this work.

4. **T2 and T3 need a host contract and a defined observation boundary.** An admitted [synchronous callback](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/cap_table.rs:527) can run indefinitely; checks before and after it cannot guarantee a deadline. T3’s literal “only through `HostCap`” claim also excludes the existing [direct console-output path](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/host.rs:1014). Meanwhile, an authorized database write during one turn can legitimately be observed during the next. Reset cannot guarantee unconditional non-interference over external state.

   **Instead:** State conditional theorems over an explicit host contract: invariant-preserving callbacks, bounded execution or cooperative suspension, permitted effect traces, and authenticated policy inputs. Define turn isolation as absence of residual **VM-owned** state under equivalent host inputs, with explicit rules for outstanding asynchronous work. Separately identify which host policy obligations are proved and which are assumed.

5. **The mandatory release gate contradicts the binding workflow constraints.** [`RULES.md`](/Users/ccheever/projects/ibex3/rules/RULES.md:30) says nothing blocks on verification slower than 60 seconds; it provides no tagged-release exemption. Keeping five PR jobs does not make a slower release gate compliant.

   **Instead:** Explicitly amend the policy with the required trade, or retain asynchronous proofs and pinned binary audits. Associate every verification claim with its exact artifact and coverage; reserve stronger release labels for artifacts that actually satisfy them.

My fork choices, with confidence on a 0–1 scale:

| Fork | Choice | Confidence |
|---|---|---:|
| **1 — Scope** | **T1–T5 plus Test262.** Prove the Object/Proxy/Promise semantics needed by security invariants; full ECMAScript mechanization is unnecessary. | **0.96** |
| **2 — Architecture** | **A**, with the corrected rooting boundary and a representative pilot before wholesale migration. Preserve C dispatch initially. | **0.90** |
| **3 — Toolchain** | **B**, initially as a source-verification program with explicit compiler and FFI assumptions. Require demonstrated support for the actual unsafe and dispatch code. Verus itself excludes compiler verification from its goals. [Verus scope](https://verus-lang.github.io/verus/guide/) | **0.70** |
| **4 — Release policy** | **Continuous Tier 1 plus periodic, explicitly pinned Tier 2 audits**, until the binary pipeline is demonstrated and policy deliberately changed. | **0.92** |
| **5 — Performance** | **Permit up to 5% on selected slow paths**, with measured justification and the Hermes bound preserved on each required pinned workload. | **0.86** |