# Panel Review — LLP 0016 (fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model fable --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

**Verdict:** the core recommendation (don't chase Node/Bun parity) is right. But the design under it rests on assumptions the repo itself contradicts. Five fundamental issues, most serious first. I read code and docs only; nothing was built or run.

## Fundamental issues

**1. The engine is strict-mode-only by design, and the npm CJS ecosystem is not.**
- **Evidence:** `scripts/test262.mjs:76` says "ibex3 targets strict-mode ES2024 by design". `README.md:283` lists Annex B, `with` and legacy RegExp statics as not built. The conformance run also excludes the `__proto__` accessor and `__defineGetter__`. `crates/ibex-compile/src/cjs.rs:62` makes dynamic `require()` a hard compile error.
- **Why fundamental:** Tier 1's whole reason to exist (Fork 2C's stated con) is running npm CLI packages. Three things compound:
  - Failure is at compile time over the whole import graph, so one bad transitive module kills the build.
  - LLP 0006.004 §5 allows only whole-module pruning, so you cannot shake the bad module out.
  - Ambient globals (`process`, `Buffer`, `fetch`) never appear in the `requires` manifest that Invariant 2 links from.
- **Corpus:** from memory, the RFC's own Phase 0 corpus hits `new Function` (Ajv via the MCP SDK). Fixing any of this means sloppy mode and Annex B in `ibex-vm`/`ibex-compile`, which breaks Invariant 1.
- **Instead:** before anything else, run a compile-only census. Put `ibex-compile` over the pinned corpus with a stub resolver that accepts every `node:*`, and count failures by cause. That is days of work and prices Fork 2A honestly.

**2. AOT does not deliver the pitch, yet the architecture is built on it.**
- **Evidence:** size, boot and RSS come from the 0.87 MiB interpreter. In `bench/results-8engine-aot-450a.json`, AOT barely beats the interpreter on library-shaped code (table under issue 3).
- **Cost of AOT today** (`crates/ibex-aot/src/lib.rs:417-433`):
  - It needs `clang` on the user's PATH plus a prebuilt `libibex_aot_rt.a`.
  - The link step has only Linux and macOS branches; no crate contains any Windows-specific code.
  - It handles one `.ibc` per binary.
  - `TCB.md` §1 puts AOT outside the verified boundary, so Wedge 2 cannot use it for tenant code.
- **Linking:** separately built `ibex-std-*` Rust staticlibs will not compose, because each embeds `std` and `ibex-vm`.
- **Instead:** ship prebuilt runtime stubs per target for a few profiles (core, +net, +net+sqlite) and append the `.ibc`. This is LLP 0006.004 §6's `requires ⊆ profile` check verbatim. It needs no C toolchain, cross-compiles trivially and builds in milliseconds. Keep `--aot` as an opt-in.

**3. Tier 2 is the anti-wedge, and "Go for TypeScript" promises throughput the design lacks.**

| Workload (ms) | AOT | Interpreter | Bun | Node |
|---|---|---|---|---|
| `j4-schema` | 6.08 | 6.62 | 4.29 | 3.95 |
| `j6-marked` | 0.488 | 0.490 | 0.725 | 0.698 |
| `m-call-method` | 7.25 | 20.1 | 0.50 | 0.63 |
| `m-alloc-obj4` | 25.7 | 45.2 | 5.2 | 8.3 |

- **Why fundamental:** calls, method dispatch and allocation are what a Hono or `node:http` service does, and AOT is 3–14× behind there. "Lightweight" does not change that; run duration does.
- **Instead:** drop Tier 2 from this RFC and position on small, instant and sandboxable. Gate any service tier on measured requests per second for `edge-api-hono`, which is already in `bench/real-apps.mjs`.

**4. "Zero bleed, zero maintenance tax" is false, and Fork 1A routes around the NOT-DOING trade.**
- **Core changes the RFC itself needs:**
  - §4.2.4 adds an `async_context` slot on `Vm`.
  - §6.4 needs multi-`.ibc` AOT in `ibex-aot`.
  - Issue 1 needs sloppy mode.
  - Downstream needs stable crate APIs, against "break freely before 1.0".
- **"Reuse" that isn't here:** the `oxc_resolver` pipeline lives in Exact3 per LLP 0006.004; no crate here depends on it.
- **Timing:** LLP 0006 and all five sub-RFCs are still `Accepted`, not `Active`, and the implementer is the same person.
- **Instead:** list every core-crate change and put each through the trade whichever repo hosts the runtime. Sequence this after the LLP 0006 Phase 2 cutover.

**5. Phase 0 measures what is already known and leaves the real risks ungated.**
- **Evidence:** size, boot and RSS are already in the bench files. Compat rate has no gate. Demand has only "external developer signal", with no number.
- **Missing comparables:** the table omits the nearest neighbours: Static Hermes (in your own harness at 3.7 MiB), QuickJS `qjsc`, and, from memory, AWS LLRT.
- **Why fundamental:** Wedges 2 and 3 already ship as `ibex-agent` (LLP 0014.002). The only new product is Wedge 1, where capability security is not a buying criterion.
- **Instead:** define a numeric demand bar now, for example k named developers replacing a tool they actually ship, and test it with the stub from issue 2.

## Forks

| Fork | Choice | Confidence |
|---|---|---|
| 1 | 1A, as a rev-pinned spike repo; core-crate changes still take the NOT-DOING trade | 70% |
| 2 | Neither as written: 2A cut at Tier 1, pulled in by measured corpus failures; Tier 2 out | 70% |
| 3 | 3A, confined to a `+net` stub; moot until networking is in scope | 75% |
| 4 | Alternative: interpreter `.ibc` on a prebuilt stub by default, 4A as opt-in (4A over 4B: 90%) | 85% |
| 5 | 5A, built as one path where `cli` is the sandbox with a permissive generated grant set; expect `cli` to need mutable intrinsics by default | 75% |
