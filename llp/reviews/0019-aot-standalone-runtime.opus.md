# Panel Review — LLP 0016 (opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

I read `rules/NOT-DOING.md`, LLPs 0000, 0004, 0005.006, 0006.004 and 0014.002, the test suites, and the `ibex-cli`, `ibex-compile` and `ibex-agent` crates to check what the RFC relies on. I have four fundamental concerns.

## Fundamental issues (most serious first)

### 1. The real risk is whether the JS language support is good enough, and nobody has measured it
**Issue.** §6 Gap 5 treats the npm long tail as a problem with Node API edge cases (`Buffer`, `stream`, `fs`). The bigger unknown is the JS language itself. ibex3's evidence of real-world correctness is thin:
- `tests/conformance.mjs`: 39 tests.
- `test262-core`: 107 hand-picked tests, not full Test262.
- `tests/real-libs.mjs`: 5 hand-written imitations ("zod-like-schema-validator", "reactive-signals-proxy-store") rather than the actual npm packages.

Also, LLP 0006.004 (Accepted) lowers all CJS to strict mode. Sloppy-mode features fail closed. Real CLI dependencies are mostly CJS and often rely on sloppy mode, UMD global detection (`this`, `Function('return this')()`), Annex B behaviour, polyfills that patch prototypes (which lockdown blocks), and `new Function`. For example, I believe recent `@modelcontextprotocol/sdk` versions pull in Ajv, which builds validators with `new Function`. If so, the MCP app in Phase 0 needs eval, which adds +2–4 MiB and breaks the ≤3.5 MiB gate.

**Why it's fundamental.** Phase 0's go/no-go requires output that matches Node 100%. That gate will most likely fail on language support before the reactor, DCE or AOT matter. Fixing it (sloppy CJS, mutable intrinsics as a product mode, runtime eval) means changing core ibex3 crates.

**Instead.** Add a Phase −1 that takes days and builds nothing new:
- Bundle the pinned corpus (commander, yaml, marked, zod, MCP SDK, hono, glob, semver) through `ibex-compile`.
- Run it on the existing `ibex3` interpreter, with `node:*` stubbed in JS. No reactor, no AOT.
- Publish the full Test262 pass rate.

Make the go/no-go decision from that.

### 2. "Zero bleed into ibex3" can't hold, and the RFC overturns an Accepted LLP without saying so
**Issue.** Most of the critical-path work is inside ibex3:
- Multi-`.ibc` AOT linkage (`ibex-aot`).
- The `"node"` export condition and ambient privileged `node:*`, both of which LLP 0006.004 §4 explicitly rejected.
- Sloppy-mode CJS (`ibex-compile`).
- An `async_context` slot on `Vm`, saved and restored across promise reactions. That is §4.2.4, and it contradicts the RFC's own Invariant 1.
- Mutable intrinsics as a shipping mode (LLP 0000 scopes them to Test262).
- Runtime eval in production, which is fenced in NOT-DOING.

Fork 1A doesn't avoid this, for two reasons:
- **Unstable ABI.** The AOT-emitted C includes `dispatch_abi.h` verbatim, and NOT-DOING says "crate APIs break freely" before 1.0. So the downstream repo would be pinned to an internal ABI that changes without notice. The "0 maintenance tax" claim is false whichever way Fork 1 goes.
- **No implementer.** This RFC has no implementer, so it breaks "No speculative specs" just by sitting in ibex3's `llp/`.

**Why it's fundamental.** The governance gate in §8 is meant to protect Exact3, but it gates the wrong thing. The real question is each upstream change, not where the repo lives.

**Instead.**
- Put the runtime and this RFC in a downstream repo that acts as an embedder. That matches LLP 0006.004's split: ibex3 provides the mechanism, the embedder sets `node:*` policy.
- List every change needed upstream.
- Land each one only if it stands on its own for Exact3 (multi-`.ibc` AOT probably does), or through an explicit NOT-DOING trade.

### 3. AOT plus a per-app C link should not be the default release path; a simpler design exists
**Issue.** The size and boot wins come from the interpreter, not from AOT:
- The 0.87 MiB VM and 2.4 ms boot are interpreter numbers.
- The interpreter already beats Hermes on 21/21 benchmarks.
- CLI and MCP workloads are dominated by startup and I/O.
- On object-heavy code, AOT only gives 1.4–2.4× (`j1-4shape`, `j5-gen`). The 1.77×-over-V8 figure is one `Uint8Array` loop.

LLP 0005.006 already settled that "`.ibc` remains the default shipping artifact" and that AOT is profile-driven under a `__TEXT` cap. "AOT all user-authored modules by default" ignores that policy.

The per-app link step also breaks things:
- Every user needs clang, LTO and a cross sysroot. That destroys the `GOOS=linux go build` property that makes "Go for TypeScript" appealing.
- Linking several separate Rust staticlibs ("only required ibex-std-* staticlibs") into one binary isn't workable in practice, because each one bundles its own copy of Rust's standard library. So you'd need either one prebuilt staticlib per feature combination or a Rust toolchain on the user's machine.
- A build under 5 s with whole-runtime LTO is doubtful.

**Instead.** Ship prebuilt runtimes per target and append the `.ibc` payload to them, the way `deno compile` and `bun --compile` work:
- Optionally include an `IBS0` snapshot of the heap after module init, for faster boot.
- Tree-shake native code by choosing from a small matrix of prebuilt runtime flavors (core, +net/tls, +sqlite, +compress). The flavor is picked from the `.ibc` `requires` manifest. That is the existing LLP 0006.004 §6 mechanism.
- Cross-compiling becomes "download the target runtime".
- AOT becomes opt-in (`--aot-select` / `--aot`, using clang or `zig cc`) for apps that are compute-heavy.

This also takes Gaps 1 and 4 off the critical path.

### 4. The bundle mixes three products, and the claimed differentiators mostly don't apply to the new one
**Issue.**
- **Wedge 2 already exists.** LLP 0014.002 (Active) shipped `ibex-agent`: `TurnDriver`, `VmPool` and the NDJSON worker. Wedge 3 is what ibex3 already is.
- **Wedge 1 turns the differentiators off.** It runs in `--profile=cli`: ambient I/O, mutable intrinsics, eval. Capability security, lockdown and fuel are disabled exactly where the new product lives. Its real differentiator is small binary plus fast boot, nothing more.
- **The competitor table leaves out the closest rivals.** It compares only against Bun, Deno, Node and Go. It omits the small runtimes: LLRT (QuickJS + tokio + hyper + rustls, which is essentially Fork 3A already built), Javy, Static Hermes, txiki.js, and QuickJS-based compilers.
- **The cited demand points the other way.** The best-known rewrites of TS tools into Go/Rust (the TypeScript compiler's Go port, esbuild, Biome, Rspack) were done for throughput and parallelism. A single-threaded engine with no JIT doesn't address that.

**Why it's fundamental.** The demand thesis for the only genuinely new wedge isn't supported by the evidence offered.

**Instead.**
- Narrow the RFC to Wedge 1.
- Compare against LLRT and Javy, and say why ibex wins where they haven't taken off.
- Pick a demand signal that can actually be tested: tiny CLIs and MCP servers where start-up time dominates, not tools that need throughput.

## Fork choices

| Fork | Choice | Confidence |
|---|---|---|
| **1. Repo boundary** | **1A, reframed.** Downstream embedder repo, and this RFC lives there too. It consumes ibex3 as mechanism. There is a named list of upstream changes, each justified for Exact3 or traded on NOT-DOING. | 80% |
| **2. API scope** | **2A, in stages.** Tier 0 plus the pure-compute part of Tier 1 first, built as JS shims (allowed under LLP 0006.004). Fund privileged Tier 1 and Tier 2 only after the Phase −1 corpus result and a demand signal. Decide on sloppy-mode CJS explicitly. | 65% |
| **3. Reactor** | **3A** (`tokio` `current_thread` + `hyper` + `rustls`), linked only in the net flavor. Sync CLIs ship with no reactor. LLRT's experience suggests this stack works. | 75% |
| **4. Default AOT** | **Neither.** Default to a prebuilt runtime plus embedded `.ibc` plus an optional `IBS0` snapshot. AOT is opt-in through profile-driven `--aot-select` (LLP 0005.006), with `--aot=all` for benchmarks. | 80% |
| **5. Security profile** | **5A** dual profiles, with `cli` as the default for `ibex build`. Let corpus results decide whether `cli` turns on mutable intrinsics by default. Leave `sandbox` as the existing `ibex-agent` entry point rather than a mode of the new CLI. | 70% |
