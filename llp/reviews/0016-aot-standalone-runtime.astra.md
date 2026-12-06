# Panel Review — LLP 0016 (astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -s read-only -m gpt-6.2-astra -c model_reasoning_effort=max`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

1. **Phase 0 can give the wrong go/no-go decision.** The Hono proxy needs an inbound HTTP listener, while the spike supplies outbound `fetch`. An “equivalent” JSON-RPC demo could pass without exercising the actual MCP SDK. Either result says little about demand for a small CLI binary. I’d start with one externally maintained TypeScript CLI, pin its dependency graph, run its existing acceptance tests unchanged, and count the maintainer distributing the binary as the demand signal. Give MCP and HTTP their own gates.

2. **Hostile tenancy needs a boundary outside the VM.** A permitted synchronous host call can outlast a VM deadline, and a child process consumes resources outside the guest heap. A profile switch alone cannot deliver the advertised hard bounds. I’d use the existing `ibex-agent` design for untrusted code, with an OS-confined worker per trust domain, host-controlled grants, and bounded, cancellable I/O. Keep ambient process access in the trusted CLI artifact. [Host I/O constraints](/Users/ccheever/projects/ibex3/llp/0006.002-unified-host-io-fetch-and-fs.rfc.md:53) · [Agent worker boundary](/Users/ccheever/projects/ibex3/llp/0014.002-code-mode-agent-sandbox-and-worker-protocol.rfc.md:83)

3. **Imports alone cannot determine the runtime surface.** A package can discover `globalThis[name]` without importing anything. HTTPS `fetch` needs TLS even when the graph contains no `node:tls` import. I’d keep LLP 0006.004’s explicit, versioned Web profiles, add statically imported Node modules and their transitive native dependencies, and use link maps to verify which subsystems are absent. That gives “zero bytes” a testable meaning while preserving feature detection. [Runtime profile contract](/Users/ccheever/projects/ibex3/llp/0006.004-npm-packages-and-module-resolution.rfc.md:65)

4. **Native AOT has yet to earn the release default.** The committed M5 empty-process benchmark records **6.994 ms** for bytecode and **7.035 ms** for AOT. Both already exceed the proposed 5 ms real-CLI gate on that machine. A prebuilt, per-target runner carrying `.ibc` can deliver one executable without invoking Clang for each app. I’d benchmark that against selective AOT on the same CLI, measuring build time, artifact size, and time to first useful output. Enable native compilation where it wins. [M5 measurements](/Users/ccheever/projects/ibex3/bench/results-m5ultra-pgo.json:30) · [Existing selective-AOT success criterion](/Users/ccheever/projects/ibex3/llp/0005.006-selective-aot-and-code-verification.rfc.md:28)

5. **A downstream repository still needs an explicit boundary for engine work.** The compiler rejects more than 65,536 functions across a graph before AOT registration begins. `AsyncLocalStorage` also needs context captured for each pending Promise reaction, which reaches into VM scheduling. I’d pin an ibex3 revision, keep the first release within one bundle, and price those engine changes separately before promising large-graph or async-context support. [Compiler limit](/Users/ccheever/projects/ibex3/crates/ibex-compile/src/resolver.rs:817) · [Promise reaction storage](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/promise.rs:148)

| Fork | Choice | Confidence |
|---|---|---:|
| 1 · Repository | **1A.** Downstream owns the resolver, packaging, CI, and revision upgrades. | 99% |
| 2 · API scope | **Narrower 2A.** Implement the Node and Web APIs the first real CLI exercises. Expand from observed package failures. | 95% |
| 3 · Reactor | **3A when needed.** Use current-thread Tokio for async I/O. Add Hyper and rustls when a workload requires HTTP and TLS. | 88% |
| 4 · Release AOT | **Alternative.** Default to packaged `.ibc`, with profile-guided 4A for demonstrated hotspots. | 93% |
| 5 · Security | **5A with host-enforced separation.** The operator fixes the trust profile. Untrusted tenants run in confined workers. | 99% |
