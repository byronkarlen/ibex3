# Panel Review — LLP 0016 (grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -p ... -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

I'll review LLP 0016 against the repo's governing LLPs and the current runtime, read-only, and check whether its load-bearing claims hold.The recommendation to refuse a full Node/Bun replacement is right. The architecture that should replace it is not. Three assumptions the design stands on do not hold in this tree.

## 1. A per-app C compile is the wrong release artifact

The size and cold-start numbers this RFC sells are properties of the interpreter, not of `ibex-aot`. LLP 0000 measures the stripped `ibex3` bytecode binary at 0.87 MiB and about 2.4 ms / 3 MiB cold boot. LLP 0004's 925–1,077 KiB AOT binaries and the 1.77× Node result are single-module kernels (`j7-u8-16m` and friends). LLP 0005.006 already settled the shipping policy: `.ibc` is the default artifact, and `--aot-select` is an absolute `__TEXT` budget for profiled hot functions.

A CLI, MCP server, or HTTP service does not get faster because a numeric loop got vectorized. Making `ibex build --release` emit GNU C11 and call `clang -O3` anyway has three structural costs:

- Cross-compilation becomes part of the product. Gap 1 is then a blocker for the primary artifact. A prebuilt runtime per target triple with appended `.ibc` is a download.
- Real npm graphs have to clear Gap 4 before they can ship. The interpreter already links multiple `LoadedModule`s. The AOT emitter does not: direct calls index `vm->funcs[id]` and take that path only when `cl_mod == vm->cur_module_id` (`emit.rs`). A cross-module call falls through to `ibex_slow_call_native`. "User modules AOT, `node_modules` stay `.ibc`" is exactly the topology that misses the mixed-mode fast path LLP 0004 measured.
- Every release build inherits a C toolchain the "Go for TypeScript" user does not already have. LLP 0004 accepted Clang because iOS and Rust builds already require it. A standalone TS CLI does not.

Ship one stripped native runtime, tree-shaken by the `.ibc` `requires` bits, with the bytecode embedded. Keep `ibex-aot` as an opt-in `--aot-select` under the existing text cap, same-module, for programs that have a measured hot loop.

## 2. A Node CLI and the capability sandbox are different I/O contracts

Invariant 5 says one capability bridge serves both `grants.json` sandboxes and trusted CLIs. The host contract that makes fuel, interrupts, and replay true cannot express the APIs the CLI wedge is made of.

`Vm::resolve_host_promise` refuses to settle while a frame is active or fuel-paused (`host.rs`). LLP 0006.002 already banned `readFileSync` for that reason: a blocking syscall runs inside a turn, burns no fuel, and does not poll `InterruptHandle`. LLP 0014.001 is explicit that blocking host calls are outside cooperative preemption. LLP 0014.003 journals host events at quiescent turn boundaries and checkpoints only when no frame, microtask, timer, or `HostPromise` is live. `readFileSync` and `spawnSync` are side effects inside a frame. Wiring `SIGINT` to `InterruptHandle` covers a stuck JS loop. It does not cover a stuck `read`.

The sandbox side of this is already built, and it faces the other way. `ibex-agent` has a deterministic virtual-time `TurnDriver`, `HostPromise`, `CapTable`, and an OS process per trust domain (LLP 0014.002). LLP 0006.004 fails `node:*` closed unless Exact3 maps them onto grant-gated `exact:*` capabilities. `--profile=sandbox` on a runtime whose Tier 1 is ambient `fs` / `process` / `child_process`, plus `--mutable-intrinsics` so npm can patch prototypes, is a second sandbox with the properties that made the first one true removed.

Keep wedge 2 on `ibex-agent` plus the WinterTC host bridges. If a downstream CLI exists, its I/O contract should be an honest blocking, trusted host call checked at the Rust boundary before the syscall. It should not claim fuel preemption, deterministic replay, or multi-tenant grants. Those stay on the async host.

## 3. "80/20 Node at ~10% of the cost" is the assumption that selects too big a surface

Tier 1 is `fs` (sync and async), `buffer`, `events`, modern `stream` plus Web Streams interop, `child_process` including `spawnSync`, and `process`. That set is most of the Node compatibility cost. Streams, `Buffer` encoding edges, and `fs` behavior are why smaller engines spend years here. Dropping N-API, `node:vm`, OpenSSL, and legacy Streams 1 pause-mode does not turn the remainder into a 10% project.

The comparison table mixes a measured empty runtime (~1.1 MiB, no `fs`, no `fetch`) with estimated product sizes (2.5–4.5 MiB, 5–12 MiB). The Phase 0 gate then requires three unmodified apps, including an HTTP API, to match Node exactly, compile in under 5 seconds, and land in a 3.5 MiB binary — before Tier 2 (`node:http` / TLS) is funded. A client `fetch` is not a listening server. Three curated apps will not price Gap 5.

A non-Node `ibex:fs` API also fails the stated market. Teams that rewrite a TS CLI in Go do it because the program already imports `node:fs`. A new capability API is a port, and a Go port is the same kind of work.

The slice that matches both the market and the VM is smaller than Tiers 0–2: a pinned sync subset (`fs` sync read/write, `path`, `process.argv` / `env` / `exit` / stdio, `buffer`, `events`), fail-closed on everything else, no `stream`, no `child_process`, no `node:http`. WinterTC `fetch` / `Request` / `Response` stays the network surface, with a host transport added only when a real server is the goal. Conformance is a frozen package list with known deltas, not "100% of Node" on three apps.

## Forks

**Fork 1: 1A.** Confidence 90. `rules/NOT-DOING.md` still lists a standalone Node or Bun CLI, and LLP 0006 forbids TLS, HTTP, and ambient `std::fs` in `ibex3`. A downstream repo is what keeps that true. 1B puts the maintenance tax back on the Exact3 VM even as a leaf.

**Fork 2: neither written option.** Confidence 74 on this alternative: WinterTC plus the pinned sync CLI subset above, in the downstream repo, with `node:*` outside that list failing at compile time. 2B is a multi-year sink. 2C loses the only reason not to rewrite the CLI in Go. 2A as written (streams, `child_process`, Tier 2 in the same plan) is the cost assumption from issue 3.

**Fork 3: 3A, later.** Confidence 82 that `tokio` `current_thread` + `hyper` + `rustls` beats a custom `mio` reactor once a concurrent server is actually in scope. Confidence 70 that the CLI/MCP wedge should not grow a reactor at all until then: blocking host calls fit the existing turn model, and `fetch` for a CLI can block.

**Fork 4: neither written option.** Confidence 86. Release builds should embed `.ibc` in the prebuilt runtime, which is LLP 0005.006's settled default. `--aot-select` stays opt-in under the absolute text cap. 4A is the right choice over 4B (confidence 80) only after that, and only once the emitter switches `vm->funcs` across modules. 4B makes Gap 1 and Gap 4 the critical path for no CLI win.

**Fork 5: 5A over 5B.** Confidence 92. Ambient mutable Node semantics as the only mode give up the lockdown `ibex-vm` already ships. Confidence 85 that the two profiles should not be one runtime: the sandbox remains `ibex-agent` and the grant host; the CLI binary is trusted and ambient and does not link the sandbox story.
