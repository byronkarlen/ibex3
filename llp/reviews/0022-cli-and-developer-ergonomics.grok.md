# Panel Review — LLP 0022 (Pass 1, Blind)

- **Seat:** Seat 5 (wt 5) — Grok (`grok -p -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-06
- **Target:** `llp/0022-cli-and-developer-ergonomics.rfc.md`
- **Verbatim output:**

---

I'll review the RFC against the rules and the CLI entry points, and weigh only the three directional forks. Reading those documents now.The RFC and the two parent documents are in. Next I’ll read the four CLI entry points the forks actually change.**Fork 1: 1A, confidence 84. Fork 2: 2B, confidence 92. Fork 3: 3B, confidence 68.**

1A is the right topology. `ibex` stays the standalone porcelain binary, `ibex3` stays the zero-parser `.ibc` runtime, and `ibex3c` stays the zero-VM compiler. 1B puts the front door inside `ibex3`, which is the binary that ships in hermetic and Exact3 images that do not contain the packager, so `ibex3 run app.ts` fails where `ibex3` actually lives. 1C puts `build` on `ibex3c`, which this RFC says must not link `ibex-vm` or `ibex-standalone` if compiler rebuilds are to stay under 15 seconds.

## 1. `ibex run --sandbox` is not a sandbox

An in-process locked-down VM inside the porcelain binary does not meet the containment bar this repo already set.

`TCB.md` §4.8 says in-process sandboxing does not stop side channels, and adversarial code has to run in a separate OS process. LLP 0019 §3.2 was unanimous: the trusted CLI host (ambient `node:*`, blocking syscalls) and the capability sandbox (fuel, replay, `grants.json`, zero `node:*`) are different products, and the sandbox stays on `ibex-agent`. `ibex-build`'s default features already link `web-fetch`, `zlib`, and `crypto`, and the CLI host installs `fs` and `child_process`. A flag that skips `install_cli_host` still leaves that code in the guest's address space, running as the user. Agents will treat `--sandbox` as the boundary.

Keep the sandbox flags on `ibex3` and `ibex3-agent`. `ibex3` already has `--fuel`, `--timeout-ms`, `--max-heap-mb`, `--seed`, `--json`, and exit 6 for capability denial, and it links no CLI host. If a single command is worth having on the porcelain binary, `ibex` should compile and exec `ibex3` (stdin `-` already works) so the guest is another process.

## 2. "No `node:*` imports" cannot select the core AOT runtime

`ibex build --aot` linking `libibex_aot_rt.a` when it sees no `node:*` or CLI-host imports will emit CLIs with no `process` and no `Buffer`.

LLP 0019 §8.3.3 measured this. `picocolors` reads `process.env` during module init with no static import, and that panel rejected import-driven runtime selection for that reason. `libibex_aot_rt.a` is the Exact3 core runtime: no Tier 1 CLI host. A smaller link that then dies on `process.env` is a bad default, and the acceptance test (`fib.ts` → `libibex_aot_rt.a`) locks the heuristic in.

Default both the stub profile and the AOT archive to `cli`. Use `core` / `libibex_aot_rt.a` only when the user passes `--profile core`.

## 3. `ibex check` is a false green for agents

`ibex3c` already compiles the file. It stops only because `-o` is mandatory (`crates/ibex-compiler-cli/src/main.rs`, the `missing -o <output.ibc>` check). A `check` verb on a CLI aimed at agents will be used as a typecheck. Exit 0 means Oxc stripped the types and the module resolved. The agent will read that as "types are fine." Help text saying otherwise does not fix it. `ibex build --no-emit` has the same shape and also drags in profile selection and the packager to throw the bytes away.

Leave the verbs at `run`, `build`, and `stubs`. A missing `-o` on `ibex3c` should compile, print diagnostics, and write nothing. Still replace `--diagnostics-json` with `--json` in that same change. That half of 3A is the real fix. Leave `ibex3`'s existing exit codes 0–6 as they are in `crates/ibex-cli/src/main.rs`. Point the packager's profile mismatch (today exit 3) and `ibex3c`'s compile failure (today exit 1) at new codes.
