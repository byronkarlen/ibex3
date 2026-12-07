# Panel Review — LLP 0022 (Pass 1, Blind)

- **Seat:** Seat 3 (wt 3) — Astra (`codex exec -s read-only -m gpt-6.2-astra -c model_reasoning_effort=max`)
- **Date:** 2026-12-06
- **Target:** `llp/0022-cli-and-developer-ergonomics.rfc.md`
- **Verbatim output:**

---

WARNING: This thread is configured to ask a human for approval. `codex exec` runs non-interactively and immediately rejects approval requests it receives.
- To review requests yourself, run this turn from the TUI.
- To change the thread's saved reviewer, pass `--config 'approvals_reviewer="auto_review"'` to `codex exec resume`.
- To disable approval prompts for this and future turns, pass `--config 'approval_policy="never"'` to `codex exec resume`.
OpenAI Codex v0.174.0
--------
workdir: /Users/ccheever/projects/ibex3
model: gpt-6.2-astra
provider: openai
approval: on-request
sandbox: read-only
reasoning effort: max
reasoning summaries: none
session id: 01a24f31-55ee-75e2-a9d7-1f7981fcee2c
--------
user
You are one reviewer on a panel. Do not spawn agents, clone anything, run remote commands, run shell commands, or edit files. Use read-only file-reading tools only.

Review the new RFC `llp/0022-cli-and-developer-ergonomics.rfc.md` in context of `rules/RULES.md`, `rules/NOT-DOING.md`, `llp/0016-aot-standalone-runtime.rfc.md`, `llp/0014.001-interrupts-template-recovery-and-cli-ergonomics.rfc.md`, and the actual CLI entry points (`crates/ibex-cli/src/main.rs`, `crates/ibex-compiler-cli/src/main.rs`, `crates/ibex-standalone/src/bin/ibex-build.rs`, `crates/ibex-standalone/src/bin/ibex-stub.rs`).

Specifically weigh in on the three directional forks in Section 3:
- Fork 1 (1A rename `ibex-build` -> `ibex` and keep `ibex3`/`ibex3c` separate vs. 1B rename `ibex-build` -> `ibex3-dev` with ~40-line `execvp` dispatcher in `ibex3` vs. 1C keep `ibex-build` and add `ibex3c run`/`build`)
- Fork 2 (2A `ibex run --sandbox` in-process locked-down core VM for single-process agent TS execution vs. 2B keep sandbox flags strictly on `ibex3`/`ibex3-agent`)
- Fork 3 (3A unified `--json` + `ibex check` verb vs. 3B omit `check` and keep strictly 3 verbs `run`/`build`/`stubs` with `build --no-emit`)

Report only fundamental issues: wrong problem, wrong approach, a load-bearing assumption that does not hold, a materially simpler design, a constraint that breaks it. At most five, most serious first. For each: the issue, why it is fundamental, and what you would do instead.

Do not report nitpicks, naming, edge cases, or details that implementation will surface. If you have no fundamental concerns, say so — that is a useful answer.
For each fork: state which option you would choose and your confidence as a number (0-100).
codex
I’ll read the RFC, its governing constraints, and the four CLI entry points, then use that evidence to assess each fork.
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
codex
The agent worker already accepts TypeScript source, and the standalone stub returns the program’s own exit code. Those two behaviors directly affect the sandbox and JSON proposals.
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
mcp: node_repl/js started
mcp: node_repl/js (completed)
codex
| Fork | Choice | Confidence |
|---|---|---|
| 1 | **1A.** Rename `ibex-build` to `ibex`. The standalone crate already brings the compiler, VM, and Tier 1 host together. It can own `run` and `build` without adding a dispatcher to either Exact3 tool. [Scope fence](/Users/ccheever/projects/ibex3/rules/NOT-DOING.md:21) | 98/100 |
| 2 | **2B.** Keep sandbox controls on `ibex3` and `ibex3-agent`. | 99/100 |
| 3 | **3A**, with the reporting change below. Give `ibex check` the same compilation and profile decisions as `build`, with `--admit` opt-in. A distinct verb makes a useful promise that checking stops before packaging or executing snapshot initialization. [Snapshot build path](/Users/ccheever/projects/ibex3/crates/ibex-standalone/src/bin/ibex-build.rs:640) | 91/100 |

1. **The sandbox boundary starts before VM creation.** The standalone resolver reads imported files with the caller’s filesystem access, and compilation can invoke Bun. VM fuel, heap, and deadline limits cover neither step. `ibex3-agent` already accepts TypeScript source in a `run` request. Put any one-shot file or stdin interface on that worker and retain LLP 0019’s OS confinement for untrusted input. [Resolver](/Users/ccheever/projects/ibex3/crates/ibex-standalone/src/native_resolver.rs:343) · [Bundler fallback](/Users/ccheever/projects/ibex3/crates/ibex-standalone/src/bundler.rs:64) · [Worker input](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/bin/ibex3-agent.rs:1225) · [LLP 0019 §3.2](/Users/ccheever/projects/ibex3/llp/0016-aot-standalone-runtime.rfc.md:109)

2. **A trusted CLI owns stdout and its exit status.** A child process can inherit stdout, and `process.exit(3)` can terminate the runner before it emits a report. An agent reading the proposed exit table would interpret that application exit as fuel exhaustion. Preserve guest streams and status for ordinary `run`. For `run --json`, have a parent capture bounded guest and child output and report the guest exit code separately from tool failures. [Host exit and output](/Users/ccheever/projects/ibex3/crates/ibex-standalone/src/host/proc_ops.rs:102) · [Inherited child streams](/Users/ccheever/projects/ibex3/crates/ibex-standalone/src/host/proc_ops.rs:307)

3. **Automatic core AOT selection changes program behavior.** `console.log(process.argv[2])` has zero imports and requires the CLI host. Under the proposed rule, it works with `ibex run` and loses `process` when built with `ibex build --aot`. Share the linker, default standalone builds to the CLI runtime, and keep the small core artifact an explicit choice through `ibex3c --aot --aot-size`. [Proposed selection rule](/Users/ccheever/projects/ibex3/llp/0022-cli-and-developer-ergonomics.rfc.md:78) · [LLP 0019 ambient-global finding](/Users/ccheever/projects/ibex3/llp/0016-aot-standalone-runtime.rfc.md:224)
tokens used
99,242
| Fork | Choice | Confidence |
|---|---|---|
| 1 | **1A.** Rename `ibex-build` to `ibex`. The standalone crate already brings the compiler, VM, and Tier 1 host together. It can own `run` and `build` without adding a dispatcher to either Exact3 tool. [Scope fence](/Users/ccheever/projects/ibex3/rules/NOT-DOING.md:21) | 98/100 |
| 2 | **2B.** Keep sandbox controls on `ibex3` and `ibex3-agent`. | 99/100 |
| 3 | **3A**, with the reporting change below. Give `ibex check` the same compilation and profile decisions as `build`, with `--admit` opt-in. A distinct verb makes a useful promise that checking stops before packaging or executing snapshot initialization. [Snapshot build path](/Users/ccheever/projects/ibex3/crates/ibex-standalone/src/bin/ibex-build.rs:640) | 91/100 |

1. **The sandbox boundary starts before VM creation.** The standalone resolver reads imported files with the caller’s filesystem access, and compilation can invoke Bun. VM fuel, heap, and deadline limits cover neither step. `ibex3-agent` already accepts TypeScript source in a `run` request. Put any one-shot file or stdin interface on that worker and retain LLP 0019’s OS confinement for untrusted input. [Resolver](/Users/ccheever/projects/ibex3/crates/ibex-standalone/src/native_resolver.rs:343) · [Bundler fallback](/Users/ccheever/projects/ibex3/crates/ibex-standalone/src/bundler.rs:64) · [Worker input](/Users/ccheever/projects/ibex3/crates/ibex-agent/src/bin/ibex3-agent.rs:1225) · [LLP 0019 §3.2](/Users/ccheever/projects/ibex3/llp/0016-aot-standalone-runtime.rfc.md:109)

2. **A trusted CLI owns stdout and its exit status.** A child process can inherit stdout, and `process.exit(3)` can terminate the runner before it emits a report. An agent reading the proposed exit table would interpret that application exit as fuel exhaustion. Preserve guest streams and status for ordinary `run`. For `run --json`, have a parent capture bounded guest and child output and report the guest exit code separately from tool failures. [Host exit and output](/Users/ccheever/projects/ibex3/crates/ibex-standalone/src/host/proc_ops.rs:102) · [Inherited child streams](/Users/ccheever/projects/ibex3/crates/ibex-standalone/src/host/proc_ops.rs:307)

3. **Automatic core AOT selection changes program behavior.** `console.log(process.argv[2])` has zero imports and requires the CLI host. Under the proposed rule, it works with `ibex run` and loses `process` when built with `ibex build --aot`. Share the linker, default standalone builds to the CLI runtime, and keep the small core artifact an explicit choice through `ibex3c --aot --aot-size`. [Proposed selection rule](/Users/ccheever/projects/ibex3/llp/0022-cli-and-developer-ergonomics.rfc.md:78) · [LLP 0019 ambient-global finding](/Users/ccheever/projects/ibex3/llp/0016-aot-standalone-runtime.rfc.md:224)
