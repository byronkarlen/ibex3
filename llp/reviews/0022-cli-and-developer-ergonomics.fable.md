# Panel Review — LLP 0022 (Pass 1, Blind)

- **Seat:** Seat 2 (wt 2) — Fable (`claude -p --model fable --effort xhigh`)
- **Date:** 2026-12-06
- **Target:** `llp/0022-cli-and-developer-ergonomics.rfc.md`
- **Verbatim output:**

---

I have four fundamental concerns and one scope concern. Fork picks first, then the issues behind them.

| Fork | Choice | Confidence | Deciding reason |
|---|---|---|---|
| 1 | **1A** | 82 | 1B adds an exec-from-PATH path to the hermetic runtime and makes the front door depend on a sibling binary; 1C leaves two run paths with different hosts |
| 2 | **2B** | 70 | The single-process compile + sandbox + JSON path already exists in `ibex3-agent` (issue 1) |
| 3 | **3A** | 60 | `build --no-emit` crosses with every packaging flag, and `--snapshot` runs the module at build time (`ibex-build.rs:611`), so "no emit" would not mean side-effect-free |

- **Fork 1:** check before committing whether legacy Ibex 1/2, which LLP 0000 says is still being phased out, installs an `ibex` executable on Exact developers' machines. I could not verify this.
- **Fork 3:** delete `--diagnostics-json` in the same PR with no alias, and have the `check` success object state that types were not checked.

## Fundamental issues

**1. Fork 2A builds a third sandbox, and it fails open.**
- **Issue:** `ibex3-agent` already links `ibex-compile` and runs TS source in a locked-down VM with fuel, heap, timeout and seed limits and JSON output (`ibex3-agent.rs:573`, `ibex_agent::sandbox`). 2A adds a third hand-built sandbox configuration and a third report shape, in the crate LLP 0019 Fork 5 kept separate from the sandbox.
- **Why fundamental:** the RFC's own grammar forwards everything after `<file>` to the script. So `ibex run app.ts --sandbox` runs with full `fs` and `child_process` and passes the flag to the guest.
- **Instead:** add a one-shot mode to `ibex3-agent`. If the verb must live on `ibex`, make it a separate verb that delegates to `ibex_agent::AgentSandbox`, never a flag on `run`.

**2. The unified `--json` and exit-code contract cannot hold for trusted `ibex run`.**
- **Issue:** under the Tier 1 host the guest owns stdout and the exit code (`process.exit(n)`, see `explicit_exit_code` in `ibex-stub.rs:21`). `ibex3 --json` works only because it has no host and reroutes console into a buffer (`ibex-cli/src/main.rs:526`).
- **Why fundamental:** "one JSON object on stdout" is impossible there, and codes 3–8 are ambiguous with guest exit codes. The §4 gate is untestable as written. `ibex3-agent` is also left out and reports compile errors as `2`, not `7` (`ibex3-agent.rs:579`).
- **Instead:** define two contracts. A tool-phase report covers `build`, `check`, `ibex3c`, and compile failures of `run`. A turn report covers `ibex3` and `ibex3-agent`. State that trusted `run` passes through guest stdout and exit code.

**3. In-process run does not deliver "zero stubs" for the common case.**
- **Issue:** default features exclude `net` and `sqlite` (`ibex-standalone/Cargo.toml:9`), and any source containing `fetch(` is classified as needing `net` (`bundler.rs:190`).
- **Why fundamental:** every fetch-using script takes the stub fallback, which keeps the temp `.ibc`, the `argv[1]` leak, the ignored `--embed`, and the missing-stub failure. The §4 gates never exercise it.
- **Instead:** build `ibex` with every profile, since size is irrelevant for a dev tool, and delete the stub-spawn run path. Stubs become `build` inputs only. Add a `fetch` script to the gates.

**4. Auto-`core` AOT rests on import-only detection that LLP 0019 already disproved.**
- **Issue:** "zero `node:*` imports" does not mean "no host". LLP 0019 §8.3 showed `process` and `Buffer` are used as ambient globals, which is why the profile floor is `cli`.
- **Why fundamental:** the same file would get `process` under `run` and `build` but a ReferenceError under `build --aot`.
- **Instead:** add an explicit, fail-closed `--profile core`, usable uniformly on `build` and `check`.

**5. The RFC adds front-door surface with no NOT-DOING trade.**
- **Issue:** the LLP 0019 carve-out covers single-file CLI packaging. A shebang, `-e`/`-p` and stdin script runner named after the project is new surface, and the RFC names nothing coming off.
- **Why fundamental:** `NOT-DOING.md` binds, and its rule is "if nothing can come off, the answer is no".
- **Instead:** split the work. The §2.2 bug fixes and the rename depend on no fork and can land now. The new surface lands separately with its one-line trade.

This was a read-only review: I ran nothing and did not read the CLI host internals under `crates/ibex-standalone/src/host/`.
