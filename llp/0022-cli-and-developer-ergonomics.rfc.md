# LLP 0022: Unified Developer CLI (`ibex`) and Agent Ergonomics Across `ibex`, `ibex3`, and `ibex3c`

**Type:** RFC
**Status:** Active (Revised after 5-seat / 4-family blind panel review by Neon `gemini-4-neon-xhigh`, Fable `claude-fable xhigh`, Astra `gpt-6.2-astra max`, Opus `claude-opus xhigh`, and Grok `grok-4.7 xhigh` — see `llp/reviews/0022-cli-and-developer-ergonomics.{neon,fable,astra,opus,grok}.md`)
**Systems:** CLI, Standalone, Compiler, AOT
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-06
**Revised:** 2026-12-06 (Folded in Pass 1 5-seat blind panel convergence: 5/5 unanimous 1A `ibex` rename & 5/5 unanimous 2B no `--sandbox` on `ibex run`; adopted 3B strict 3-verb grammar `run`/`build`/`stubs` with `build --no-emit`; removed stub-spawn fallback from `ibex run` for one clean in-process engine; dropped unsound auto-`core` AOT heuristic; defined clean two-phase `--json` / exit-code contract; deleted `--diagnostics-json` in favor of `--json`.)
**Related:** LLP 0000, LLP 0001, LLP 0014.001, LLP 0019, LLP 0021.003

---

## 1. Problem & Panel Convergence (Pass 1 — 5 Seats, 4 Families, 2026-12-06)

`ibex3-aot` now sweeps `scriptc 0.5.1` **16 / 17** on canonical JS workloads (`100%` of compute) and beats it 11×–17,600× on Rust embedding (`ibex-seam::embed`). Yet CLI ergonomics lagged `scriptc` (`scriptc run app.ts`, `scriptc build app.ts`) due to binary fragmentation (`ibex-build` vs. LLP 0019's `ibex` design), broken out-of-the-box `run` (requiring prebuilt stubs and leaking `/tmp/ibex-run-<pid>.ibc` into `process.argv[1]`), a `locate_stub` bug missing `stubs pull host`, mandatory `-o`, a silent `--aot-size` bytecode footgun on `ibex3c`, a duplicate Clang driver in `ibex-build`, and inconsistent `--json` / exit codes.

All five panel seats sat blind (**Neon xhigh**, **Fable xhigh**, **Astra max**, **Opus xhigh**, **Grok xhigh**):

| Fork / Issue | Neon (wt 1) | Fable (wt 2) | Astra (wt 3) | Opus (wt 4) | Grok (wt 5) | Settled Direction |
|---|---|---|---|---|---|---|
| **Fork 1 · Binary topology** | **1A** (88) | **1A** (82) | **1A** (98) | **1A** (70) | **1A** (84) | **5/5 Unanimous 1A:** Rename `ibex-build` → `ibex` (delete `ibex-build` in same change); keep `ibex3` (zero-parser `.ibc` runtime) & `ibex3c` (zero-VM Exact3 compiler) separate. |
| **Fork 2 · Sandbox in `ibex run`** | **2B** (94) | **2B** (70) | **2B** (99) | **2B** (85) | **2B** (92) | **5/5 Unanimous 2B:** Keep sandbox strictly on `ibex3` & `ibex3-agent` (never `--sandbox` on `ibex run`, which fails open after `<file>` and resolves arbitrary filesystem imports before VM lockdown). |
| **Fork 3 · `ibex check` & `--json`** | **3B** (86) | **3A** (60) | **3A** (91) | **3B** (60) | **3B** (68) | **3B:** Strictly 3 verbs on `ibex` (`run`, `build`, `stubs`) + `ibex build --no-emit [--json]` (skips packaging & `--snapshot` exec); unify `--json` on `ibex build` & `ibex3c` and delete `--diagnostics-json` cleanly. |
| **Auto-`core` AOT heuristic** | Reject | Reject | Reject | — | Reject | **Drop auto-`core` heuristic:** Ambient `process`/`Buffer` require CLI host; `ibex build --aot` always links `libibex_standalone_aot_rt.a` (bare-core `1.35 MiB` AOT stays on `ibex3c --aot-size`). |
| **Stub fallback in `ibex run`** | Remove | Remove | Fix lookup | Remove | — | **One in-process `ibex run` engine** (delete temp-`.ibc` stub-spawn path); fix `locate_stub` for `ibex build` to always check `~/.ibex/stubs/<host>/`; release builds in scripts/CI compile `ibex` with `net,sqlite`. |
| **Two-phase `--json` contract** | Separate | Two-phase | Preserve guest | Two-phase | Separate | **Trusted `ibex run` passes guest stdout & `process.exit(n)` verbatim.** Tool-phase `--json` + semantic exit codes apply to `ibex build` and `ibex3c` (and pre-exec errors). |

---

## 2. Settled Design

### 2.1 Binary Topology & 3-Verb Grammar (`ibex`, `ibex3`, `ibex3c`)

- **`ibex`** (`crates/ibex-standalone/src/bin/ibex.rs`, replacing and deleting `ibex-build.rs`):
  ```text
  ibex <file.ts|js|tsx|ibc> [args...]        # shorthand for `ibex run` (enables `#!/usr/bin/env ibex`)
  ibex run   [flags] <file|-> [args...]      # in-process compile & run (also `-e <code>`, `-p <expr>`)
  ibex build [flags] <entry> [-o <out>]      # package standalone binary (default `./<stem>`, or `--no-emit`)
  ibex stubs <pull <target|host> | list>     # manage cross-target stubs
  ibex --version                             # version + .ibc format version
  ```
  Strict positional boundary: flags before `<file>` belong to `ibex`; all arguments after `<file>` go verbatim to `process.argv` with `process.argv[1]` set to the real source path (never a temp `.ibc`).
- **`ibex3`** (`crates/ibex-cli`): Zero parser, zero compiler, zero `ibex-standalone`. Gains only:
  - Source-extension guardrail (`.ts/.tsx/.js/.jsx/.mjs/.mts` exits `2` with `ibex3: <file> is source; run 'ibex <file>' or compile with 'ibex3c <file>'`).
  - `--version` and `--help` to **stdout** (matching POSIX convention).
- **`ibex3c`** (`crates/ibex-compiler-cli`): Zero-VM compiler plumbing for Exact3 & `bench/`. Keeps its fast `<15s` rebuild boundary and gains:
  - Default `-o` output paths (`ibex3c app.ts` → `app.ibc`; `ibex3c --aot app.ts` → `./app`).
  - `--aot-size` / `--aot=size` imply `--aot` (fixing the silent `.ibc` footgun); `--aot-select` / `--target-cpu` imply `--aot` unless `--emit-c` or `--aot-text-report` is passed.
  - `--filename foo.ts` implies TypeScript for stdin (`-`).
  - Unified `--json` (deleting `--diagnostics-json` in the same change per `rules/RULES.md`), emitting one structured JSON envelope (`{ ok, exitCode, error?, diagnostics: [...] }`), plus `--version` and grouped multi-line `--help` to stdout.

### 2.2 In-Process `ibex run`, Fixed Stub Lookup, and Shared AOT Linker

1. **Single in-process `ibex run` engine (zero stubs required!):**
   - `ibex [run]` compiles via `compile_entry` (or loads raw `.ibc` if input starts with `IBX3` magic bytes) and executes directly inside `ibex`'s own `Vm` + `install_cli_host_with_profile` + `run_event_loop` — mounting `--embed` VFS assets when passed and setting `process.argv` to `[exe, <entry>, args...]`.
   - Deletes the temp `/tmp/ibex-run-<pid>.ibc` stub-spawning code path completely. If a local stripped dev build lacks `net` or `sqlite` when a script requires them, fails closed with the exact `cargo build --features net,sqlite` hint (while `scripts/build-standalone-stubs.sh` and `.github/workflows/standalone-stubs.yml` build release `ibex` with full features).
   - Supports `-e "<code>"`, `-p "<expr>"` (prints formatted expression result), and `-` (reads TypeScript from stdin).
2. **Fix `locate_stub` for `ibex build`:**
   - Always search `~/.ibex/stubs/<host_target>/` (where `ibex stubs pull host` installs!) even when `--target` is not passed.
3. **Default `-o` & `--no-emit` on `ibex build`:**
   - `ibex build src/app.ts` writes `./app` (uses parent dir name if stem is `index`/`main`; refuses to overwrite the input source file).
   - `ibex build --no-emit [--json]` parses, resolves, checks profile compatibility, and compiles bytecode without touching stubs, running `--snapshot`, or writing any output file.
4. **Shared `ibex-aot` native linker helper:**
   - Move shared Clang compilation/linking (`-O3`/`-Os`, `strip -x`, `--target-cpu`, `--aot-size`/`--aot=size`) into `crates/ibex-aot::link_c_with_runtime`, deleting `ibex-build`'s hand-rolled duplicate Clang driver. `ibex build --aot` always links `libibex_standalone_aot_rt.a` (never silently dropping ambient `process`/`Buffer`).
5. **Uniform `#!` shebang stripping in `crates/ibex-compile`:**
   - Strip a leading `#!...` line (preserving line numbers by replacing with an empty line) at the top of `compile_source` so `ibex`, `ibex3c`, and piped stdin handle `#!/usr/bin/env ibex` identically.
6. **Clean exit codes (no collisions):**
   - `0` = OK, `1` = runtime JS throw, `2` = CLI usage / I/O / verify error, `3` = fuel exhausted (`ibex3`), `4` = timeout / interrupt (`ibex3`), `5` = OOM (`ibex3`), `6` = CapSec denied (`ibex3`), `7` = compile / resolve / profile error (`ibex build`, `ibex3c`, pre-exec `ibex run`), `8` = toolchain / packaging failure (`ibex build`, `ibex3c --aot`).
   - Under `ibex run`, once guest JS starts, guest stdout and `process.exit(n)` pass straight through unmodified.

---

## 3. Verification & Acceptance Gates

- `ibex app.ts`, `ibex run app.ts`, `ibex -e "1+2"`, `ibex -p "1+2"`, `echo "const x: number = 7; console.log(x)" | ibex run -`, and a `#!/usr/bin/env ibex` executable script all pass with zero prebuilt stubs and real `process.argv[1]`.
- `ibex build --no-emit --json app.ts` returns valid stdout JSON (`ok: true`, `profile`, `compile_ms`) without needing stubs or writing files; compile errors exit `7` with structured `diagnostics` JSON.
- `ibex3c app.ts` writes `app.ibc`; `ibex3c --aot-size app.ts` writes native `./app` (never silently `.ibc`); `ibex3c - --filename f.ts -o -` compiles as TS without `--typescript`; `ibex3c --json` works and `--diagnostics-json` is removed cleanly.
- `ibex3 app.ts` exits `2` with redirect hint; `ibex3 --help` prints to stdout; `ibex3 --version` prints version.
- All 5 blocking checks green (`cargo test`, `clippy`, `node scripts/caps.mjs`, `./ref-check`, `node scripts/issue.mjs check`).
