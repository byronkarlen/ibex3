I'll read the research draft and the binding rules first, then check the code those claims depend on.The draft's claims are specific. I'll check them against the sandbox, worker, checkpoint, preflight, and SDK code before judging direction.Several protocol claims look stale. I'll read the worker commands, artifact store, preflight, and effect path before treating them as real gaps.## Part 1 — Directional Critique

**1. The durability design fights the protocol that already exists.**

The worker registers every host tool with `register_async`, so every external effect is already a `toolCall` frame. That frame carries `idempotencyKey`, `callSeq`, `runGeneration`, and `effectClass`, and the host runs the tool. A second `effectIntent` / `effectOutcome` channel would be a second journal for the same fact.

The real hole is bytes. `js_to_json_with_artifacts` replaces an `ArtifactRef` with `{}`, and `make_tool_call_frame` then sends path, sha256, length, media type, and taint, without the payload. `artifactMeta` has the same shape. A host tool that receives a guest artifact, and a host that wants `resultArtifactId`, cannot read the bytes. In-memory `Checkpoint` already keeps `artifact_store` and rollback works. Only `to_ibs0_bytes` / `from_ibs0_bytes` drop it (`ArtifactStore::default()` at restore).

Inlining that store into the IBS0 JSON envelope breaks the wire. Frames are capped at 8 MiB (`DEFAULT_MAX_FRAME_BYTES`) so the bounded reader can reject a line before allocating it. The store cap is 64 MiB, and base64 makes that larger. Sealed (`guest_readable: false`) and tainted bytes are a confidentiality boundary. The host may read them. A checkpoint blob that gets logged, migrated, or stored as an ordinary object must not become a second copy of those secrets. Handle identity lives outside the heap, so restoring IBS0 without the same `OpaqueHandleId`s leaves branded JS handles dangling even if the bytes come back later.

Build chunked `artifactGet` for the host, a checkpoint manifest the host rehydrates, and `resumeRun` fed by the tool transcript the host already has. Leave the IBS0 document as VM state plus that manifest.

**2. Cross-platform OS confinement is aimed at the wrong boundary.**

The boundary that matches `NOT-DOING.md` is the capability sandbox: no `node:fs` / `node:http` / `node:child_process`, no runtime `eval`, tools as caps, fuel, and taint. Seccomp is defense in depth for the `ibex3-agent` process. It is not what makes guest code safe, and it does not apply to an in-process `AgentSession`.

macOS Seatbelt does not belong in this crate. `sandbox_init` is a private API, `sandbox-exec` is a deprecated host wrapper around the CLI only, and `PT_DENY_ATTACH` is anti-debug. It breaks local attach and does not confine `execve`, Mach IPC, or `mprotect(PROT_EXEC)`. Reporting that as a stricter `sandboxOsLevel` would make `describe` lie. `auto` should stay `posix-basic`. `strict` should keep failing closed.

A general BPF verifier is the wrong fix for the x86_64 filter. The fragile part is two hand-counted `jf = 7` skips in `install_seccomp_allowlist_tsync`. The test gap is sharper: the program is under `cfg(linux, x86_64)` and uses `libc::SYS_*`. An x86_64 `cargo test` never builds or executes an aarch64 program. A verifier that only runs against the host filter does not verify Graviton.

One builder, parameterized by explicit per-arch syscall numbers, plus a tiny interpreter for allow, errno, and kill. Confirm the aarch64 allowlist with the existing selftest on that machine, because glibc’s syscall set is part of the table. Add `PR_SET_PDEATHSIG(SIGKILL)` with the `getppid() == 1` recheck, and `RLIMIT_MEMLOCK=0`, in stage 1.

**3. The gap list would cause sub-RFCs that rebuild surface the worker already has.**

These are already on the wire:

- `describe` returns `environmentCard`, `dts`, and `workspaceModules`. `initToolsResult` returns `dts` again.
- `runResult` already includes `preflightDiagnostics` when the report has them.
- `plan` stage-dry-runs `Effect` and `Idempotent` tools, returns `stagedEffects`, and rolls the heap back.
- `replay` and `evalWithHeapRollback` are worker commands.
- The environment card already says whether any prelude is installed. It does not list exports.
- `E_UNKNOWN_TOOL` already fires, with `closest_tool_name`.

What is actually missing is narrower. `bindings()` is implemented and inert, and no command returns it. `prepare` computes diagnostics and then `prepareResult` drops them on success. There is no 0-fuel `check`. There is no `artifactGet`. There is no checkpoint export. `W_ABSENT_GLOBAL` is a denylist of Node and browser names, so a typo like `resutls` still sails through. Prelude modules still have no export metadata.

Rewrite section 2 from the commands above before splitting work. A sub-RFC whose goal is “expose `emit_dts` over NDJSON” duplicates `describe`.

**4. The preflight extension, as listed, walks into a typechecker.**

The realm is closed. Oxc semantic plus the known globals, web-core profile, `tools`, `artifacts`, prelude names, persisted bindings, `input`, and workspace imports is an allowlist. An unbound identifier other than a `typeof` operand is an error. Strict preflight already fails the compile before execution, which is what stops the “tool ran, then `ReferenceError`” case for that class of bug.

`const` propagation is unsound here. A `const` binding does not freeze the object. Aliases and method calls mutate it. A partial propagator will reject real programs and the model cannot tell those rejects from schema errors.

Checking TypeScript annotations is the same fork. Reprinting a literal annotation is not a check. Deciding assignability for interfaces, optionals, unions, or generics is `tsc`, which this document correctly leaves on `NOT-DOING.md`. `const count: number = "abc"` is not worth a pipeline.

`W_MISSING_AWAIT` is already “this promise is used as a value” for `tools.*`. Firing it on every local `async function` call flags `return`, `Promise.all`, and `.then`.

## Part 2 — Directional Decisions

**1. What to build, what to cut**

`llp/current/` has 13 documents, including this draft. Two slots remain before something from the 0016 series is archived. One sub-RFC, not a fan-out.

Build that RFC around the harness holes:

- Chunked `artifactGet`.
- Checkpoint export and import as a manifest plus host rehydration, fixing the IBS0 drop.
- `resumeRun` from the host’s existing tool transcript.
- `bindings` on `describeResult` and `runResult`.
- A 0-fuel `check` that returns the diagnostics `prepare` already computes, plus declared bindings, without inserting a `prepared_turns` entry.
- Closed-world unbound-identifier errors with a suggestion.

Add Linux aarch64 seccomp, PDEATHSIG, and `RLIMIT_MEMLOCK=0` only if Graviton workers are a real deploy. That can be the same RFC’s sandbox section.

Cut or defer:

- macOS Seatbelt, `sandbox-exec`, `PT_DENY_ATTACH`, and any new level that claims confinement.
- A general BPF verifier.
- `effectIntent` / `effectOutcome` frames.
- Artifact bytes inside the IBS0 JSON envelope.
- A guest `progress()` / `emit()` hook.
- `const` propagation and structural TypeScript checking.
- A curated prelude kit.
- `putModules` / `getModule` / `listModules`. `describe` already lists workspace paths.
- Re-exposing `emit_dts` and the environment card.

Prelude export metadata is a small `ibex3c` plus `PreludeModule` change. Ship it in that same RFC. A second current document is the wrong price.

**2. OS sandbox**

Linux: one program builder. Arch tables are integer constants (`AUDIT_ARCH_*` and syscall numbers), shared by the installed filter and by tests. Jumps come from labels, so the `jf = 7` sites cannot drift. A small interpreter asserts arch-mismatch kill, x32-style high-number kill on x86_64, `execve`/`ptrace` kill, `mmap`/`mprotect` with `PROT_EXEC` returning `EPERM`, a clean `prot` allowing, and default `EPERM`. Run the existing `--selftest` on aarch64 before calling the port done. Stage 1 sets `PR_SET_PDEATHSIG(SIGKILL)` and, if the parent is already gone, exits. Set `RLIMIT_MEMLOCK=0`. Leave `RLIMIT_FSIZE` alone. `write` is on the allowlist and a redirected stdout is a regular file.

macOS: honest `posix-basic` under `auto` (fd close, env scrub, `RLIMIT_CORE=0`, `RLIMIT_NOFILE=0`). `strict` keeps returning the error it returns today. Say that in `sandboxOsLevel` and stop.

**3. Durable worker and artifacts**

`artifactGet` is host-only and chunked under the 8 MiB frame cap. Return bytes with `taintMaskHex`, `guestReadable`, media type, and sha256. The host is the policy authority, including for sealed and tainted handles. The guest digest oracle stays as it is.

Checkpoint export writes the IBS0 envelope plus a manifest of handle id, sha256, byte length, media type, taint, and `guestReadable`. It does not write payloads. Import restores those same handle ids, then accepts bytes only through `artifactPut` / a rehydrate batch from the host. Guest-created artifacts the host has not fetched must be `artifactGet`’d first. If the restored heap references a handle whose bytes were not rehydrated, import fails closed. A dangling `ArtifactRef` is worse than a refused restore. In-memory `checkpoint` / `rollback` stay the fast path and already retain the store.

`resumeRun` takes the source (or `preparedId`), `input`, and the ordered outcomes the host kept from `toolCall` / `toolResult`, keyed by `idempotencyKey`. That is `eval_resuming`. The SDK journals those frames as they happen. The worker does not need a write-ahead frame of its own: if it dies before `toolCall` is flushed, the effect has not run. If it dies after, the host has the key and the result. Re-executing the turn against that ledger is the right cost. Realm reset is already the cheap operation this VM is built around. Export is for session bindings and heap you do not want to recompute, not for consensus inside one turn.

Keepalive stays off the guest. While a host tool is in flight the orchestrator already knows the turn is alive. For pure compute, the existing stdout thread can emit a `tick` with `runId` and phase. Last-known fuel updates when Rust regains control at a tool boundary.

**4. Preflight sweet spot**

Ship these, and stop:

- Unbound identifier → error, except `typeof`. Suggest a near name from the closed set. This is the high-value LLM bug, and strict mode blocks the turn before tools run.
- Keep today’s literal-argument checks: unknown tool, arity, schema, and missing `await` when a `tools.*` promise is used as a value.
- Extend that await warning only to a local or imported `async function` whose promise is likewise consumed as a non-promise. `return`, `Promise.all`, and `.then` stay quiet.
- `check` runs that analysis at 0 fuel and returns diagnostics plus declared bindings. It does not enter `prepared_turns`.

Do not propagate `const` objects. Do not check annotations, interfaces, or generics. Tool-name typos are already `E_UNKNOWN_TOOL`.

**5. Preludes**

`ibex3c` should emit a companion declaration from the same Oxc parse as the `.ibc`, by reprinting exported names and the author’s explicit type-annotation text. No inference and no checking. `PreludeModule` gains that text (and the export name list). `emit_dts` splices it in, so `describe` stays in sync with the bytes that actually run. The environment card is capped near 1,600 bytes, so it lists prelude names only.

Ship zero built-in helper preludes. CSV, diff, templates, and stats are a standard library: versioning, prompt size, and a security review for each helper. Embedders who want one compile a prelude. The format is the product.

**6. Wild cards**

1. **Liveness `tick` frames from the stdout thread** while a run is in `compute` or blocked in the bridge. No guest API, no `dispatch.c` change, no new crate. Watchdogs stop killing long pure turns, and UIs get a phase without parsing `console.log`.

2. **Default effectful snippets through `plan`, then `run`.** `plan` already uses `EffectMode::StageDryRun`, stages `Effect` and `Idempotent` tools without calling the host, returns `stagedEffects`, and rolls back. That preview is the commit the model should see before any host tool runs. Code after the first staged call executes against a fake `{staged:true}` result, so this is an effect list, not a proof the rest of the turn is clean. It covers the runtime-order failures closed-world preflight will still miss. Python `plan()` should take `input` the way `run()` does.

3. **Put `bindings()` on `describeResult` and `runResult`.** It already walks `__ibex$scope` without running getters, Proxies, or `toJSON`. Stateful sessions persist `const` / `let` / `function` / `class`, and today the model cannot see them except by guessing. This is the introspection hole. `emit_dts` is not.
