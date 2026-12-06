# Seat 1 (Neon) — Pass B Code-Verified Architectural Review (`LLP 0015` & `0015.000`–`0015.005`)

Every finding below was cross-checked directly against `HEAD` (`94bf5b7`) on disk. Overall architecture is strong and respects `rules/RULES.md` / `rules/NOT-DOING.md` (0 `dispatch.c` instructions, 0 new external crates — note `libc = "0.2"` is already in `Cargo.lock` via `crates/ibex-heap/Cargo.toml:9` and `crates/ibex-repl/Cargo.toml:25`, `llp/current/` is `11 / 15`). However, **all 6 sub-RFCs have concrete code mismatches or semantic traps** that would break tests, silently violate invariants, or force mid-implementation redesign if not fixed in the specs first.

## Summary Verdicts

| Doc | Verdict | Top Blocking Issue(s) |
|---|---|---|
| **LLP 0015 (Umbrella)** | **APPROVE WITH REVISIONS** | §1 shared-crate edit list omits `HandleTable` `#[derive(Clone)]` (`handle.rs:62`), `typed_array.rs:1409` `FLAG_HOST_ARENA` guard (`0015.004` §2.4), and `resolver.rs:607` `E_RESOLVE` diagnostics (`0015.001` §2.4). Cross-RFC enum/struct drift (`EffectClass`, `ToolOutcome`, `ToolMeta`, `AgentTurnReport`). |
| **0015.000** | **APPROVE WITH REVISIONS** | `try/finally` scope writeback is **invalid JS** (`const`/`let` block-scoped to `try`, TDZ overwrites thrown error, `OutOfFuel` skips `finally`); `RealmTemplate` has no `to_ibs0_bytes()` and `IBS0` drops `root_value`; `line_offset` leaks into imported workspace modules; `lockdown_intrinsics()` leaves `globalThis` unfrozen. |
| **0015.001** | **APPROVE WITH REVISIONS** | `compile_module_graph` does not exist (`compile_with_resolver`); `resolver.rs:607` emits empty `diagnostics: []` on `ResolveError`; `compression.rs:79-114` decompresses into unbounded `Vec<u8>` (zip bomb OOMs Rust before fuel/heap check); `install_compression` pulls in `web-fetch` globals; `lockdown_web_core` leaves `globalThis` unfrozen. |
| **0015.002** | **APPROVE WITH REVISIONS** | §2.1 macrotask rule deadlocks/starves virtual timers racing pending async tools (contradicts Test #1); `ToolHandler` returning `ToolOutcome::Async(Value)` already started I/O so `max_in_flight` cannot queue it; `EffectClass` variant names don't exist (`ReadOnly`/`Write`/`External` vs `Pure`/`Read`/`Idempotent`/`Effect`); `EffectLedger` read-cursor & async-Promise replay underspecified. |
| **0015.003** | **APPROVE WITH REVISIONS** | `CapTable::revoke` throws non-`FLAG_CAP_DENIED` `TypeError` and permanently breaks `capture_realm_template` (must gate via `ToolRuntimeState`); static manifest misses `globalThis["tools"]` (Test #1), destructuring, and `tools.$describe` whitelist; OOM census must guard `!vm.heap.is_corrupt()`. |
| **0015.004** | **APPROVE WITH REVISIONS** | `tools.upload({ file: ref })` collapses `OpaqueHandle` to `{}` in `js_to_json` (and JSON sentinel would be forgeable — must extract out-of-band); `ToolOutcome::Slab(TypedSlab)` lacks `TypedSlabSchema`; `HandleTable<T>` is not `Clone`; `FLAG_HOST_ARENA` `ArrayBuffer` guard is missing in `typed_array.rs:1422` (real bug) and untestable via public APIs. |
| **0015.005** | **APPROVE WITH REVISIONS** | `vm.run_module` **destroys** the paused stack on `InterruptKind::Pause` (`vm.rs:1034`) — must use stepped APIs; `ApprovalGate` parking on `HostPromise` breaks sync (`is_async: false`) tools; `--sandbox-os` calls `env::remove_var` **after** `thread::spawn` (UB in Rust 2024!), lacks reader-thread ready barrier before `RLIMIT_NOFILE=0`/`seccomp(TSYNC)`, and misses `pkey_mprotect`/`memfd_create`; NDJSON mixes `call_id` vs `callId`. |

---

## Cross-Cutting Code Mismatches (Fix Across All 6 RFCs)

1. **`EffectClass` enum names (`crates/ibex-agent/src/tools.rs:21-32`):** Real variants are `Pure`, `Read`, `Idempotent`, `Effect`. RFCs `0015.002` (§2.4), `0015.003` (§2.2, §3), and `0015.005` (§1, §2.2, §3) use nonexistent `ReadOnly`, `Write`, `External`. Align all RFCs to `Pure | Read | Idempotent | Effect` (or explicitly spec a pre-1.0 rename).
2. **Struct/field name drift:**
   - `AgentTurnReport` (`sandbox.rs:141`: `result_json`, `result_summary`, `result_replay`) is called `AgentTurnResult` (`value_json`, `value_text`, `value_shape`) in `0015.000`–`0015.005`.
   - `ToolMeta.forbids_taint` (`tools.rs:66`) is called `ToolMeta.blocked_taint_mask` in `0015.004` (§2.1, §3).
   - `ToolOutcome::Sync(JsonValue)` / `ToolOutcome::Async(Value)` (`tools.rs:90-98`) are called `ToolOutcome::Json(JsonValue)` / `ToolOutcome::Async(HostPromise)` in `0015.004` §2.3.
3. **Umbrella §1 shared-crate edit inventory (`llp/0015-agent-vm-remaining-gaps.research.md:16-20`):** Lists 4 edits, omitting: `crates/ibex-seam/src/handle.rs:52,62` (`#[derive(Clone)]` on `SlotEntry`/`HandleTable`), `crates/ibex-vm/src/typed_array.rs:1422` (`FLAG_HOST_ARENA` check in `transfer()`), and optionally `crates/ibex-compile/src/resolver.rs:239,607` (`CompileDiagnostic` on `ResolveError`). Update §1 so the scope fence stays 100% honest.

---

## Detailed Per-RFC Findings

### 1. `LLP 0015.000` — Snippet Core, Fast Checkpoints & `PreparedTurn` (`APPROVE WITH REVISIONS`)

1. **JS Semantic Bugs in §2.3 Stateful Session Scope (`try/finally` + TDZ + Fuel Stop + Closures):**
   - **Block-scope syntax/runtime failure:** Wrapping top-level `const x = 1; let y = 2;` inside `try { ... } finally { __ibex_scope.x = x; __ibex_scope.y = y; }` fails immediately because `const`/`let`/`class` are block-scoped to `try` and not in scope in `finally`!
   - **TDZ & exception clobbering:** Even if hoisted to `let x, y;` before `try`, a throw before `y` runs writes `undefined` over Turn 1's `__ibex_scope.y`, and any TDZ `ReferenceError` inside `finally` replaces the original thrown error.
   - **False fuel-stop claim:** `OutOfFuel`, `DeadlineExceeded`, `Interrupted`, and `Oom` unwind dispatch without running JS `finally` (`crates/ibex-vm/src/fuel.rs:668-724`), so `finally` does NOT preserve bindings on fuel stops.
   - **Closure/mutation desync:** Copying persisted bindings into a local `let count = __ibex_scope.count;` breaks Turn-1 closures that mutate `count`, and writing back in `finally` clobbers any mutation made through a Turn-1 closure during Turn 2!
   - **Cleaner fix:**
     - Export an async function **`export default async (__ibex_scope, input) => {\n...\n}`** (NOT an IIFE) and call it from Rust via `vm.call_value_stepped(default_fn, Value::UNDEFINED, &[scope_val, input_val])` — solves BOTH private `__ibex_scope` injection AND `PreparedTurn` lexical `input` with zero `globalThis` exposure!
     - Root `__ibex_scope` in **`vm.web_slot(3)` / `vm.set_web_slot(3, scope_obj)`** (`crates/ibex-vm/src/host.rs:639-645`). Verified: `ibex-web-core` only uses slots `0, 1, 2` (`crates/ibex-web-core/src/lib.rs:62-66`), and slot `3` is **already GC-traced (`vm_config.rs:299`), `RealmTemplate`-relocated (`realm_template.rs:107,572,743,912`), `IBS0`-persisted (`snapshot.rs:578`, `snapshot_restore.rs:290,389`), and unreachable from guest JS**! (Do NOT key `vm.roots.host_slots` on `global_obj` — `web_apis.rs:264-267` already occupies that key, and `IBS0` does NOT persist `RealmTemplate::root_value` at `snapshot_restore.rs:378-425`!)
     - For binding persistence: emit **eager** `__ibex_scope.<name> = <name>;` immediately after each top-level declaration/destructuring/function/class statement (so partial progress survives both `throw` AND `OutOfFuel`, never clobbers unexecuted declarations, and preserves `const` immutability + Turn-1 closure capture as required by Test #4!), and for unbound references to existing session bindings that are assigned (`x = 5`), rewrite LHS/reads to `__ibex_scope.x` (or import read-only via `const x = __ibex_scope.x` when never assigned in the turn).
2. **`Checkpoint::to_ibs0_bytes(&self)` Cannot Run Without a `Vm` & Geometry Metadata (§2.5):**
   - Verified in `crates/ibex-vm/src/realm_template.rs:83-167`: `RealmTemplate` has NO `to_ibs0_bytes()` method; `save_snapshot_with_prelude_caps` (`snapshot.rs`) requires `&mut Vm`.
   - `Checkpoint::to_ibs0_bytes(&self)` must either boot a temporary `Vm::from_template_with_caps(&self.template, cfg, dummy_bindings)` and call `save_snapshot_with_prelude_caps`, OR take `&mut Vm` / add a serializer. Crucially, `restore_snapshot_with_caps` enforces exact heap geometry (`snapshot_restore.rs:366`: `vm.heap.old_start_for(old_in_b) != saved_old_start`), so `Checkpoint` MUST retain `max_heap_bytes` (not `tmpl.min_heap_bytes()`) and `WebCoreProfile` (for `external_natives`) to produce a compatible `IBS0` blob!
3. **`CompileOptions::line_offset` Traps Across `compile_with_resolver` & Hoisted Imports (§2.2):**
   - `compile_module_with_exports` (`crates/ibex-compile/src/lib.rs:236`) calls `compile_with_resolver` (`crates/ibex-compile/src/resolver.rs:115, 165`), which creates `LineIndex::new` at `resolver.rs:230, 462, 887`, `limits.rs:162, 223`, and manual line counting at `limits.rs:253`.
   - **Multi-module bug:** `CompileOptions::line_offset` MUST apply **only to the entry module** (`importer_id.is_none()` in `load_resolved`, `mod_idx == new_entry` in `compile` — matching `resolver.rs:882` for `source_map`), otherwise imported `./util.ts` files (`0015.001`) get all line numbers shifted by `-1`!
   - **`extract_source_line` bug:** `limits.rs:235` calls `extract_source_line(source, line)` with the shifted `line` on the wrapped `source` -> returns the wrong line unless using raw source or unshifted line.
   - **Multi-line hoisted `import`s:** Collapse hoisted imports + `export default async (__ibex_scope, input) => {` onto a **single line 0** (`line_offset = 1`) and replace each removed `import` span in the body with an equal number of `\n` characters so every subsequent user line stays 1:1 exact!
4. **`Object.isFrozen(globalThis)` Mismatch (Test #4 vs `HEAD`):**
   - `vm.lockdown_intrinsics()` (`crates/ibex-vm/src/vm.rs:825-827`) calls `lockdown_intrinsics_with_options(false)` -> `Object.isFrozen(globalThis)` is **`false`**!
   - Existing `crates/ibex-agent/tests/agent_integration.rs:141, 190-240, 388-427` write `globalThis.counter = ...` and `globalThis.saved = ...`. Explicitly decide: either call `lockdown_intrinsics_with_options(true)` (and migrate those integration tests to lexical `let`/`const` bindings) or expose `freeze_global_this: bool` on `AgentSandboxConfig` (default `true` for security, or `false` if keeping compat).

---

### 2. `LLP 0015.001` — Web Core Globals, AOT Preludes & Virtual Workspace (`APPROVE WITH REVISIONS`)

1. **Zip-Bomb OOM Bypass in `compression.rs` (§2.1):**
   - Verified in `crates/ibex-web-core/src/compression.rs:57-125, 212-222`: `GzDecoder::new(Vec::new())` (and Zlib/Raw) calls `w.write_all(chunk)` into an **unbounded `Vec<u8>`** before returning `out` to `dispatch`! Checking `out_len` or `max_heap_bytes` *after* `write_chunk()` lets a 10 KB zip bomb allocate gigabytes in Rust and OOM-kill the process.
   - **Fix:** Replace `Vec<u8>` inside `StreamCodec` with a `BoundedWriter { buf: Vec<u8>, remaining: usize }` whose `Write::write` fails immediately with `ErrorKind::OutOfMemory` when `remaining` (derived from `vm.heap.max_heap_bytes` minus current heap usage) is exceeded, AND charge `vm.charge_runtime_fuel` BEFORE & AFTER each chunk. Also remember `compression.rs:206` calls `vm.abort_hooks.inc_live_resources()` — unclosed `CompressionStream`s block `checkpoint()` via `!vm.abort_hooks.is_empty()` (`realm_template.rs:433`, `sandbox.rs:516`); document this clearly and test cleanup on turn failure/abort!
2. **PBKDF2 Preemption Under `fuel_budget = u64::MAX` + Deadline/Interrupt (§2.1):**
   - Verified `vm.charge_runtime_fuel` exists (`crates/ibex-vm/src/fuel.rs:160`) and sets `DISPATCH_BUDGET` so `InvokeExternalNative` (`builtins.rs:92` -> `slow.rs:37-46` `settle_slow_call`) turns `Err(Value::UNDEFINED)` into an uncatchable `BudgetExceeded` stop!
   - **Trap:** Charging `vm.charge_runtime_fuel(iters)` *once* before `pbkdf2::pbkdf2` works when `fuel_budget < iters`, **but if `fuel_budget == u64::MAX` with a wall-clock `timeout` or `InterruptHandle::Abort`**, `pbkdf2_derive_bits` (`subtle_crypto.rs:774`) still blocks the thread for seconds without polling deadline/interrupt! Fix: cap/chunk PBKDF2 iterations (or check `vm.charge_runtime_fuel` every 4,096 iterations inside the PBKDF2 loop).
3. **`lockdown_web_core` Leaves `globalThis` Unfrozen & `install_compression` Installs `web-fetch` Globals (§2.2):**
   - `crates/ibex-web-core/src/lib.rs:313-318`: `lockdown_web_core(vm)` passes `freeze_global_this = false` -> **Test #1 (`Object.isFrozen(globalThis)`) will fail** unless `lockdown_web_core_with_options(&mut vm, true)` is called!
   - `crates/ibex-web-core/Cargo.toml:13` + `compression.rs:252-255`: `install_compression` calls `install_web_fetch(vm)`, which installs `Headers`, `Blob`, `File`, `FormData`, `ReadableStream`, `WritableStream`, `TransformStream`, `Request`, `Response` (`web_fetch_data.js:558-561`, `web_fetch_http.js:673-674` — verified NO `globalThis.fetch`!). Update §2.2 `WebCoreProfile` docs and generated `.d.ts` accordingly.
   - Verified positive: `AbortSignal.timeout(ms)` (`web_core_classes.js:456-460`) looks up `setTimeout` dynamically, and `crypto.getRandomValues`/`randomUUID` (`subtle_crypto.rs:650,659`) route through `vm.host_random_bytes` -> `HostRng::rng_fill_bytes` (`host.rs:154-183, 1031`) -> `ReplayEvent::RngDraw`.
4. **Workspace API & Empty `CompileDiagnostic` on `ResolveError` (§2.4):**
   - There is no `compile_module_graph` in `ibex-compile`; the real API is `ibex_compile::compile_with_resolver(entry, &mut resolver, &opts)` (`crates/ibex-compile/src/resolver.rs:115`), which outputs a single bundled `.ibc` run via `vm.run_module` / `vm.run_module_stepped`.
   - **Test #5 trap:** When `ModuleResolver::resolve` returns `Err(ResolveError)`, `resolver.rs:239, 563, 607` wraps it with `CompileError::new(...)`, leaving **`CompileError.diagnostics` EMPTY**! Either populate a structured `CompileDiagnostic` (`code: "E_RESOLVE"`, `line`, `col`, `source_line`) in `resolver.rs:239,607`, OR validate workspace specifiers in `ibex-agent`'s Oxc pre-flight pass.

---

### 3. `LLP 0015.002` — Unified Async Driver, Causal Replay & Durable Turns (`APPROVE WITH REVISIONS`)

1. **Macrotask Scheduling Rule Contradicts Acceptance Test #1 (§2.1):**
   - §2.1 step 2 states: *"If any host async replies are ready (or blocking for next reply when no timers are due yet), settle one reply... Otherwise if a virtual timer is due (or next virtual timer advances `now_ms`), fire one timer."*
   - **Bug:** Virtual time (`driver.rs:316`) only advances when a timer fires. In `Promise.race([tools.a(), tools.b(), sleep(50)])` (Test #1), after `B` settles, `A` is still pending and `sleep(50)` has `due_ms = now + 50 > now` ("no timers are due yet"), so the rule **blocks forever waiting for `A` and never fires the timer before `A`** — making Test #1's `["B", "B.child", "timer", "A", "A.child"]` impossible!
   - **Fix:** When BOTH pending async tools AND future virtual timers exist, pass `wait_deadline = min(turn_deadline, wall_now + Duration::from_millis(next_timer.due_ms - virtual_now_ms))` to `host.recv_next(...)` (or provide an explicit deterministic policy enum: e.g. `VirtualTimerRace::WallBounded` vs `VirtualTimerRace::FireWhenIdle`). On `recv_next` timeout (at the timer's `Δ ms`), advance `virtual_now_ms` to `due_ms`, emit `TimerFire { seq, at_tick, ... }`, and fire the timer! Replay obeys the exact recorded `at_tick` sequence regardless of wall time.
2. **`ToolOutcome::Async(Value)` Breaks `max_in_flight` Queueing, `ApprovalGate`, and `EffectLedger` (§2.1, §2.2):**
   - In `crates/ibex-agent/src/tools.rs:97, 463-514` and `ibex3-agent.rs:393-422`, the `ToolHandler` creates the `HostPromise` and immediately dispatches external I/O *inside* `(handler)(vm, json_arg)` before returning `ToolOutcome::Async(js_promise)`.
   - Therefore a driver loop cannot cap concurrency at `max_in_flight: 32` (and `0015.005` cannot intercept/override args before dispatch) unless **the registry/driver owns `HostPromise` creation and queues `AsyncCallRequest` before calling `AsyncToolHost::submit()`**!
   - **Fix:** Separate async tool registration (`ToolRegistry::register_async` or `ToolHandler::Async` dispatched via `AsyncToolHost`) so `ToolRegistry::make_callback` checks policy/taint/grants/`EffectLedger`/`ApprovalGate`, creates `(js_promise, host_promise) = vm.create_host_promise(turn_id)`, and enqueues `AsyncCallRequest` into the driver's FIFO `max_in_flight` queue instead of launching I/O eagerly inside the `CapCallback`.
3. **Replay Payload Losslessness & `EffectLedger` Edge Cases (§2.3, §2.4):**
   - Explicitly specify that `SyncCapReturn.value` and `PromiseSettle.value` remain lossless **`ReplayValue`** (`replay.rs:65`), extended with `Artifact` / `Slab` variants so `ToolOutcome::Bytes`/`Slab`/`Artifact` (`0015.004`) don't hit the 65k JSON node wall (`replay.rs:28`) or lose `-0`/`NaN`/`BigInt`.
   - `JsonValue::Object` is a `BTreeMap` (`json.rs:62`), so canonical `to_json_string()` -> `sha256_hex` is deterministic — specify that explicitly for `args_sha256` (note: `-0.0` normalizes to `0` at `json.rs:169`, which matches JSON).
   - **`EffectLedger` cursor when `replay_reads == false` (§2.4):** Clarify whether `EffectLedger.entries` records ALL calls or only non-`Read`/`Pure` calls; if only `Effect`/`Idempotent` calls are stored (simpler and avoids spurious divergence when a live read happens to reorder!), match prefix entries strictly against `Effect`/`Idempotent` invocations, and when replaying a `Committed` async (`is_async == true`) write, return an **already-resolved JS `Promise`** (matching `tools.rs:421-432`). Also define explicitly when `EffectReceiptStatus::Indeterminate` is recorded (any `Effect` async call submitted to `AsyncToolHost` whose turn stopped via timeout/abort/OOM/fuel before `PromiseSettle`).

---

### 4. `LLP 0015.003` — Static Capability Manifest, Pre-Flight, Scaling & `TurnTrace` (`APPROVE WITH REVISIONS`)

1. **`TurnGrantPolicy::Manifest` Must NOT Revoke `CapSlot`s in `CapTable` (§2.1):**
   - Verified in `crates/ibex-vm/src/cap_table.rs:531-532`: `invoke_host_cap` on a revoked slot throws a plain `TypeError("Capability has been revoked")` **without `FLAG_CAP_DENIED`** (`is_cap_denied() == false` — fails Test #1!), AND revoking a prelude `CapSlot` is irreversible and causes subsequent `capture_realm_template_with_prelude_caps` (`realm_template.rs:222`) and `save_snapshot_with_prelude_caps` (`snapshot.rs:192`) to FAIL!
   - **Fix:** Enforce `TurnGrantPolicy::Manifest` via `ToolRuntimeState.allowed_tools: Option<HashSet<String>>` checked at the top of `ToolRegistry::make_callback` (`tools.rs:358`), returning `vm.make_cap_denied_error("manifest_denied", &meta.name, ...)` (which DOES set unforgeable `FLAG_CAP_DENIED` and keeps prelude `CapSlot`s intact across turns/checkpoints!).
2. **Static Manifest Escape Analysis Holes (§2.1 vs Test #1):**
   - Walking only unbound references to `tools` **misses `globalThis["tools"]["admin"]["wipe"]()`** (Acceptance Test #1!), `globalThis.tools.admin.wipe()`, `const g = globalThis; g.tools...`, `const { db } = tools` (destructuring), and passing a namespace object `const d = tools.db; d[k]()`.
   - **Fix:** Walk unbound references to **both `tools` and `globalThis`** (flagging `open = true` on any escaping `globalThis`, computed `globalThis[...]`, destructuring of `tools`/`globalThis`, or escaping intermediate namespace `tools.ns`), and explicitly whitelist **`tools.$describe`** in both manifest extraction and pre-flight validation so `tools.$describe("db.")` isn't flagged as an unknown tool or blocked under `grant: Manifest`!
3. **`ProfilerSink` & OOM Heap Retainer Attribution Verified (`inspect_hooks.rs`, `slow.rs`):**
   - Verified `slow.rs:64-66` calls `vm.notify_profiler_slice_refill()` BEFORE checking `fuel_remaining_u64 == 0`, so `AgentFuelProfiler` implementing `ProfilerSink` (`inspect_hooks.rs:65`) works deterministically even on short turns with zero `dispatch.c` edits.
   - For OOM retainer attribution (§2.4): reuse **`Vm::visit_heap_graph(false, &mut visitor)`** (`inspect_hooks.rs:344` — BFS with `collect_first = false`, zero GC allocs!) instead of writing a new heap walker, reading shape keys from `vm.shapes.own_keys_in_order(shape_id)` (`shape.rs:292`) for `HeapNodeRef::Cell(ptr)` `ObjectCell`s, and **guard on `!vm.heap.is_corrupt()`** (for `OomSource::CorruptGc`, skip heap walk safely and report corrupt-GC stop context).
4. **Dotted Namespace Registration (`tools.rs:306-312`):**
   - Currently `ToolRegistry::register` rejects `.` in tool names (`c.is_ascii_alphanumeric() || c == '_' || c == '$'`). When relaxing for dotted namespaces (`tools.fs.read`), validate each `.`-separated segment as a valid JS identifier, reject leading `$` (reserving `tools.$describe`), reject empty/duplicate segments and prefix collisions (`fs` vs `fs.read`), and freeze EVERY intermediate namespace object (`freeze_intrinsic`) as well as `globalThis.tools`!

---

### 5. `LLP 0015.004` — Opaque Artifacts, Taint Redaction & Seam Bridge (`APPROVE WITH REVISIONS`)

1. **CRITICAL SECURITY & FUNCTIONALITY BUG — `tools.upload({ file: ref })` Bridge (`tools.rs:338-356` + `handle.rs:236-271`):**
   - `mint_opaque_handle_js` (`crates/ibex-seam/src/handle.rs:238-271`) stores `OpaqueHandleId` in 4 **hidden reserved slots** with zero JS-visible properties (`own_keys_in_order` is empty).
   - Passing `{ file: ref }` through `js_to_json` (`crates/ibex-agent/src/json.rs:573-610`) silently turns `ref` into **`{}`**!
   - **Anti-forgery requirement:** Do NOT merely serialize `ref` into a JSON object `{"$artifact": "..."}` inside `JsonValue`, or a hostile guest can pass literal `{ file: { "$artifact": "..." } }` to forge an arbitrary handle! Instead, walk `raw_arg` BEFORE `js_to_json`, calling `read_opaque_handle_js(vm, brand, val, Some(ARTIFACT_TAG))` on every `ObjectCell`:
     - Extract authentic handles into a separate, unforgeable out-of-band map `Vec<(String /*json_path*/, ArtifactId)>` (passed alongside `JsonValue` in `ToolCallInput` / NDJSON `tool_call` `artifacts` side-field),
     - Check every extracted artifact's `entry.taint_mask` against `meta.forbids_taint` (throwing `FLAG_CAP_DENIED` on violation even when session `taint_mask == 0`!),
     - Define an explicit JSON Schema marker (e.g. `{ "type": "object", "x-ibex-artifact": true }`) so `validate_json_schema`, `0015.003` pre-flight, and `emit_dts` (`ArtifactRef`) all agree!
2. **`ToolOutcome::Slab(TypedSlab)` Cannot Materialize Without a Schema (§2.3):**
   - Verified in `crates/ibex-seam/src/slab.rs:345, 621-698`: `TypedSlab` stores only `schema_id: u64`, row bytes, and string pool — NOT field names/types. `TypedSlab::materialize_range_to_js(vm, &reg, range)` requires a `RegisteredSlabShape` created by `schema.register_in_vm(vm)`.
   - **Fix:** Change to `ToolOutcome::Slab { slab: ibex_seam::TypedSlab, schema: Arc<ibex_seam::TypedSlabSchema> }` with a per-VM `HashMap<u64, RegisteredSlabShape>` cache cleared on `reset_from_template` / `rollback`.
3. **`HandleTable<T>` Lacks `Clone` for `Checkpoint` / `fork()` (§2.1):**
   - Verified in `crates/ibex-seam/src/handle.rs:52-67`: neither `SlotEntry<T>` nor `HandleTable<T>` derives `Clone` (and `HandleTable` has no snapshot/restore API).
   - **Fix:** Add `#[derive(Clone)]` to `SlotEntry<T>` and `HandleTable<T>` alongside `OpaqueHandleBrand::from_shape_id(u32)` in `crates/ibex-seam/src/handle.rs` (3 lines; add to `LLP 0015` §1 list). Verified `IBS0` compatibility: `crates/ibex-vm/src/snapshot.rs:1161-1178` validates `ObjectCell` with `brand.shape_id` and 4 inline `Smi` slots cleanly!
4. **`FLAG_HOST_ARENA` `ArrayBuffer.prototype.transfer()` Audit (§2.4 & Test #6):**
   - Verified real bug at `crates/ibex-vm/src/typed_array.rs:1422-1461`: `AB_OP_TRANSFER` never checks `FLAG_HOST_ARENA` and ignores `detach_array_buffer`'s `Result` (`let _ = ...`), and `host.rs:924` doesn't reject `FLAG_HOST_ARENA` either.
   - **Note:** Currently on `HEAD`, `FLAG_HOST_ARENA` is ONLY ever set on `StringExternalCell` (`ibex-heap/src/lib.rs:101,506,586`), never on `ArrayBufferCell` — so Test #6 must live as a unit test inside `crates/ibex-vm` (where it can construct a synthetic `FLAG_HOST_ARENA` `ArrayBufferCell`), and `typed_array.rs` must be listed in `LLP 0015` §1's shared-crate edits.

---

### 6. `LLP 0015.005` — `AgentPool`, Approvals, `Pause`/`Resume`, Worker v1 & `--sandbox-os` (`APPROVE WITH REVISIONS`)

1. **CRITICAL BUG — `InterruptHandle::Pause` Destroyed by `vm.run_module` (§2.2):**
   - Verified in `crates/ibex-vm/src/vm.rs:1017-1038`: `vm.run_module(ibc)` delegates to `run_module_stepped`, and on `RunOutcome::OutOfFuel` (including `PauseReason::Interrupt`!) **immediately clears microtasks and destroys the paused call stack (`self.clear_paused_turn()`)**, returning `Err(VmError::BudgetExceeded)`! And `vm.call_value` / `vm.drain_microtasks` run with `allow_pause_active == false` so `InterruptKind::Pause` is ignored (`interrupt.rs:165`).
   - **Fix:** The unified turn driver MUST execute JS using **`vm.run_module_stepped`**, **`vm.call_value_stepped`** (`fuel.rs:366, 442`), and **`vm.drain_microtasks_stepped_with_fuel`** (`host.rs:838`). On `Ok(RunOutcome::OutOfFuel)` with `vm.last_pause_reason() == Some(PauseReason::Interrupt)`:
     - Capture live `ResolvedFrame[]` via public `vm.capture_raw_stack(&mut raw)` + `vm.resolve_frame(r)` (`inspect_hooks.rs:235, 288` — note `capture_frames_resolved` at `diagnostics.rs:207` is `pub(crate)`!).
     - Emit `paused` and wait for `resume` or `abort`.
     - **Important:** Any `tool_result` arriving while paused MUST be buffered until `resume` drains the paused frame (`resolve_host_promise` refuses while `is_module_paused_or_active()`, `host.rs:786`)!
     - On `resume`: call **`interrupt.clear()`** BEFORE `vm.resume_with_fuel(0)` (otherwise `fuel.rs:325` immediately re-pauses!).
     - On `abort` while paused: call `interrupt.request_abort(); let _ = vm.resume_with_fuel(0);` (`fuel.rs:588-593` cleanly tears down `clear_paused_turn()` without making it `pub`).
     - In `ibex3-agent.rs:1129`, the stdin reader thread MUST also peek `"pause"` to call `reader_interrupt.request_pause()`, AND the async-tool wait loop must handle `"pause"` when idle awaiting a `tool_result` (not reject with `"worker is busy"` at `ibex3-agent.rs:818`)!
2. **`ApprovalGate` Breaks Synchronous (`is_async: false`) Tools (§2.2):**
   - §2.2 says any `RequireApproval` tool *"parks cleanly on a `HostPromise`."* Returning a `Promise` from an `is_async: false` tool corrupts guest code that didn't `await` it!
   - **Fix:** For `is_async == true` tools, park on a `HostPromise` (so concurrent tools/timers proceed); for `is_async == false` tools, either synchronously wait on an approval callback/channel polling `CancelToken` inside `CapCallback`, or document/enforce `RequireApproval` for async tools (and always note `ibex3-agent` registers all tools `is_async: true`, `ibex3-agent.rs:384`).
3. **CRITICAL UB & RACE BUGS in `--sandbox-os` Startup Sequence (§2.4):**
   - **Rust 2024 UB (`Cargo.toml:25`):** §2.4 Step 2 spawns the stdin reader thread, then Step 3 calls `std::env::remove_var`! In Rust 2024, `remove_var` is `unsafe fn` because mutating `environ` after spawning any thread is **undefined behavior** (data race with glibc `getenv`/thread init). **Move FD closing (>2) and `env::remove_var` BEFORE `thread::spawn` while single-threaded!**
   - **Startup barrier race:** After `thread::spawn`, wait on a 1-shot `ready_rx.recv()` sent by the reader thread right before its `read` loop (after Rust/glibc thread TLS initialization) BEFORE applying `RLIMIT_NOFILE=0` and `seccomp-bpf`.
   - **Syscall details:**
     - `SECCOMP_FILTER_FLAG_TSYNC` requires raw **`syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, SECCOMP_FILTER_FLAG_TSYNC, &prog)`** (NOT `prctl(PR_SET_SECCOMP)`).
     - Add **`pkey_mprotect`** and **`memfd_create`** (plus `shmget`/`shmat`) to the denylist so `PROT_EXEC` ban cannot be bypassed; split x86_64 vs aarch64 syscall tables cleanly (aarch64 omits legacy `open`/`fork`/`vfork`/`unlink`/`rename`/`mkdir`/`chmod`/`chown`).
     - Use `libc = "0.2"` (already in `Cargo.lock`!) under `[target.'cfg(unix)'.dependencies]` instead of hand-rolled `extern "C"` declarations (only define the few `SECCOMP_*` / `sock_fprog` constants missing from `libc`).
4. **NDJSON Wire Protocol Consistency (§2.3):**
   - `ibex3-agent.rs:410, 744` currently uses `snake_case` `"call_id"` and `"id"` for run ID, while `0015.002`/`0015.005` use `camelCase` `"callId"` and `"runId"`, and `ibex3-agent.rs:35` defaults to 4 MiB vs §2.3's 8 MiB. Standardize cleanly to `camelCase` (`protocolVersion: 1`) everywhere and update `agent_integration.rs` in the same commit (`NOT-DOING.md`: delete, don't shim). Also verify `VmPool::new` (`pool.rs:50`) vs `AgentPool` passes `agent_external_natives(profile)` into every worker's `VmConfig::external_natives` (currently `pool.rs:68-71` leaves `external_natives` empty!).
