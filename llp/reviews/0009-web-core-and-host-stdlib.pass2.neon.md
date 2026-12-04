**Pass 2 Panel Review — Neon Seat**
**Verdict:** **Not ready to implement.** The Pass 1 pivot (1B + 2A + 3A, `Headers` gated under `PROFILE_FETCH`, deterministic `HostEnv` clock, `exact:fs` and `ExactHttpHost` upgrades) is directionally right, **but five load-bearing assumptions in the revised RFC fail against the actual `ibex-vm`, `ibex-compile`, `ibex-web-core`, and `exact3` implementations.** Each must be resolved in the RFC before implementation begins.

---

### 1. Critical — Keeping the `.ibc` factory bridge in a `HostRoot` breaks `RealmTemplate`, `IbexEngine::new`, and `IBS0` snapshots
- **RFC claim (`llp/0009-web-core-and-host-stdlib.rfc.md:62, 69`):** Each `.ibc` factory returns an internal bridge object *"kept strictly inside a per-VM `HostRoot` — never exposed on `globalThis`!"*, used by `register_abort_hook`, `is_signal_aborted`, `make_immutable_headers`, and `extract_header_pairs`.
- **Actual codebase:**
  - `Vm::capture_realm_template_with_root` (`/home/ccheever/projects/ibex3/crates/ibex-vm/src/realm_template.rs:245-249`) returns `Err(VmError::Internal("cannot capture RealmTemplate with live HostRoots".into()))` whenever `live_host_roots > 0`.
  - `save_snapshot` (`/home/ccheever/projects/ibex3/crates/ibex-vm/src/snapshot.rs:309-314`) rejects any `live_host_roots > 0` with `VmError::Verify`.
  - `Exact3`'s pooled engine `IbexEngine::new` (`/home/ccheever/projects/exact3-wt-ibex3/js/ibex/src/lib.rs:93-104`) calls `ibex_web_core::install(&mut vm)` and immediately calls `vm.capture_realm_template()`, so **`IbexEngine::new` will unconditionally fail at startup** with `web-core` enabled.
  - Furthermore, `Vm::reset_from_template_with_root` (`realm_template.rs:651-653`) clears `host_roots.clear()`, `host_root_free.clear()`, and `live_host_roots = 0`, and neither `RealmTemplate` nor `IBS0` (`snapshot.rs:1417-1457`) serializes or relocates `HostRoot` entries. Even without the guard, resetting a pooled VM would wipe the bridge while leaving `globalThis.{Event,EventTarget,AbortController,performance}` alive.
- **Required fix:** Never use `HostRoot` for realm-lifetime bridges. Store them in a dedicated non-global GC-traced slot inside `Intrinsics` / `VmRoots` (visited in `VmRoots::visit_roots` at `vm.rs:295`, relocated in `realm_template.rs:611`, and serialized in `snapshot.rs`), initialized to `UNDEFINED` when `ibex-web-core` is unused.

---

### 2. Critical — JS `class` in `ibex-compile` / `ibex-vm` does NOT enforce `new`, lacks `new.target`, and compiles `super()` to `Opcode::Call`
- **RFC claim (`llp/0009-web-core-and-host-stdlib.rfc.md:17, 37, 63, 73, 100`):** Moving WebIDL classes into `.ibc` JS `class`es gives native `new` enforcement and subclassing (`AbortSignal extends EventTarget`, `CustomEvent extends Event`, `class MyTarget extends EventTarget {}`) without compiler/VM work.
- **Actual codebase:**
  - Class constructors compile to ordinary `CellKind::Closure` (`/home/ccheever/projects/ibex3/crates/ibex-compile/src/lower.rs:482`: `flags: 0`). `OP_CALL` (`/home/ccheever/projects/ibex3/crates/ibex-vm/src/dispatch_call.inc.c:136-154`) invokes any `Closure` directly without checking whether it is a class constructor.
  - `new.target` (`MetaProperty`) fails to compile (`/home/ccheever/projects/ibex3/crates/ibex-compile/src/expr.rs:329-333`: `"unsupported expression"`).
  - `#private` brand init (`builtin_private_brand_init`, `crates/ibex-vm/src/modules_rt.rs:547-558`) only rejects `!target.is_object()` (`undefined`). Consequently, **`Event.call({}, "click")`**, **`CustomEvent.call({}, "click")`**, **`EventTarget.call({})`**, **`AbortController.call({})`**, and **`Headers.call({})`** all silently succeed and stamp private brands onto `{}` instead of throwing `TypeError`. (Even bare `Event("click")` only fails accidentally if the class declares instance `#private` fields, with `"Cannot initialize private fields on a non-object"`.)
  - Crucially, `emit_super_call` and `compile_derived_empty_ctor` (`crates/ibex-compile/src/class.rs:572, 704`) invoke the parent constructor via **`Opcode::Call`**, NOT `Construct`. Simply forbidding `OP_CALL` on class constructors in `ibex-vm` without also updating `super()` compilation will immediately break `CustomEvent extends Event`, `AbortSignal extends EventTarget`, `Performance extends EventTarget`, and user `extends EventTarget` subclasses.
- **Required fix:** Explicitly specify the required `ibex-compile` + `ibex-vm` changes (class-constructor `[[Call]]` guard + `super()` constructor-call path / `new.target`) as prerequisites in the RFC, rather than assuming JS `class` already enforces `new`.

---

### 3. Serious — Cross-module `arguments.length` fails in `ibex-compile`, breaking `new Event()` arity validation
- **RFC claim (`llp/0009-web-core-and-host-stdlib.rfc.md:73`):** `Event(type, init?)` *"Enforces new ... and `arguments.length >= 1` (`TypeError` if `type` missing)"*.
- **Actual codebase:**
  - `crates/ibex-compile/src/arguments.rs:14-75` implements `arguments` via a per-`.ibc`-module `ArgsState` side-channel. Separate user `.ibc` modules cannot update `web_core_classes.ibc`'s `ArgsState` (and modules that don't reference `arguments` emit no tracking at all, `crates/ibex-compile/src/scope.rs:961`).
  - When user code in another `.ibc` module calls `new Event()`, `cur_callee !== self_fn` (`arguments.rs:55`) branches to `fallback` (`arguments.rs:66-71`), which constructs `arguments` with length `unit.params().items.len()` (**`2`** for `constructor(type, init)`), populated with `[undefined, undefined]`.
  - Thus `arguments.length >= 1` evaluates `2 >= 1 === true`, and `new Event()` silently returns an `Event` with `type === "undefined"` instead of throwing `TypeError`. (Note also that default-parameter sentinels cannot distinguish `new Event()` from `new Event(undefined)`, and rest parameters `...args` fail compilation on exported methods because `scope.rs:815-846` requires non-escaping single-arity direct calls.)
- **Required fix:** Do not depend on JS `arguments.length` across `.ibc` modules — either expose true VM call `argc` (or cross-module `ArgsState` / builtin) or validate arity on a VM/native entry boundary.

---

### 4. Serious — Calling a JS bridge closure from `register_abort_hook` / `is_signal_aborted` violates their `&Vm` Rust signatures and re-enters JS during `HostCap` dispatch
- **RFC claim (`llp/0009-web-core-and-host-stdlib.rfc.md:69`):** `ibex_web_core::register_abort_hook(vm, signal, hook)` and `is_signal_aborted(vm, signal)` *"call the private internal bridge helper rooted per-VM to validate `#private` brand and read `(aborted, signal_id)` cleanly (preserving the existing public Rust API signature!)."*
- **Actual codebase:**
  - Both `register_abort_hook(vm: &Vm, signal: Value, hook: AbortHookFn)` (`crates/ibex-web-core/src/abort.rs:81-85`) and `is_signal_aborted(vm: &Vm, signal: Value) -> bool` (`abort.rs:114`) take **`&Vm`**, not `&mut Vm` (and `crates/ibex-web-core/tests/web_core.rs:208-228` calls them with `&vm`).
  - `Vm::call_value` (`crates/ibex-vm/src/vm.rs:1171`), pushing GC roots, creating call frames, and lazy verification all require **`&mut Vm`**. Calling a JS bridge closure is impossible while preserving the `&Vm` signature.
  - Even if changed to `&mut Vm`, re-entering JS bytecode inside `enqueue` (`exact3/js/ibex-session/src/caps.rs:193-197`) during `HostCap` dispatch (`fetch`/`exact:fs`) consumes user `fuel_budget`, risks `BudgetExceeded` / `OOM` (`enter_closure_in`), and makes `is_signal_aborted -> bool` fallible under tight fuel budgets.
- **Required fix:** Have Rust create/hold the `AbortSignal` `#private` brand `WeakMap` (or native internal table) and pass it into the `.ibc` factory via `bridge`, so `is_signal_aborted` / `register_abort_hook` inspect the brand directly via `collections::map_get(vm, brand_ptr, signal)` using **`&Vm`** with zero JS reentry or fuel consumption.

---

### 5. Serious — `WeakMap` `#private` brand storage leaks monotonically and scans linearly (`O(N)`), breaking `RULES.md` memory and Hermes speed budgets in long-lived `IbexSession`s
- **RFC claim (`llp/0009-web-core-and-host-stdlib.rfc.md:63`):** Moving `Event`, `CustomEvent`, `EventTarget`, `AbortSignal`, `AbortController`, and `Headers` onto `#private` fields works *"natively"* on `ibex-compile`'s `WeakMap` brand lowering (`LLP 0006.005`).
- **Actual codebase:**
  - Every constructed instance inserts `(instance, private_record)` into the class's brand `WeakMap` (`builtin_private_brand_init`, `crates/ibex-vm/src/modules_rt.rs:547-570`), and every `this.#field` access invokes `collections::map_get` (`modules_rt.rs:575-591`).
  - In `crates/ibex-vm/src/collections.rs:309-388`, `WeakMap` is **never hashed** (`hash_collection_key` returns `None` for objects at `collection_hash.rs:64-66` and `map_set` skips hashing for `is_weak == true` at `collections.rs:385-388`): both `map_get` (`collections.rs:271-298`) and `map_set` (`collections.rs:309-329`) perform an **`O(N)` linear scan** of `entries`.
  - When GC sweeps dead instances (`clear_dead_weak_entries` in `crates/ibex-heap/src/gc.rs:1034-1065`), dead `(key, val)` slots are overwritten with `SmallValue::EMPTY` **without shrinking/compacting `entries`**, and `map_set` **always appends** at `(*ea).len` (`collections.rs:374-380`) without reusing `EMPTY` slots.
  - In a long-lived `IbexSession` (which persists across turns without `RealmTemplate` resets), allocating `N` transient `Event`, `AbortController`, or `Headers` objects causes the brand `WeakMap`s' backing `SmallValueArrayCell`s to grow monotonically until `OOM`, while degrading every `#field` access on live instances to `O(total_allocated)` linear scans against historical tombstones — violating `rules/RULES.md`'s `<= 1.0x Hermes` bar.
- **Required fix:** Fix `WeakMap` in `ibex-vm`/`ibex-heap` (compact or reuse `SmallValue::EMPTY` slots on GC / `map_set` and avoid `O(total_allocated)` scans, or move `#private` storage to inline hidden/branded slots rather than tombstone-leaking `WeakMap` arrays) as a prerequisite in the RFC.
