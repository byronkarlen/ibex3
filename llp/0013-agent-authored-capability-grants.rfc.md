# LLP 0013: Agent-Authored Capability Grants & Runtime CapSec Completion

**Type:** RFC
**Status:** Active (Revised after four-family blind panel review — Pass 1 converged 4/4; Phase A `ibex3` mechanism hooks & Passes 1–6 security hardening implemented & verified through `76224e2`; Phase B `exact3/grants` + `exact-js-ibex` session runtime landed in `exact3` at `e47916e962ef7f26a723efd7e37691c6f2157a54`)
**Systems:** Security, Host, VM, Compiler, WebCore, Runtime
**Author:** Charlie Cheever
**Implementer:** Antigravity / Charlie Cheever
**Date:** 2026-12-05
**Revised:** 2026-12-05 (Incorporated four-family blind panel review by Neon `agy xhigh`, Fable `claude-fable-5-2 xhigh`, Astra `gpt-6.2-astra max`, and Grok `grok-4.7 xhigh` — see `llp/reviews/0013-agent-authored-capability-grants.{neon,fable,astra,grok}.md`. Replaced mint-time `package ∩ session` intersection with a three-gate model: load-time policy-ceiling check, bind-time stable per-`(package, cap)` `HostCap` bound to the calling module's verified `CapManifest`, and call-time admission against `app`, `package`, and live `session` grants + `RevocationEpoch`; gated approval on a lockfile-bound `resolvedPolicyDigest` and restricted auto-derived lockfile `allowed_imports` strictly to unprivileged `{}` targets while requiring explicit `allowImporters` on privileged packages; kept `exact-grants` `Grant` as a pure monotone request-admission predicate (`origin`/`path`/`name`/`scope`/`(module, ops)` + optional HTTP `methods`, dropping `pathPrefix`) and moved consumable quotas to shared hierarchical carrier budget accounts; deferred `auth` credential injection out of v1 with a mandatory explicit app-level secret-to-destination binding rule for v2; restricted `suggestedMinimalGrant` to the `app` principal only; fixed the live `ibex-web-core` `new ws.constructor(...)` OCap escape with an unforgeable `INTERNAL` token + attributed `WsHostActions` + `lockdown_web_core(vm)` while keeping `crypto` pure-compute; aligned native module specifiers with Active `LLP 0011` `exact:mod/<name>`; and settled unanimous 4/4 `Symbol.for()` policy: charge `SymbolTable` memory to `Heap::charge_aux` without freezing the registry.)
**Related:** LLP 0000, LLP 0001, LLP 0006, LLP 0006.001, LLP 0006.002, LLP 0006.004, LLP 0006.005, LLP 0010, LLP 0011

## 1. Summary & Context

`LLP 0006.005` defined `ibex3`'s object-capability (OCap) VM and compiler invariants, and almost all of that mechanism is already implemented and verified on `main`:

- **Default-on native lockdown (`VmConfig::lockdown = true`):** `Vm::lockdown_intrinsics` (`crates/ibex-vm/src/vm.rs`) freezes intrinsics, constructors, namespaces, and `console` with header `FLAG_FROZEN | FLAG_IMMUTABLE_PROTO` and override-safe shape flags (`0%` hot-path overhead; already active in the 21/21 speed sweep over Hermes).
- **Unforgeable `#private` storage:** Internal builtins `400..=404` (`crates/ibex-vm/src/modules_rt.rs`), immune to `globalThis.WeakMap` tampering.
- **Generational, revocable, GC-reclaimed `CapTable` & `HostCap`:** `crates/ibex-vm/src/cap_table.rs` (`Vm::mint_host_cap`, `revoke`, `revoke_all` via `RevocationEpoch`, major-GC slot reclamation, snapshot refusal of live `HostCap`s).
- **Compile-time per-package lexical capability binding & `.ibc` `CapManifest`:** `crates/ibex-compile/src/cap_manifest.rs` + `crates/ibex-bc/src/manifest.rs` enforce `PackagePolicy` (`allowed_imports`, `allowed_capabilities`), lower per-package `exact:*` virtual imports to `HostCapResolve(pkg_id, cap_spec)` (zero shared singletons across packages) and per-package lexical `inject_globals` (zero `globalThis` pollution or runtime compartment swapping), and verify `required_profiles` + `CapabilityResolver::allows(pkg, cap)` fail-closed in `Vm::load_module_id` before any bytecode runs.

Meanwhile, Exact3 already has `exact-grants` (`exact3/grants/src/lib.rs`) carrying Ibex 2's hardened, parameterized matcher (`net.fetch`, `net.websocket`, `fs.read`, `fs.write`, `sqlite.open`, `env.read`, `secret.keep` + keystore presence policies, `storage.kv`, plus runner `device.*` / `runtime.*` grants). Today Exact3 apps express grants as a single flat, app-wide template-literal string (`export const grants = \`sqlite.open ...\``), with no per-package scoping and no integration yet with `ibex3`'s `PackagePolicy` + `CapabilityResolver`.

This RFC specifies:
1. **An agent-first grant policy model for Exact3 (`AppGrantPolicy` v1)** — designed for an **agent authoring** grants and a **human or CI/deploy gate reviewing** privilege changes against a lockfile-bound resolved policy digest.
2. **The three-gate Exact3 ↔ `ibex3` lifecycle** (load-time policy ceiling, bind-time manifest-checked `HostCap`, call-time `app ∧ package ∧ session` admission + shared carrier budget accounts) keeping `ibex3` free of Exact3 policy dependencies and keeping hot JS execution at ~0% overhead.
3. **Four concrete `ibex3`-side CapSec gaps** closed immediately in this repository (`SymbolTable` `Heap::charge_aux` accounting, `CapTable` `max_caps` + `HostCapResolve` manifest binding, `ibex-web-core` `WebSocket` constructor OCap escape fix + `lockdown_web_core(vm)`, and `ibex-compile` relative-path package confinement + `exact:ws`).

## 2. Design Principles (Agent Authors, Human / Gate Reviews)

Human-authored grant systems (Ibex 1 `LLP 0014` `import ... with { grants: "..." }` + union semantics + `also:`) optimize for fighting stale hand-maintained manifests. When an **agent** authors the Exact3 app and its grants, the optimization target flips:

1. **One canonical authored file (`grants.json`), gated on a lockfile-bound `resolvedPolicyDigest`.**
   Scattering `with { grants: "..." }` across TS imports hides privilege expansions inside large agent diffs. Putting every app and package grant in `grants.json` isolates authored authority in one diffable file — AND because lockfile integrity swaps or new import edges into privileged packages also move authority, Exact3's review/deploy gate binds approval to a **`resolvedPolicyDigest`** covering `grants.json` + the lockfile content-integrity hashes of every granted package + all import edges targeting granted packages + the shipped `.ibc` digest.
2. **Strict typed JSON IR for pure predicates; separate hierarchical budgets for consumables.**
   `exact-grants`'s `Grant` stays a **pure, monotone request-admission predicate** (no non-monotone consumable counters or side-effecting auth rules mixed into the lattice). Consumable limits (`maxCalls`, cumulative bytes, `maxConcurrent`) live in shared carrier budget accounts so package sub-limits debit their parent app/session budget atomically.
3. **Three-gate monotone enforcement (`app`, `package`, live `session`).**
   - `app` declares the application's authority ceiling (driving OS entitlements: `device.*`, `runtime.*`, ATS, `URLCache`, keystore presence; any OTA policy update must remain within the store binary's baked ceiling).
   - Every third-party package defaults to `{}` (**zero directly endowed host capabilities** — permitted dependencies can still delegate explicitly passed objects). Every package grant MUST satisfy `subsumes(app, pkg)` at build time.
   - At runtime, every session (Rust, Contract, and JS alike) starts with a `session_grant` bounded by `app`, and may narrow per turn (offline replay, background refresh, read-only preview) without recompiling `.ibc` or leaving cached closures stale.
4. **Zero ambient authority & zero hot-path VM overhead.**
   All parameterized checks, shared budgets, and revocation checks run at the Rust host boundary — never per opcode, never via call-stack walking (`deputyClasses`), and never via `vm->global_obj` swapping. No JS-reachable Web Core constructor may perform host I/O without an unforgeable capability. `ibex-vm` and `ibex-compile` never depend on `exact-grants`.
5. **Closed-loop structured diagnostics without self-granting dependencies.**
   Denials produce scrubbed guest JS errors and structured host diagnostics; only the `app` principal receives `suggestedMinimalGrant` hints, while third-party denials emit untrusted observed facts only, and any `added` / `widened` policy diff requires non-agent (human/CI) approval.

## 3. Canonical Agent-Authored Grant Schema (`AppGrantPolicy` v1)

An Exact3 app stores its grant policy in `grants.json` beside `app.json` (default empty `{ "version": 1, "app": [], "packages": {}, "limits": {} }` when absent — zero ambient authority). Unknown fields fail closed.

```json
{
  "version": 1,
  "app": [
    { "cap": "sqlite.open", "path": "app:/data/journal.db" },
    { "cap": "fs.read", "path": "app:/data" },
    { "cap": "fs.write", "path": "app:/data" },
    {
      "cap": "net.fetch",
      "target": { "kind": "origin", "origin": "https://api.example.com" },
      "methods": ["GET", "POST"]
    },
    {
      "cap": "secret.keep",
      "name": "api_token",
      "presence": { "policy": "user-presence", "optional": true }
    },
    { "cap": "native.module", "module": "haptics", "ops": ["impact"] }
  ],
  "packages": {
    "@example/sdk@2.1.0": {
      "injectGlobals": ["fetch"],
      "allowImporters": ["app"],
      "grants": [
        {
          "cap": "net.fetch",
          "target": { "kind": "origin", "origin": "https://api.example.com" },
          "methods": ["GET"]
        }
      ],
      "limits": {
        "net.fetch": { "maxCalls": 50, "maxResponseBytes": 1048576, "maxConcurrent": 2 }
      }
    }
  },
  "limits": {
    "net.fetch": { "maxCalls": 200, "maxResponseBytes": 5242880, "maxConcurrent": 4 },
    "fs.write": { "maxBytesOut": 10485760 }
  }
}
```

### 3.1 Pure-Predicate Capability Families

Every `Grant` is a pure, mandatory-parameterized request predicate preserving `exact-grants`'s exhaustive match and hardening (no `@` userinfo, normalized punycode/lowercase origins, whole-component `PathPrefix` with `app:`/`doc:`/`home:`/`bundle:` namespaces, dual spelt + symlink-realized FS checks, and cross-origin redirect credential stripping):

| Family (`cap`) | Required Target | Optional Request Conjuncts |
|---|---|---|
| `net.fetch` | `origin` \| `subdomains` (`*.domain`) \| `scheme` (`http:`/`https:`) \| `localNetwork` (`{ loopback?: bool }`) | `methods` (`GET`, `HEAD`, `POST`, `PUT`, `PATCH`, `DELETE`, `OPTIONS`) |
| `net.websocket` | `origin` \| `subdomains` \| `scheme` (`ws:`/`wss:`) \| `localNetwork` | — |
| `fs.read` / `fs.write` | `path` (absolute or `app:/`, `doc:/`, `home:`/`bundle:/`) | — |
| `sqlite.open` | `path` | — |
| `env.read` | `name` (frozen snapshot into `process.env` / `exact:env`) | — |
| `secret.keep` | `name` (`[a-z0-9._-]{1,64}`) | `presence: { policy, optional?, platform? }` |
| `storage.kv` | `scope` | — |
| `native.module` | `module` (matches Active `LLP 0011` `exact:mod/<name>`) | `ops` (allowlisted operation names) |
| `device.*` / `runtime.*` | Exact3 runner/entitlement target (stripped before VM binding) | — |

HTTP `pathPrefix` is deliberately excluded from v1 `Grant` predicates (remote CDNs/proxies normalize `%2f`/`%2e%2e` inconsistently with client parsers; origin + HTTP `methods` gives a clean, proxy-independent boundary).

### 3.2 Shared Hierarchical Carrier Budgets (`limits`)

Consumable budgets (`maxCalls`, `maxRequestBytes`, `maxResponseBytes`, `maxBytesOut`, `maxConcurrent`) live outside `Grant`, in top-level `limits` (app/session budget account) and optional per-package `packages[p].limits` (sub-accounts).

- **Hierarchical debiting:** Every admitted host op debits **both** the package sub-account (if present) and the shared parent app/session account atomically before committing host I/O (and pre-reserves buffered response bytes against `max_heap_bytes` per `LLP 0006.002`). Five packages with `maxCalls: 50` under an app budget of `200` can never exceed `200` aggregate calls.
- **Explicit reset boundary:** Budgets are owned by the session/turn carrier with a declared reset point (per turn or per session); minting or rebinding capabilities never replenishes a depleted budget.

### 3.3 Opaque Credential Injection (Deferred to v2 — Mandatory Rule Recorded)

Host-side `auth` header injection is **deferred from v1** (3/4 panel consensus): keeping `secret.keep` on `app` and passing an attenuated `fetch` closure from `app` to third-party libraries already keeps token bytes out of unprivileged packages without complicating v1 redirect/cache/biometric-prompt semantics.

When added in v2, it MUST be a separate **explicit app-level secret-to-destination binding** (mapping `secret -> exact origin + methods + header`), never inferred from `secret.keep` + an arbitrary `net.fetch` grant, with packages allowed only to narrow an approved binding and headers reconstructed from the applicable binding on every redirect hop.

### 3.4 Package Identity, Privileged Import Edges & `injectGlobals`

- **Content-bound principals:** `packages` keys name `name@version` (resolved via the lockfile to canonical install root + content-integrity hash). Any key absent from the resolved module graph fails the build closed. `ibex-compile` treats `package_id` as an opaque string, so first-party code requiring a distinct trust level (e.g., an untrusted generated plugin or background widget) can be placed in its own workspace package without inventing a second principal mechanism.
- **Privileged import-edge gating:** `PackagePolicy::allowed_imports` is auto-derived from the lockfile **only** for edges targeting unprivileged (`{}`) pure-compute packages. Any edge from a third-party package into a package with non-empty `grants` fails the build closed unless that importer is explicitly listed in the target's `allowImporters` (default: `["app"]`). This prevents an unprivileged dependency from adding a granted SDK to its `package.json` and inheriting its exported services with zero diff in `grants.json`.
- **`injectGlobals`:** Accepts only the closed set `["fetch", "WebSocket"]` (pure-compute `crypto` stays under `PROFILE_CRYPTO` + `HostEnv::rng`, not a grantable capability).

### 3.5 Resolved Policy Digest, Ceiling Check & Diff Gate (`exact-grants`)

1. **Build-time ceiling check (`subsumes(app, pkg)`):** Pure request-predicate check verifying every grant in `packages[p].grants` is subsumed by `app` (narrower target, subset of `methods`, same-or-deeper confined path, subset of `ops`).
2. **Resolved policy digest (`resolvedPolicyDigest`):** Deterministic hash over canonicalized `grants.json` + lockfile content-integrity hashes of every granted package and its `allowImporters` + the `.ibc` digest. Embedded/checked against the approved deploy record at load time so OTA `.ibc` loads fail closed if unapproved or if any grant exceeds the store binary's baked ceiling.
3. **`diff(before, after) -> PolicyDiff`:** Compares resolved policies (`grants.json` + granted-package content hashes + privileged import edges) into `added`, `widened`, `contentChanged`, `narrowed`, `removed`. Any `added`, `widened`, or `contentChanged` entry requires **non-agent** (human/CI) approval recorded against `resolvedPolicyDigest`.

### 3.6 Structured Denials (Guest vs. Host Channel)

- **Guest JS:** Frozen error with `err.code = "CAP_DENIED"`, `err.reason` (`"outside_grant" | "method_denied" | "budget_exhausted" | "revoked" | "cancelled"`), `err.cap`, never disclosing denied filesystem existence.
- **Host / Exact3 diagnostic channel:** `DenialRecord { turn_id, principal, cap, operation_summary, reason, untrusted, suggested_minimal_grant }`. `suggested_minimal_grant` is populated **only** when `principal == "app"`; third-party denials carry `untrusted: true` and `suggested_minimal_grant: None` so compromised dependencies cannot draft grants for an agent loop to rubber-stamp.

## 4. Three-Gate Build-Time & Runtime Wiring (Exact3 ↔ `ibex3`)

```
grants.json + lockfile
   │  (Exact3 build / exact check)
   ▼
exact-grants::AppGrantPolicy::validate()
   ├──► computes resolvedPolicyDigest (grants + granted pkg hashes + privileged edges)
   ├──► OS entitlements (device.*, runtime.*, ATS, keystore presence)
   ├──► ibex_compile::PackagePolicy:
   │      • allowed_imports: lockfile edges to {} pkgs + explicit allowImporters to granted pkgs
   │      • allowed_capabilities: exact:http | exact:ws | exact:fs | exact:sqlite | exact:kv | exact:secret | exact:env | exact:mod/<name>
   │      • relative-path package confinement (./ and ../ cannot cross package_id)
   ▼
  .ibc (verified CapManifest: required_profiles + [(pkg_id, cap_spec)])
   │
   ▼  Gate 1 — Load Time (Vm::load_module_id)
      • Checks required_profiles ⊆ RuntimeProfile
      • Checks (pkg_id, cap_spec) against approved static AppGrantPolicy ceiling (NEVER narrowed session_grant)
      • Verifies resolvedPolicyDigest against host-approved build/OTA policy
   │
   ▼  Gate 2 — Bind Time (HostCapResolve, manifest-verified)
      • Verifies (pkg_id, cap_spec) exists in the calling module's verified CapManifest
      • Mints stable per-(pkg_id, cap_spec) HostCap holding package_grant + shared handle to active session/turn lease
   │
   ▼  Gate 3 — Call Time (Rust HostCap chokepoint, before commit & before async delivery)
      • Admits iff ALL THREE pass: app_ceiling.permits(op) && package_grant.permits(op) && current_session_grant.permits(op)
      • Debits shared hierarchical carrier budget (package sub-account + parent app/session account)
      • Checks RevocationEpoch & DeliveryJournal through host commit and async completion
```

Because Gate 1 checks the static policy ceiling and Gate 3 reads the live `session_grant` handle, an offline or read-only turn still loads the compiled `.ibc` bundle, narrows already-cached closures immediately with zero recompilation, works across pooled `RealmTemplate::reset_from_template_with_caps`, and shares one `app`-bounded `session_grant` across Rust, Contract, and JS.

## 5. Concrete `ibex3` Gaps Closed Under This RFC

Four narrow `ibex3` gaps (verified against the codebase and refined by the panel) close immediately in this repository with **0% hot-path VM overhead**:

1. **`SymbolTable` `Heap::charge_aux` accounting (keeping `Symbol.for()` open)** (`crates/ibex-vm/src/collections.rs`, `crates/ibex-vm/src/builtins.rs`, `crates/ibex-vm/src/vm.rs`):
   - Charge `SymbolTable` growth (`create` and `symbol_for`) against `Heap::max_heap_bytes` via `Heap::charge_aux` (matching `AtomTable` and `ShapeTable`), preventing unbounded host `Vec`/`HashMap` allocation DoS.
   - Keep `Symbol.for()` enabled per unanimous 4/4 panel decision so React/Effect/OTel work unmodified.

2. **`CapTable` `max_caps` ceiling & manifest-bound `HostCapResolve`** (`crates/ibex-vm/src/cap_table.rs`, `crates/ibex-vm/src/modules_rt.rs`):
   - Enforce a configurable `max_caps` ceiling on `CapTable` (default `4096`, setter `Vm::set_max_caps`) so repeated runtime `HostCap` minting (e.g., `NativeModuleHost::js_add_listener` in `crates/ibex-native-abi/src/runtime.rs`) cannot exhaust host memory; returns `VmError::OutOfMemory` cleanly before allocating a slot.
   - Store the verified `CapManifest` `(package_id, cap_spec)` set on `LoadedModule` in `Vm::load_module_id`, and reject any `BuiltinId::HostCapResolve` (`405`) call whose `(pkg_id, cap_spec)` is absent from the calling module's (`vm.state.cur_module_id`) verified manifest.
   - Rely on `Vm::dispatch_native`'s existing pre/post `check_deadline()` checks (`crates/ibex-vm/src/host.rs`) and `CapTable::revoke_all()` / `RevocationEpoch` rather than adding redundant cancellation flags.

3. **Close `ibex-web-core` `WebSocket` constructor OCap escape, attribute `WsHostActions`, and add `lockdown_web_core(vm)`** (`crates/ibex-web-core/js/websocket.js`, `crates/ibex-web-core/src/ws_bridge.rs`, `crates/ibex-web-core/src/lib.rs`):
   - Guard `class WebSocket`'s constructor behind an unforgeable lexical `INTERNAL` token when `exposeGlobal === false` so `new ws.constructor("wss://evil.example")` throws `TypeError("Illegal constructor")` instead of bypassing per-package grants.
   - Carry a host-verified `cap_id: u64` in a `#capId` private field via `ws_create_instance_with_cap(vm, cap_id, args)` and forward it through attributed `WsHostActions::{on_open_with_cap, on_send_text_with_cap, on_send_binary_with_cap, on_close_with_cap}` (fail-closed `Result<(), String>` on open/send so denied opens never leave dangling `openSockets` or `live_resources`), plus `ws_prototype(vm)` and `ws_ids_for_cap(vm, cap_id)` for per-package revocation teardown.
   - Keep `subtle_crypto` pure-compute under `PROFILE_CRYPTO` + `HostEnv::rng` (no `WEB_SLOT_CRYPTO` or `injectGlobals: ["crypto"]`).
   - Add `lockdown_web_core(vm: &mut Vm)` freezing every installed Web Core constructor and prototype (including hidden `WebSocket` / `WebSocket.prototype` when `expose_global = false`) and locking all installed `globalThis` descriptors (`writable: false, configurable: false`).

4. **Relative-path package confinement & `exact:ws` mapping in `ibex-compile`** (`crates/ibex-compile/src/resolver.rs`, `crates/ibex-compile/src/cap_manifest.rs`):
   - Pass the raw import specifier into `ResolverGraph::load_resolved` so any relative specifier (`./`, `../`, `.`, `..`) that resolves to a different `package_id` fails closed with exact `file:line:col` whenever a `PackagePolicy` is active — even if cross-package bare imports between those packages are permitted.
   - Add `"exact:ws" => PROFILE_WS` in `profile_bit_for_cap` and `"WebSocket" => ("exact:ws", "WebSocket")` in `map_injected_global`, while keeping Exact3 host services (`exact:sqlite`, `exact:kv`, `exact:secret`, `exact:env`, and Active `LLP 0011`'s `exact:mod/<name>`) out of `ibex-bc` profile bits (`profile_bit = 0`, verified via `CapManifest` + Exact3's `CapabilityResolver`).

## 6. Non-Goals

- No runtime `vm->global_obj` compartment swapping, JS Proxy membranes, or stack-walking attribution (`deputyClasses`).
- No `exact-grants` dependency inside `ibex-vm` or `ibex-compile` (`ibex3` stays a policy-agnostic embeddable VM).
- No long-lived dual grant syntax in Exact3 (once `exact-js-ibex` and `grants.json` land, migrate apps and delete the legacy `export const grants = \`...\`` string path).
- No covert timing-channel isolation between cooperating packages sharing one realm.

## 7. Panel Decision Record (Pass 1 — 2026-12-05)

All four seats (Neon `agy xhigh`, Fable `claude-fable-5-2 xhigh`, Astra `gpt-6.2-astra max`, Grok `grok-4.7 xhigh`) reviewed this RFC blind (`llp/reviews/0013-agent-authored-capability-grants.{neon,fable,astra,grok}.md`) and converged cleanly:

| Fork | Settled Direction | Panel Tally |
|---|---|---|
| 1. Policy location | Dedicated `grants.json`, gated on lockfile-bound `resolvedPolicyDigest` | 4/4 (90, 80, 94, 82) |
| 2. Principals | `app` + content-bound lockfile package principals (`package_id` opaque; workspace packages cover distinct first-party trust levels) | 4/4 (75, 70, 89, 80) |
| 3. Opaque `auth` in v1 | Deferred to v2 (when added: explicit app-level secret→exact-destination binding) | 3/4 defer (88, 65, 74) · Astra 88 w/ explicit binding |
| 4. HTTP constraints & quotas | Keep HTTP `methods` in `Grant`; drop `pathPrefix` from v1; move all consumable quotas to shared carrier budget accounts | 4/4 quotas in carrier · 3/4 keep `methods` |
| 5. `Symbol.for()` policy | Charge `SymbolTable` memory via `Heap::charge_aux` only; keep `Symbol.for()` open | 4/4 unanimous (85, 88, 95, 88) |
