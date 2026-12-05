# Panel Review — LLP 0013 (fable)

- **Family:** fable
- **Provider / Runtime:** Claude / Fable (`claude --model claude-fable-5-2 --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

**Verdict:** the direction is right (one typed file, two-tier ceiling, enforcement at the Rust boundary), but four of the five issues below are design-level and should be settled before the schema is frozen. I checked the claims against this repo by reading, not running; `exact-grants` lives in another repo, so what I say about its matcher rests on the RFC's description.

## Fundamental issues

### 1. Computing a grant-set intersection at mint time is the wrong enforcement mechanism
- **Issue:** §2.3, §3.5 and §4 compute `package_grant ∩ session_grant` as a `GrantSet` and mint from it.
- **Why it is fundamental:**
  - `HostCapResolve` runs once, in the virtual module's init (`crates/ibex-compile/src/cap_manifest.rs:138`). Warm templates reject any non-prelude live cap (`crates/ibex-vm/src/realm_template.rs:174`), so in the pooled path the binding exists before any session does. Per-turn narrowing cannot be a mint-time intersection.
  - `intersect` and `subsumes` are a second, symbolic matcher that must agree with the real one on every input. They cannot model what the matcher resolves at runtime (symlink realization, redirects).
  - `auth` and `quota` are effects, not predicates. They need "which grant matched" and have no meet.
- **Instead:** keep stable per-`(package, cap)` bindings; `mint_prelude_cap` plus per-reset rebind already does this. On each call, run the existing matcher against `app`, `package` and `session`, and require all three to pass. `intersect` disappears, `subsumes` becomes a build-time lint, and `diff` compares canonical forms where anything but pure removal needs approval.

### 2. Nothing binds the reviewed policy to the bytes that run
- **Issue:** the `.ibc` carries only `(pkg, "exact:http")` pairs (`crates/ibex-bc/src/manifest.rs:40`) and `allows()` returns a bool (`crates/ibex-vm/src/modules_rt.rs:74`). `HostCapResolve` accepts any two strings without checking the module's own manifest (`crates/ibex-vm/src/modules_rt.rs:772`). §4 never says how the parameterized grants reach the runtime.
- **Why it is fundamental:** the review gate is the security mechanism. `.ibc` ships over the air (LLP 0006.004 §6), while `app` drives entitlements baked into the store binary. If approval is not tied to what loads, the gate guards a file, not the runtime.
- **Instead:** put the policy's `canonical_digest` in `CapManifest` and have the host refuse a module whose digest is not the approved one. Have `HostCapResolve` reject pairs absent from the loading module's manifest. State that an over-the-air policy must sit within the binary's ceiling.

### 3. Lockfile-derived `allowed_imports` hands edge policy to the packages it constrains
- **Issue:** a package declares its own dependencies. An unprivileged package can add the granted SDK (or a shared HTTP client) to its `package.json`; the lockfile dedupes to the granted instance and the edge is auto-allowed. `grants.json` does not change.
- **Why it is fundamental:** LLP 0006.005 §2 gave `allowed_imports` two jobs: blocking phantom imports, and stopping an unprivileged package reaching a privileged one. Auto-derivation keeps only the first. It also breaks Principle 1's claim that one file isolates all authority changes.
- **Instead:** auto-derive edges only into packages with no grants. Edges into a granted package are listed in `grants.json`, defaulting to `app` only.

### 4. Hiding and freezing a constructor does not make it non-ambient (§5.3)
- **Issue:** the `WebSocket` constructor calls `bridge.hostOpen` itself (`crates/ibex-web-core/js/websocket.js:138`), and `ws_create_instance` returns an ordinary instance (`crates/ibex-web-core/src/ws_bridge.rs:263`). So `new sock.constructor("wss://anywhere")` reaches the VM-wide bridge, which is passed only `(id, url, protocols)` and no principal.
- **Why it is fundamental:** any holder of a socket bypasses the per-package `exact:ws` check. Freezing the prototype, which is the §5.3 fix, leaves `.constructor` in place.
- **Instead:** adopt the rule that no JS-reachable constructor performs host I/O. Gate the constructor on an unforgeable internal token, as `Crypto` already does (`crates/ibex-web-core/js/web_crypto.js:428`), with the host op supplied per mint. Fetch is already fine: web-core installs no ambient `fetch`.

### 5. `suggestedMinimalGrant` on runtime denials lets guest code draft its own grants
- **Issue:** a dependency attempts a denied fetch, the host emits a suggested grant for that principal, and the authoring agent applies it because its objective is to clear the denial. The target strings are guest-chosen.
- **Why it is fundamental:** only the gate stands in the way, and the RFC specifies the artifact, not the gate.
- **Instead:** emit suggestions only for the `app` principal. Third-party runtime denials carry facts marked untrusted, with no suggestion. Specify the gate: `added` and `widened` need non-agent approval recorded against the digest from issue 2.

## Section 7 decisions

| Fork | Choice | Confidence |
|---|---|---|
| 1. Where grants live | Dedicated `grants.json` | 80 |
| 2. Principals | `app` + `name@version` for v1, no sub-app principals; treat the key as an opaque principal id, since `package_id` is already a resolver-supplied string (`crates/ibex-compile/src/resolver.rs:79`) | 70 |
| 3. `auth` in v1 | Defer; when added, make it a separate app-level binding, not a field on `net.fetch` | 65 |
| 4. `methods`, `pathPrefix`, `quota` | Keep `methods` and `pathPrefix` (pure predicates); move `quota` to the session/carrier layer | 75 |
| 5. `Symbol.for()` | (a) charge memory only; (b) breaks any package that registers symbols at module init, after the prelude | 88 |

§5 items 1, 2 and 4 depend on none of the above and can land now under LLP 0006.005; item 3 needs the change in issue 4.
