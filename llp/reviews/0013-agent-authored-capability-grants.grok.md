# Panel Review — LLP 0013 (grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

I'll review LLP 0013 against the capability-security RFC and the VM, compiler, and web-core code it cites, and I'll only report fundamental issues.The RFC's claims about what is already on `main` and which four gaps remain are the load-bearing ones. I'll check those against the VM, compiler, and web-core sources.The four code gaps in §5 match the tree. `SymbolTable::create` and `symbol_for` grow host allocations without `Heap::charge_aux`. `CapTable::mint` is unbounded, and `Vm::invoke_host_cap` does not check the deadline before the callback. `web_crypto.js` assigns `globalThis.crypto`. `ResolverGraph::load_resolved` applies `check_import_edge` with no raw specifier, and `profile_bit_for_cap` / `map_injected_global` have no `exact:ws`, `sqlite`, `kv`, `secret`, `env`, or `native` arm. Keeping `exact-grants` out of `ibex-vm` and `ibex-compile`, and attenuating at the host callback, matches LLP 0006.005. The problems are in the grant order and in when that order is enforced.

## 1. Per-turn narrowing never reaches the objects the guest already holds

Virtual-cap init calls `HostCapResolve` once and stores the result (`build_virtual_cap_init`). Guest closures keep that object for the life of the realm. `invoke_host_cap` runs the minted callback and does not resolve again. Section 4 computes `package_grant ∩ session_grant` before `mint_host_cap`.

LLP 0006.002's `JsSession` keeps that realm across turns. A narrower turn grant (offline replay, background refresh, read-only preview) therefore leaves already-captured `fetch` and `fs` objects at the old intersection. Re-running module init to mint again re-executes package top-level. `revoke_all` without a new object leaves the guest holding a dead cap.

The same hole is on the non-JS path. LLP 0006.002 admits Rust and Contract I/O against the session `GrantSet` alone. This RFC never requires that set to sit under the `app` ceiling, so a wide session exceeds the reviewed policy on Contract and Rust while JS package caps stay narrow.

This is fundamental because the runtime rule is per-turn `package ∩ session` with no recompile. Mint-time capture makes that intersection sticky for the life of the realm the repo already ships.

Mint a `HostCap` that only identifies `(package_id, cap family)`. On every host call, admit the request only when it fits both the package policy and the session grant currently installed. Keep quota counters and cancellation in that same check. Use `revoke_all` for true revocation and for snapshot rebind. Initialize every session grant from the validated `app` ceiling so Rust, Contract, and JS share one upper bound.

## 2. The §3.5 order is not an authority order, and the deploy gate trusts it

`subsumes` treats a smaller or present quota as strictly narrower, and `intersect` takes `min()` per grant. Two package grants of `maxCalls: 80` each sit under an app grant of `maxCalls: 100` and together allow 160. `diff` does not classify that as a widening, and the gate auto-passes it.

`auth` is a host side effect attached to a request, not a restriction of which requests are legal. §3.5 says identical-or-absent `auth` is narrower. §3.2 says a package may name `api_token` when `app` holds `secret.keep` and the package does not. A build that calls `subsumes` for the ceiling check rejects the case §3.2 exists to allow. A build that special-cases it is no longer using one algebra.

This is fundamental because `diff` is the human/CI control. The unsound cases are what the RFC defines, so a faithful implementation ships the bypass.

Define `subsumes` only on the request set `exact-grants` already decides (origin, path prefix, scheme, local network). A method allow-list can be one more conjunct of that set: every request the subset allows, the superset allows. Account quotas as one pool per principal and capability family at the carrier. Represent credential injection as a host-side map from an exact-origin grant to a secret name, with its own ceiling check.

## 3. `name@version` is not the principal LLP 0006.005 pinned

0006.005's principal is lockfile name, version, and content hash. This RFC's review key is `name@version`, and the hash is applied later at build time. Replacing the integrity of `@example/sdk@2.1.0` leaves `grants.json` unchanged, so a path-filtered grant gate sees no privilege diff while the code that holds the grant changes. Auto-derived `allowed_imports` move the same way: the import-edge policy changes in the lockfile, outside the file the gate is told to watch.

This is fundamental because the design principle is that authority changes appear in one artifact. The binding from a grant to bytes is authority, and it lives in the lockfile.

Make the gate input a digest of the policy plus the lockfile integrity of the app graph and of every package named in `packages`. Review a content change of a granted package the same way as a widening.

## Section 7

1. **Dedicated `grants.json`.** Confidence **82**. A file whose every line is authority is the right review surface for an agent-written app. `app.json` mixes that with non-authority edits. Import-site `with { grants }` scatters the ceiling back into the code diff. The file only works together with the digest in issue 3.

2. **`app` ceiling plus lockfile `package@version`.** Confidence **80**. The compiler and `HostCapResolve` already have one principal, `package_id`. A background widget or a blob of untrusted generated code should be a real package with its own grants entry. A second principal kind inside `app` would duplicate that.

3. **Defer opaque `auth` injection out of v1.** Confidence **74**. Keeping `secret.keep` on the app principal, and withholding it from the package, already stops the package from reading the token. Host-injected headers need the redirect and cache rules in LLP 0010 and LLP 0006.002, and they still return response bodies to the package. Add them later as the host-side map in issue 2, after per-package attenuation is in place.

4. **Keep `exact-grants`' origin and path-prefix matcher, and enforce quotas at the session/carrier.** Confidence **77**. That is the order issue 2 can actually implement. A method allow-list is a request-set conjunct and can ship with that matcher. Per-grant quota fields cannot.

5. **(a) Charge `SymbolTable` to `Heap::charge_aux`, and leave `Symbol.for()` as a normal in-realm registry.** Confidence **88**. The live hole is the uncharged `Vec` and `HashMap` growth. LLP 0006.005 already accepts in-realm `Symbol.for()` communication in one realm. Freezing the registry by default, or tying a freeze to `freeze_global_this`, breaks ordinary libraries and does not remove ambient authority.
