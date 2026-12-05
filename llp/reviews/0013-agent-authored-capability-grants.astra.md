# Panel Review — LLP 0013 (astra)

- **Family:** astra
- **Provider / Runtime:** OpenAI / Astra (`codex exec -m gpt-6.2-astra -c model_reasoning_effort=max`)
- **Date:** 2026-12-05
- **Redacted:** no
- **Method:** Blind 4-family panel review (`skills/panel/SKILL.md`, Pass 1)

---

### Fundamental issues

1. **A privilege change can leave `grants.json` untouched.** A lockfile change can put different code behind an approved `name@version`. A new dependency edge can let a package with `{}` call a privileged dependency’s exported function. In this model, `{}` means zero *direct* grants. I would gate changes to resolved package identities, integrity hashes, grants, and import edges into privileged packages. Bind that approval to the shipped bytecode digest, since the VM takes package identity from the trusted compiler’s output. [Package identity and import policy](/Users/ccheever/projects/ibex3/llp/0013-agent-authored-capability-grants.rfc.md:119) · [VM capability resolution](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/modules_rt.rs:772)

2. **A returned WebSocket carries more authority than one connection.** Even with the global hidden, a socket’s prototype links back to the shared constructor. Freezing the prototype preserves that link. The constructor reaches a VM-wide `on_open` callback that receives only a socket ID, URL, and protocols. I would require a package-bound capability on every path that opens a connection and bind subsequent operations to the resulting socket. Passing someone an open socket should delegate only that connection. [WebSocket construction](/Users/ccheever/projects/ibex3/crates/ibex-web-core/js/websocket.js:138) · [Host transport interface](/Users/ccheever/projects/ibex3/crates/ibex-web-core/src/ws_bridge.rs:34)

3. **Bundle admission and turn authorization have different lifetimes.** If `allows` uses the current session grant, removing network access rejects a fetch-importing bundle before its offline fallback can run. If a running session narrows later, cached bindings can retain their earlier authority. I would check the approved package ceiling and installed profile at load, then have each binding consult the current turn grant at use. Queued work must carry its originating revocation epoch through host commit and delivery. [Load-time check](/Users/ccheever/projects/ibex3/crates/ibex-vm/src/modules_rt.rs:220) · [Cached binding](/Users/ccheever/projects/ibex3/crates/ibex-compile/src/cap_manifest.rs:135) · [Revocation contract](/Users/ccheever/projects/ibex3/llp/0006.005-capability-security-model.rfc.md:76)

4. **Credential injection needs explicit approval of the recipient.** Section 3.2 lets `secret.keep` and an ordinary fetch grant jointly authorize a package to send that secret to the origin. A reviewer could approve secret storage and anonymous traffic without intending that disclosure. I would require an app-level binding from the named secret to the exact origin, methods, path, and header. Packages may narrow that binding. The host should reconstruct injected headers from the applicable binding on every redirect, including custom headers. [Credential ceiling](/Users/ccheever/projects/ibex3/llp/0013-agent-authored-capability-grants.rfc.md:111)

5. **Consumable quotas need a shared owner.** With a session ceiling of 50 calls, two packages can each receive a locally valid limit of 50 and collectively make 100 calls. Taking the minimum works for a per-request size limit. For calls, cumulative bytes, and concurrency, I would have every applicable package charge the same parent session budget, with a defined reset point. [Proposed intersection rule](/Users/ccheever/projects/ibex3/llp/0013-agent-authored-capability-grants.rfc.md:125)

### Section 7 decisions

| Fork | Choice | Confidence |
|---|---|---:|
| 1. Policy location | Dedicated `grants.json` for clear ownership and review routing. Use the resolved policy diff for approval. | 94 |
| 2. Principals | `app` plus lockfile-resolved package identities. Give first-party code with a distinct trust level its own package or session. | 89 |
| 3. Opaque credentials | Ship in v1 with explicit secret-to-destination approval. This lets SDKs authenticate while keeping token bytes in the host. | 88 |
| 4. HTTP constraints and quotas | Keep `methods` and `pathPrefix` in grants. Put consumable quotas in the session or carrier. | 97 |
| 5. `Symbol.for()` | **(a)** Charge symbol memory and preserve standard registry behavior. A shared symbol name conveys no host authority by itself. | 95 |
