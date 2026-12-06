# Panel Review — LLP 0016 Node APIs & Networking Stack (grok)

- **Family:** grok
- **Provider / Runtime:** xAI / Grok (`grok -p ... -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`)

---

I'll read LLP 0016 and the standalone host as they stand, then give a directional call on the next Node APIs and the `+net` stack.## 1. The stub is run-to-completion. Timers, MCP stdin, async `spawn`, and streaming `fetch` are one loop, not four features.

`ibex-stub` runs the module, pumps stdin only if it can `readStdinAll` to EOF, drains microtasks, and exits (`finish_cli_turn` in `src/bin/ibex-stub.rs`). `setTimeout` ignores the delay and queues a microtask. `spawn` is `spawnSync` on a microtask. That is the right model for `marked` and `yaml`, and it is why the stub is 1.88 MiB.

A `thread::sleep` inside `setTimeout` on this stub will freeze the only thread, so stdin, child pipes, and HTTP cannot make progress during the wait, and a pending timer will not keep the process alive. An MCP stdio server never sees EOF on stdin, so the current pump cannot host it at all.

Build one parked turn loop, and only in a new stub. JavaScript enqueues a timer, a read, a spawn, or a fetch and returns a Promise. The loop parks until the next timer or fd event, then drains microtasks on the session thread. No `block_on` inside a hostcall. Pending handles keep the process alive. `SIGINT` / `SIGTERM` are delivered between turns.

Keep that loop out of the default `cli` stub. Until it exists, leave `setTimeout` as the microtask deferral it is today.

## 2. "Only pay for what you use" is a separate prebuilt stub. The default stub already breaks that.

`web-fetch` is a default Cargo feature, and `ibex-build` sets `web_fetch = true`. The trailer flag only skips `install_web_fetch`. `Headers`, `Blob`, streams, `Request`, and `Response` are still linked into the 1.88 MiB `cli` binary, and there is no transport behind them. `Error.captureStackTrace` is already in `ibex-vm` (`stack_trace.rs`). Do not spend a tier on it.

`subtle-crypto` and `ibex-web-core`'s `compression` feature are in `Cargo.lock` and are not linked into `ibex-stub`. `flate2` with `rust_backend` is linked, for trailer gunzip. Sync `node:zlib` over that crate is the one nearly free addition. Enabling `ibex-web-core/compression` is the wrong switch: it depends on `web-fetch`.

`js/node_cli_shim.js` is one AOT blob inside every stub. A Node API added there is paid by `marked` even if no program imports it. Opt-in means a different shim, different Cargo features, and a different published stub. Publish four closed artifacts, not a feature matrix: `cli`, `stdio`, `net`, and demand-gated `cli-sqlite` or `cli-crypto`.

## 3. Question A — build list

Confidence: **80%**. The boundary between the stubs is the decision. Which sync helper comes first should follow the next pinned CLI that fails closed.

**`cli` (stay on this stub, ≤ 2.1 MiB, no turn loop), in order:**

1. Rebuild this artifact with `--no-default-features` so `web-fetch` is gone. `URL`, `TextEncoder`, `EventTarget`, `AbortController`, and `performance` stay. Fetch types move to `net`.
2. Sync `node:zlib`: `gzipSync`, `gunzipSync`, `deflateSync`, `inflateSync`, calling the `flate2` already in the crate. No streaming `Zlib` classes, no brotli, no zstd.
3. Sync `fs` holes only: `mkdtempSync`, and `createReadStream` / `createWriteStream` as buffered wrappers over the existing `readFile` / `writeFile` plus the current microtask emit. Same contract as today's `spawn`. `rmSync` already recurses.
4. Stop. `querystring` and a `perf_hooks` alias to `performance` are shim bytes. Add one only when a bundled CLI imports it and fails closed.

Leave these off `cli`: real sleeping timers, signal handlers, real async `spawn`, raw-mode `readline`, and `node:crypto`.

**`stdio` (next new stub, still zero TLS):** the turn loop from issue 1, plus non-EOF stdin (MCP framing), real `child_process.spawn` pipes, `process.on("SIGINT"|"SIGTERM")`, and real `setTimeout` / `setInterval` / `setImmediate` with `clear*` and ref/unref. This is the MCP stdio server profile. If `tokio` with only `rt`, `time`, `io`, and `sync` on `current_thread` costs under about 200 KiB stripped `release-size`, use it so `net` does not rewrite the loop. If it costs more, use `poll` and `park_timeout`. Do not link `hyper` or `rustls` here.

**`net` = `stdio` + a client transport.** WinterTC `fetch` only, plugged into the existing `HttpStreamHostActions::on_pull` / `on_cancel` bridge. Single-hop: redirect policy stays in the Fetch implementation (`LLP 0010`), not inside the HTTP crate.

**Demand-gated, each its own stub after a pinned import forces it:**

- `cli-crypto`: `createHash`, `createHmac`, `pbkdf2Sync`, `hkdf`, `randomBytes`, `randomUUID`, `timingSafeEqual`, by turning on `ibex-web-core` `subtle-crypto`. Not an OpenSSL cipher matrix.
- `cli-sqlite`: `node:sqlite` `DatabaseSync` only. It is blocking, so it does not need the turn loop. It is large, so it does not belong in `cli`.

**Permanently off this product:** `node:http`, `node:https`, `node:net`, `node:tls`, `node:dns`, `node:cluster`, and inbound WinterTC `serve`. `AsyncLocalStorage` / `node:async_hooks` (that is a slot on every promise reaction inside `ibex-vm`, which the upstream ledger already cuts). `node:worker_threads`, `node:vm`, `node:inspector`, N-API, the test runner. `fs.watch`. OpenSSL. Brotli and zstd until some other requirement already links the crate.

## 4. Question B — `B1-tokio/hyper`, HTTP/1.1 first

Choice: **B1-tokio/hyper**. Confidence: **76%**.

TLS is the bytes, on either Rust client. `rustls` plus the OS verifier dominates. `tokio` and `hyper` on top of that are the smaller increment, and they are what makes the turn loop, `AbortSignal`, and `Response.body` `on_pull` one scheduler. A blocking `ureq` hostcall freezes that loop for the whole download, which is the bug in issue 1 again. `ureq` also wants to own redirects. Fetch redirects have to stay single-hop in the existing host.

Ship `net` as `tokio` `current_thread` plus `hyper` HTTP/1.1 plus `rustls` plus `rustls-platform-verifier`. The VM stays on the session thread and is not `Send`. The hostcall enqueues one hop and returns a Promise. The loop polls. `AbortSignal` cancels that hop. Honor `HTTP_PROXY`, `HTTPS_PROXY`, `ALL_PROXY`, and `NO_PROXY`.

Leave the `h2` crate and WebSocket out until a pinned program requires them. WebSocket, when it comes, uses the existing poll-between-turns `WsTransport` on this same runtime.

`B2` cannot be the Linux artifact. Phase 1 needs a static musl single file, and system `libcurl` / `libssl` is the ABI and size problem `NOT-DOING.md` already refuses. `B3` is two HTTP stacks, two redirect and timeout behaviors, and a doubled test matrix, to save TLS bytes only on the opt-in stub. OS trust is still available: `rustls-platform-verifier` uses the macOS and Windows certificate stores. The gap to accept is system proxy configuration and PAC files. Developer CLIs follow the environment variables, the same way Cargo does.

Gate the work on one measurement before freezing the crate list: stripped `release-size` delta of this `net` stub against `stdio`, on macOS arm64 and Linux musl. If that delta is over about 2.5 MiB, drop optional crates until it is under the line. Do not switch the macOS build to `NSURLSession` to chase that number.
