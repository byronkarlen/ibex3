# Panel Review — LLP 0016 Node APIs & Networking Stack (fable)

- **Family:** fable
- **Provider / Runtime:** Anthropic / Fable (`claude -p --model fable --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`)

---

**Verdicts**
- **A:** build a host event loop and fix the existing surface before adding modules; tier list below. Confidence 80%.
- **B:** B1-ureq (rustls with `ring`, OS certificate verifier). Confidence 60% over B1-tokio/hyper, and 90% that B1 beats B2 and B3.

This was a read-only review: nothing was built or run, so every size below is my estimate.

## Issues, most serious first

1. **There is no event loop, and Pass 1 scoped the reactor to `+net`.**
   - `ibex-stub.rs:47-98` runs the module, pumps stdin once, drains microtasks once, and exits.
   - Stdin is read to EOF (`cli_host.rs:372`), `setTimeout` ignores its delay and runs as a microtask (`node_cli_shim.js:879`), and `spawn` is `spawnSync` in a microtask (`:855`).
   - An MCP stdio server therefore deadlocks: the client waits for the `initialize` reply while the stub waits for EOF. The MCP result in the brief covers import and `registerTool` only; no test exercises stdio.
   - A self-re-arming `setTimeout` (spinner, poll, backoff) can become an unbounded microtask loop.
   - **Recommendation:** put one std-only loop in `cli`: an `mpsc` completion queue, a timer heap, and ref-counted handles. Blocking sources (stdin, child pipes, later sockets) are threads that post completions.
   - The VM contract for this already exists (`HostPromise` at `host.rs:851`, `http_stream_deliver_chunk`, `ws_deliver_*`).
   - `+net` then adds sockets and TLS only, never a second loop. `--snapshot` must refuse live handles.

2. **Shims that are present but wrong defeat the fail-closed contract.**
   - fs errors carry no `.code`: `throw_io` builds a plain `Error`, and `cli_host.rs:382` labels every read failure "ENOENT". `err.code === 'ENOENT'` is the standard npm idiom for an optional file.
   - `spawnSync` drops `stdio`, `env` and `input`, so `stdio: 'inherit'` swallows child output.
   - `readdir` ignores `withFileTypes`, `Stats` has no `mode`, and `assert.deepStrictEqual` compares `JSON.stringify` output.
   - `process.version` claims v22, which invites feature detection of APIs that are absent.
   - **Recommendation:** give errors faithful `code`/`errno`/`syscall`/`path`, make unsupported options throw, and gate each module on differential tests against node. This costs almost no bytes and outranks every new module.

3. **Prebuilt stubs make profiles a chain, not a lattice.**
   - Independent `+net`, `+sqlite` and `+crypto-full` flags mean 2ⁿ stubs per target to build, sign and test, and users have no Rust toolchain by design.
   - **Recommendation:** keep at most four nested profiles (`core ⊂ cli ⊂ net ⊂ full`). `ibex-build` should pick the smallest one from imports and ambient globals (`fetch`, `WebSocket`, `crypto.subtle`).
   - Cargo features can remain for people who build from source.

4. **The shim is eager and monolithic, so "pay for what you use" fails in startup time.**
   - All 982 lines initialise on every launch, and the file is near the 1,500-line cap in `rules/RULES.md`.
   - The LLP records 6.99 ms for an empty boot on M5 against 22.5 ms for `marked`. I did not measure how much of that gap is shim init, but it grows with each module added.
   - **Recommendation:** compile each `node:*` module as its own unit and instantiate it on first import. Only `process`, `Buffer` and timers need to be eager. This also shrinks snapshots.

5. **With B3, the stack you test is not the stack you ship.**
   - The core workflow is to develop on macOS and ship `--target linux-*`, verified by byte-for-byte differential parity.
   - Three `fetch` implementations would differ on redirects, cookies, caching, decompression and restricted headers.
   - Windows is not a Phase 1 target (LLP §5) and `path` is POSIX-only, so WinHTTP would be designed for an unfunded platform.

## Question A: tier list (80%)

| Tier | Build order |
|---|---|
| **0. Prerequisites in `cli`** | 1. Host loop: real `setTimeout`/`setInterval`/`setImmediate`, `timers/promises`, `nextTick` ordering, `beforeExit`/`exit`, ref/unref.<br>2. Incremental stdin; `SIGINT`/`SIGTERM`/`SIGWINCH`; real `columns`/`rows`.<br>3. Faithful errno errors; unsupported options throw.<br>4. Real stream core: `Readable`/`Writable`, async iteration, `pipeline`, `stream/promises`, web-stream bridge.<br>5. Async `spawn` with streaming stdio, `inherit`, `env`, `kill`. |
| **1. Default `cli`** | 6. fs: `createReadStream`/`createWriteStream`, `Dirent`/`withFileTypes`/`recursive`, `mkdtemp`, fd API, `chmod`, `symlink`/`readlink`.<br>7. `readline` and `readline/promises`, then `setRawMode` and keypress events for prompt libraries.<br>8. `zlib` gzip/deflate, sync and stream.<br>9. `crypto` hash subset: `createHash` (sha1/256/512, md5), `createHmac`, `randomBytes`, `randomUUID`, `timingSafeEqual`.<br>10. JS-only: `querystring`, `perf_hooks`, `assert/strict` with real deep equality, `util` gaps, real `os` values, `process.pid`/`uptime`/`memoryUsage`. |
| **2. `net`** | `fetch` transport first. Then, only on demand: a `WebSocket` client, and client-only `http.request` over the same backend if the corpus forces it. |
| **2. `full`** | `node:sqlite`; sign/verify and cipher crypto; brotli. Build each only when a named CLI needs it. |
| **3. Never** | `http.Server`, `net`, `tls`, `dgram`, `dns`, `http2`, `AsyncLocalStorage`, `worker_threads`, `cluster`, `fork`, `vm`, `inspector`, `v8`, `domain`, `wasi`, N-API, `node:test`, OpenSSL-parity `node:crypto`. |

- **Already done:** `Error.captureStackTrace` exists in `ibex-vm` (`stack_trace.rs:198`), so it comes off the list.
- **Not quite free:** the stub links only the inflate side of `flate2` today, so `zlib` compression adds the encoder. Measure items 8 and 9 against the 2.1 MiB cap.
- **Scope fence:** the server APIs and `AsyncLocalStorage` were the price of the carve-out in `rules/NOT-DOING.md:21-25`, so reopening any of them needs a new trade.
- **Inbound HTTP:** if it is ever funded, make it WinterTC `serve()` on the same queue, loopback first.
- **Skip until demanded:** `globSync` and `fs.watch`.

## Question B: B1-ureq (60%; B1 over B2/B3 90%)

- **B2 is out.** System libcurl breaks the static musl single file and is absent from `scratch` and distroless images.
- **B3 buys little.**
  - The trust-store benefit comes with B1 through `rustls-platform-verifier`.
  - NSURLSession's shared cookies and cache contradict Node `fetch` semantics, so you would turn them off.
  - The size saving skips Linux, the size-sensitive target.
  - The one real loss is OS proxy and PAC settings, and CLI convention (curl, git, npm, cargo) is environment variables anyway.
  - The existing seam keeps an OS backend possible later.
- **ureq over tokio/hyper.**
  - Once the loop lives in `cli`, tokio's only remaining job is sockets.
  - For an HTTP/1.1 fetch client, a ureq worker thread per request posting completions fits the existing pull-based body seam (`fetch_bridge.rs:45`).
  - My unmeasured size estimates are about +0.9–1.3 MiB for ureq against +1.5–2.2 MiB for tokio/hyper. LLP §7 Q3 is still open, so build both stubs and record the sizes before committing.
- **Flip condition:** if a `WebSocket` client or `serve()` is funded in the same milestone, skip ureq and run tokio/hyper on a dedicated net thread behind the same queue.
- **Traps:**
  - Pin the `ring` provider with `default-features = false`; rustls defaults to `aws-lc-rs`, which is larger and needs CMake.
  - `scratch` containers have no CA bundle, so the Linux stub needs embedded fallback roots and should honour `SSL_CERT_FILE` and `NODE_EXTRA_CA_CERTS`.
  - Advertise only gzip and deflate.
  - Aborting a blocked read needs a socket shutdown or read timeouts.
