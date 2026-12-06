# Panel Review — LLP 0016 Node APIs & Networking Stack (opus)

- **Family:** opus
- **Provider / Runtime:** Anthropic / Opus (`claude -p --model opus --effort xhigh`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`)

---

# Panel review (Opus seat): LLP 0016 Phase 0 expansion

I read LLP 0016, the rules files, `cli_host.rs`, `bin/ibex-stub.rs`, `node_cli_shim.js`, the fetch bridge's streaming seam, and `Vm::create_host_promise`. I didn't run anything.

**Votes: A (tier list below), 75%. B: B1 with `ureq` + `rustls` (`ring` crypto backend) + `rustls-platform-verifier`, 70%.**

## Fundamental issues, most serious first

### 1. There's no event loop, and the shim fakes async behaviour. This must be fixed before any new API.
- `setTimeout` runs on the microtask queue and ignores the delay; `clearTimeout` does nothing (`node_cli_shim.js:879-884`).
- stdin is read once, all the way to end-of-file, after the main module finishes (`pumpStdin`, `shim:939`).
- `finish_cli_turn` pumps stdin once and then exits (`ibex-stub.rs:66`).

**MCP stdio servers will deadlock.** The client keeps stdin open waiting for the `initialize` reply, but the server only sees input at end-of-file. "The MCP SDK runs" so far means building an `McpServer` and calling `registerTool`. It does not mean serving requests. A cleared timeout still fires, so any timeout/abort race fails at once.

**Fix:** build one single-threaded wall-clock loop in `ibex-standalone` and put it in the default `cli` stub:
- Each turn: drain microtasks, fire due timers from a min-heap, then block in `poll()` until the next timer is due.
- `poll()` watches stdin, child-process pipes, a signal pipe, and a wake-up descriptor that worker threads use to report finished work.
- Results come back through the existing `create_host_promise` / `resolve_host_promise` API.
- The process exits when no `ref`'d handles are left, matching Node's `ref`/`unref`. It should also emit `beforeExit` and `exit`, and restore the terminal on exit.

Using raw `libc::poll` costs close to 0 bytes. The acceptance test: a real MCP client does `initialize`, then `tools/list`, then `tools/call` over pipes.

### 2. Hidden trap: running two event loops.
The previous panel chose `tokio` + `hyper` for the `net` stub. That forces a choice:
- make `tokio` the loop for `cli` too, costing about +250–400 KiB and breaking the 2.1 MiB target; or
- keep two loop designs, one per profile, which is the real long-term cost.

**Fix:** design the loop in issue 1 so finished work arrives over a channel from worker threads. Networking then becomes just another worker that reports into the same loop, which is what drives my vote on B.

### 3. Fakes that only work on the happy path. Each API should match Node on failure too, or not exist.
- fs errors have no `code`, `errno`, `syscall` or `path` (`cli_host.rs:216`). Every read failure says "ENOENT/read" whatever the real cause (`:382`). CLIs branch on `err.code === 'ENOENT'` or `'EEXIST'` all the time.
- `deepStrictEqual` is done with `JSON.stringify` (`shim:874`).
- `columns` is hardcoded to 80 (`shim:439`).
- `setImmediate` is a microtask.
- `spawn` is backed by the synchronous version.

The census measured only success paths. **Fix:** map Rust's `io::Error` to Node errno codes (tiny), and add error-path, TTY and non-TTY cases to the comparison harness. Anything we can't make faithful should fail at build time, as §4 already requires for whole modules.

### 4. The JS shim inside the stub will eat the size budget.
The shim is compiled into every stub as uncompressed bytecode (`cli_host.rs:27`). Today that's 33.7 KB of JS, roughly 78 KB of bytecode. Covering readline, zlib, crypto and HTTP façades will grow it 3–5×, which uses up all of the roughly 220 KiB left under 2.1 MiB.

**Fix:** split the cost by where it can be avoided.
- **Rust native operations stay in the stub.** They're small.
- **JS façades ride in the app's payload.** `ibex-build` already knows which `node:*` modules the app imports, so the bundler can tree-shake the façades along with the app. They get the payload's gzip, and with `--snapshot` they cost nothing at startup.
- **The stub keeps only a small prelude** that installs the `process` and `Buffer` globals before the app runs.

This makes pay-for-what-you-use per app for JS, and per profile for Rust.

### 5. Too many prebuilt stubs if every feature is a separate switch.
Independent `+net`, `+sqlite`, `+crypto-full`, `+ws` switches multiply across targets: 2⁴ × 6 = 96 stubs. **Fix:**
- Keep exactly three nested prebuilt profiles (`cli` ⊂ `net` ⊂ `full`) per target. Finer choices are available only to people who build the stub from source.
- `ibex-build` picks the smallest profile that covers the app, using its imports plus a scan for globals like `fetch`, `WebSocket` and `crypto.subtle`. If the app needs something the profile lacks, it fails at build time with `file:line:col`.

## Question A: what to build next, tier by tier (75%)

**Tier 0 (prerequisite):** the loop from issue 1. That includes real timers with `ref`/`unref`, streaming stdin `data` events, async `spawn` with real pipes, `kill` and `exit`/`close` events, signals (`SIGINT`, `SIGTERM`, `SIGWINCH`), and Node-like EPIPE behaviour.

**Tier 1: default `cli` stub (≤ 2.1 MiB, about +120 KiB of Rust)**
1. `node:timers/promises`.
2. `node:readline` and `readline/promises` (including `emitKeypressEvents`), plus `setRawMode` via termios on Unix and `SetConsoleMode` on Windows. Real `columns`/`rows` and the `resize` event. Prompt and spinner libraries need all of this.
3. fs errno codes; file-descriptor APIs (`open`, `read`, `write`, `close`, `fstat`) and `FileHandle`; `createReadStream` / `createWriteStream`; `mkdtemp`, `chmod`, `symlink`/`readlink`; a complete `Stats`.
4. `Error.captureStackTrace` and `stackTraceLimit`, installed before lockdown. Close to 0 bytes.
5. `node:crypto` digest subset: `createHash` (md5, sha1, sha256, sha512), `createHmac`, `randomBytes`, `randomUUID`, `randomInt`, `timingSafeEqual`.
6. `node:zlib`: gzip and deflate in both directions, in sync, callback and stream forms, over the `flate2` already linked. Compression adds about 40 KiB because only decompression is linked today. **No Brotli.**
7. JS-only additions: `querystring`, `perf_hooks`, `stream/promises.pipeline`, `Readable.from` and async iteration, `events.once`/`on`, `util.styleText`/`inherits`/`isDeepStrictEqual`.

**Tier 2: `net` profile (opt-in prebuilt)**
1. `fetch` transport: HTTP/1.1, redirects, gzip/deflate, `AbortSignal`. Streamed response bodies use the existing pull-based seam (`HttpStreamHostActions::on_pull`) so backpressure works.
2. `WebSocket` client using `tungstenite` over the same TLS stack, on a worker thread.
3. Build-time aliases: `node-fetch`, `cross-fetch` and `undici.fetch` map to the global `fetch`; axios uses its fetch adapter.
4. Only if the census shows demand:
   - client-only `http.request` / `https.request` / `get` façades over the same transport (no `net.Socket`, no `Agent` internals);
   - a loopback-only `serve()` on 127.0.0.1 for OAuth login callbacks. This needs a NOT-DOING trade.

**Tier 3: `full` profile (each item needs a named user)**
- `node:sqlite` `DatabaseSync`. SQLite adds about 1 MiB.
- AES-GCM/CTR and HMAC/PBKDF2/HKDF over the existing `subtle-crypto` crates.
- Brotli.
- Native `fs.watch`.

**Never, even opt-in**
- `node:http` / `https` servers, `node:net`, `node:tls`, `node:dns`, `node:dgram`, HTTP/2 servers.
- `cluster`, `vm`, `worker_threads` (needs several VMs per process, structured clone and SharedArrayBuffer), `inspector`, `v8`, `domain`.
- N-API, `process.binding`, faithful legacy stream internals, OpenSSL-level crypto (RSA/EC key generation, X.509, the PEM zoo).
- `AsyncLocalStorage`. A JS-only version would be a silent fake. It becomes a free façade only if `ibex-vm` gets TC39 AsyncContext for Exact3's own reasons.

## Question B: networking stack for `+net`

**Vote: B1 with `ureq` + `rustls` (`ring` crypto backend) + `rustls-platform-verifier`, 70%.** Requests run on a capped pool of worker threads that report into the single loop. Proxies come from `HTTP_PROXY`, `HTTPS_PROXY` and `NO_PROXY`.

**Why:**
- **Go is the closest analog.** It ships small, static, cross-platform CLI binaries with its own TLS and HTTP stack, OS certificate checks, and env-var proxies. curl, git, npm, pip, cargo and uv also follow env vars rather than system proxy settings.
- **The mobile reasons don't apply.** Per-app VPN, ATS, App Store rules and battery don't matter here. `NSURLSession`'s shared cache, cookie storage, automatic decompression and redirect delegate actively diverge from the fetch spec.
- **B3 triples the testing burden** for fetch edge cases (manual redirects, aborting mid-body, decompression vs `Content-Length`, proxies). It saves only about 0.6–0.9 MiB, in an opt-in profile, against a 59 MiB baseline.
- **B2 is out.** System `libcurl` on Linux breaks static musl single-file binaries.
- **`tokio` + `hyper` brings the two-loop trap** and about +0.5 MiB, for HTTP/2 that CLIs don't need.

**Specifics:**
- Use `rustls` with the `ring` backend. The `aws-lc-rs` default needs CMake/NASM for Windows and musl cross-builds, and is larger.
- `platform-verifier` checks certificates against Security.framework on macOS and CryptoAPI on Windows, which picks up corporate MITM roots. Linux uses the system bundle. Also honour `SSL_CERT_FILE` and `NODE_EXTRA_CA_CERTS`.
- Advertise only `gzip, deflate` so decompression reuses `flate2`.
- Measure the `+net` size delta first; LLP §7 Q3 is still open. I expect about +0.8–1.1 MiB, for a stub of roughly 2.9 MiB.
- Worth checking: `ureq`'s `NO_PROXY` and CONNECT handling, and cancelling a request mid-body on abort.
- musl's DNS resolver has known quirks; it runs on the worker thread, off the main loop.

**Escape hatch:** keep the transport behind the same worker-to-loop interface. If a real workload needs HTTP/2 or many concurrent requests, run `hyper` on a dedicated network thread behind it. If macOS users need PAC or system proxies, `NSURLSession` can slot in behind it too, so B3 stays a pure transport swap.
