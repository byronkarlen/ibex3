# Panel Review — LLP 0016 Node APIs & Networking Stack (neon)

- **Family:** neon
- **Provider / Runtime:** Gemini / Neon (`agy -p ... --model gemini-4-neon-xhigh --effort xhigh --mode plan --sandbox`)
- **Date:** 2026-12-06
- **Redacted:** no
- **Method:** Blind 5-seat / 4-family panel review (`skills/panel/SKILL.md`)

---

### Fundamental Directional Issues (Most Serious First)

#### 1. Missing Event Loop Architecture: Expanding Async CLI APIs Without One Unified Turn Driver Will Deadlock MCP/Interactive CLIs or Split-Brain `cli` vs. `+net`
Right now [ibex-stub.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/src/bin/ibex-stub.rs#L47-L99) is a single-turn synchronous driver: it runs the module, calls `pumpStdin()` once (which blocks on `io::stdin().read_to_end` in [cli_host.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/src/cli_host.rs#L372-L378)), drains microtasks, and exits. Meanwhile, [node_cli_shim.js](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/js/node_cli_shim.js#L855-L884) fakes `setTimeout` via microtasks and backs `spawn` with `spawnSync`.
- **Hidden trap 1 (MCP stdio & interactive deadlock):** `@modelcontextprotocol/sdk`'s `StdioServerTransport`, `node:readline`, and streaming pipes read chunks incrementally from `stdin` and write responses to `stdout` *while `stdin` remains open*. Blocking `read_to_end` deadlocks them immediately.
- **Hidden trap 2 (sleep starvation & dual-loop drift):** Implementing timers in `cli` with naive `thread::sleep` blinds `SIGINT`, incoming `stdin`, and child exits during sleeps—and then forces a rewrite or second scheduler when `+net` introduces `tokio`.
- **Recommendation:** Build **one unified single-threaded `EventLoop` / `TurnDriver`** in `ibex-standalone` *first*, before adding timers, `readline`, async `spawn`, signals, or `fetch`:
  - `Vm` is strictly single-threaded (`!Send`, raw frame pointers in [vm.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/vm.rs#L154-L275)), so keep `Vm` on the main thread owning a timer min-heap + a ref-counted handle table (supporting `.ref()`/`.unref()` on timers and `stdin`, which Node CLIs rely on to exit cleanly) and blocking on `std::sync::mpsc::Receiver::recv_timeout(next_timer_deadline)`—**0 bytes of `tokio`/`mio` in `cli`**.
  - Lazily spawned helper threads (for active `stdin` listeners, async child stdout/stderr/wait, and signal wakeups) push `HostEvent`s to the channel; wire `SIGINT`/`SIGTERM` into both `HostEvent::Signal` and `ibex-vm`'s existing [`InterruptHandle`](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/interrupt.rs#L46-L95) so Ctrl-C interrupts tight JS loops when no JS listener is registered.
  - When `+net` is enabled, the networking runtime feeds `FetchHeaders`/`FetchChunk`/`FetchError`/`WsEvent` into the **exact same `mpsc::Sender<HostEvent>`**, wiring directly into `ibex-web-core`'s already-implemented [`make_streaming_fetch_response`](file:///Users/ccheever/projects/ibex3/crates/ibex-web-core/src/fetch_bridge.rs#L550-L688) and [`WsHostActions`](file:///Users/ccheever/projects/ibex3/crates/ibex-web-core/src/ws_bridge.rs#L64-L68).

#### 2. Profile Matrix Explosion & `rules/NOT-DOING.md` Scope Drift
- **Scope fence:** [rules/NOT-DOING.md](file:///Users/ccheever/projects/ibex3/rules/NOT-DOING.md#L19-L25) explicitly trades the `crates/ibex-standalone` carve-out against keeping `node:http`/`https`/`net`/`tls`/`dns`/`AsyncLocalStorage` off the doing-list. In particular, `AsyncLocalStorage` requires hooking `Promise` reaction records inside `ibex-vm`, violating the `0 bytes in ibex-vm` boundary.
- **Stub combinatorics:** Because `ibex-standalone` distributes **prebuilt per-target stubs** ([0016-aot-standalone-runtime.rfc.md](file:///Users/ccheever/projects/ibex3/llp/0016-aot-standalone-runtime.rfc.md#L101-L106)), 5–6 orthogonal opt-in features across 5 OS/arch targets explode into `2^N × 5` binaries to build, sign, test, and host.
- **Already-built / already-paid assets:**
  - `Error.captureStackTrace` is **already implemented and installed on `Error` in `ibex-vm`** ([stack_trace.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/stack_trace.rs#L198-L226), [intrinsics.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/intrinsics.rs#L727)) — 0 bytes, already done.
  - `flate2` (`miniz_oxide`) is already linked in `ibex-stub` ([Cargo.toml](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/Cargo.toml#L23)), and `ibex-web-core` already implements [`CompressionStream`/`DecompressionStream`](file:///Users/ccheever/projects/ibex3/crates/ibex-web-core/src/compression.rs#L1-L160) and pure-Rust [`SubtleCrypto`](file:///Users/ccheever/projects/ibex3/crates/ibex-web-core/src/subtle_crypto.rs#L1-L160). Layer `node:zlib`, `node:stream/web`, and `node:crypto` on top of `ibex-web-core` so WinterTC + Node APIs share one binary-size bill.
- **Recommendation:** Allow granular Cargo features for custom Rust embedders, but strictly cap distributed prebuilt stubs to **3 linear tiers**: `cli` (default), `net` (`cli` + networking), and demand-gated `full` (`net` + `sqlite` + `crypto-full`), validated fail-closed via trailer profile flags.

#### 3. Phase 0 Portability, Error-Semantics, and `--snapshot` Traps Will Break Real CLIs Before New Modules Do
Four concrete structural gaps in HEAD will bite immediately as you expand to real cross-platform CLIs:
1. **Missing Node `err.code` & `SIGPIPE` handling:** [cli_host.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/src/cli_host.rs#L379-L499) throws plain `Error` objects without `.code` (`ENOENT`, `EACCES`, `EEXIST`, `EISDIR`, `ENOTDIR`, `EPIPE`). Almost every Node CLI branches on `err.code === 'ENOENT'`, and piped commands like `mycli | head -n 5` require ignoring `SIGPIPE` / exiting cleanly on `BrokenPipe`.
2. **`--snapshot` (`IBS0`) leaks build-machine OS state:** [node_cli_shim.js](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/js/node_cli_shim.js#L414) captures `const osInfo = host.osInfo()` at module init, and [`refreshRuntime()`](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/js/node_cli_shim.js#L959-L973) never refreshes it—permanently baking CI's `os.homedir()` and `os.tmpdir()` into `--snapshot` binaries! (Similarly, make `os.*` lazy calls or refresh them, and keep `save_snapshot` failing closed whenever any live event-loop/stream/DB handle is open.)
3. **Windows blockers already present:** [`os_csprng_fill`](file:///Users/ccheever/projects/ibex3/crates/ibex-vm/src/host.rs#L270-L274) fails closed on `#[cfg(not(unix))]` (breaking `crypto.randomUUID`, `getRandomValues`, and `node:crypto` on Windows), and [`node:path`](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/js/node_cli_shim.js#L287-L411) is hardcoded POSIX (`/`).
4. **Build/distribution fragility:** [ibex-build.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/src/bin/ibex-build.rs#L267) hard-depends on `bun` on `PATH` and appends a raw EOF trailer (`IBEXBIN1`), which breaks macOS arm64 `codesign`/notarization unless embedded in a Mach-O section or re-signed after append.

#### 4. Modularize `cli_host.rs` and `node_cli_shim.js` Before Expanding (Blocking 1,500-Line Cap)
[rules/RULES.md](file:///Users/ccheever/projects/ibex3/rules/RULES.md#L21-L22) and [scripts/caps.mjs](file:///Users/ccheever/projects/ibex3/scripts/caps.mjs#L23-L26) enforce a blocking **1,500-line cap per `.rs` and `.js` source file**. [node_cli_shim.js](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/js/node_cli_shim.js#L1-L982) is already **982 lines** and [cli_host.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/src/cli_host.rs#L1-L605) is **605 lines**. Adding timers, `readline`, `fs` streams, `zlib`, `crypto`, and `+net` into those two files will fail `caps.mjs` and prevent clean feature-gated compilation.
- **Recommendation:** Split `crates/ibex-standalone/src/host/{mod,event_loop,fs,proc,zlib,crypto,net}.rs` and per-feature JS modules compiled in [build.rs](file:///Users/ccheever/projects/ibex3/crates/ibex-standalone/build.rs) so disabled profiles compile **0 bytes** of both Rust and `.ibc` shim bytecode.

#### 5. Networking Stack Choice (Question B): Choose `B1-tokio/hyper` Over OS Stacks (`B2`/`B3`) and `ureq`
Unlike Exact3 on iOS (where Apple mandates `NSURLSession` and a single Swift host already exists), standalone CLIs treat **static Linux musl / minimal Docker containers** as first-class targets and rely on CLI conventions (`HTTP_PROXY`/`HTTPS_PROXY`/`NO_PROXY`, `SSL_CERT_FILE`/`NODE_EXTRA_CA_CERTS`).
- **`B2` breaks Linux single-file portability:** System `libcurl` dynamically binds `libcurl.so`/`libssl.so`/`glibc` versions and fails to start on Alpine musl, distroless, or scratch containers—defeating the core product promise.
- **`B3` pays 3× backend complexity for an opt-in stub:** Maintaining `NSURLSession` (Obj-C/Swift FFI) + `WinHTTP` (Win32 UTF-16) + `rustls` (Linux) triples streaming, redirect, `AbortSignal`, and `WebSocket` state machines and introduces subtle cross-OS drift (e.g., `NSURLSession` ignores `HTTP_PROXY`/`HTTPS_PROXY` env vars by default) just to save ~1.5 MiB on macOS/Windows in an **opt-in** stub that is already ~15× smaller than Bun.
- **`B1-ureq` saves too little while sacrificing HTTP/2, clean cancellation, and WebSocket:** `rustls` + crypto accounts for ~60–70% of `+net` binary size; `ureq` is HTTP/1.1-only, thread-per-connection (awkward for concurrent `fetch`, SSE/LLM streams, and `AbortSignal` mid-read cancel), has no WebSocket, and closes off a minimal `serve()`.
- **Recommendation:** Choose **`B1-tokio/hyper`** isolated strictly behind `#[cfg(feature = "net")]` with minimal `tokio` features (`rt`, `net`, `time` — `current_thread` lazily spawned on first network call so `--help` pays 0 ms reactor init), `hyper` (`client`, `http1`, `http2`), `rustls` (`ring` crypto provider — avoids `aws-lc-rs`'s 2 MiB size and CMake cross-compile pain), **`rustls-platform-verifier`** (native macOS Security.framework / Windows CryptoAPI / Linux system CA trust with zero bundled root-table bloat, plus `SSL_CERT_FILE`/`NODE_EXTRA_CA_CERTS`), and standard `HTTP_PROXY`/`HTTPS_PROXY`/`NO_PROXY` support.

---

### Question A: Prioritized "Only Pay For What You Use" Tier List

*(Baseline: `1.88 MiB` `ibex-stub` already includes `ibex-vm` + `Error.captureStackTrace` + `ibex-web-core` Tier 1 & 2 + `flate2`.)*

#### Tier 1 — Default `cli` Stub (Target `≤ 2.1 MiB` total; 0 bytes of `tokio`/TLS/SQLite)
1. **Unified single-threaded `EventLoop` + real timers + incremental `stdin` + signals (~+20–30 KiB):** `setTimeout`/`setInterval`/`setImmediate` with `.ref()`/`.unref()`, `node:timers/promises`, lazy non-blocking chunked `process.stdin` (unblocking MCP `StdioServerTransport`), `SIGINT`/`SIGTERM` listeners + `InterruptHandle` + `SIGPIPE` ignore.
2. **Phase 0 reliability & real-CLI primitives (~+25–35 KiB):** Node `err.code` mapping on all I/O errors; real async `child_process.spawn`/`execFile`/`exec` with piped `stdin`/`stdout`/`stderr` and `.kill()`; `fs.createReadStream`/`createWriteStream`, `fs.mkdtempSync`, `fs.globSync`, `fs.readdirSync(..., { withFileTypes, recursive })`, `fs.chmodSync`/`symlinkSync`/`readlinkSync`; `node:readline` + `node:readline/promises` (pure JS over streaming `stdin`); `node:stream` `pipeline`/`[Symbol.asyncIterator]`; Windows `node:path` (`win32`/`posix`) + Windows CSPRNG in `os_csprng_fill`; fix `osInfo` refresh in `--snapshot`.
3. **`node:zlib` + WHATWG `CompressionStream`/`DecompressionStream` (~+15–25 KiB):** gzip/gunzip/deflate/inflate/deflateRaw/inflateRaw (sync, callback, and stream) over already-linked `flate2` + `ibex-web-core/compression`. *(Keep brotli/zstd out of default `cli`.)*
4. **Pure-Rust lightweight `node:crypto` + `globalThis.crypto` (~+60–110 KiB):** `randomBytes`, `randomUUID`, `randomInt`, `timingSafeEqual`, `createHash`/`createHmac` (`sha1`/`sha256`/`sha384`/`sha512`), `webcrypto` / `globalThis.crypto` over existing `ibex-web-core/subtle-crypto` crates in `Cargo.lock`. *(Gate check: measure stripped `release-size` total; if `aes`+`pbkdf2`+`hkdf` exceeds the `2.1 MiB` ceiling, keep hash/HMAC/CSPRNG in `cli` and move `aes`/KDF to `+crypto-full`.)*
5. **Zero-native-cost pure-JS modules (~+5–10 KiB total):** `node:querystring`, `node:perf_hooks` (aliasing `globalThis.performance`), `node:stream/web` (re-exporting already-installed WHATWG Streams), `node:stream/promises`, `node:console`.

#### Tier 2 — Opt-In Coarse Profiles (0 bytes unless enabled; max 2 extra prebuilt stubs)
1. **`+net` stub (prebuilt stub #2, target `~3.4–4.1 MiB`):**
   - `globalThis.fetch()` client transport (HTTP/1.1 + HTTP/2, wire-level streaming `Response.body` via `ibex-web-core`, `AbortSignal`, redirects, OS cert store + proxy env vars).
   - `WebSocket` client (wired to existing `ibex-web-core/websocket`).
   - *Demand-gated sub-feature:* minimal WinterTC `serve({ hostname, port, fetch })` (~+100 KiB on `hyper`) **only** when a CLI needs localhost OAuth callbacks or local MCP Streamable HTTP—never `node:http`.
2. **`+full` stub (prebuilt stub #3, strictly demand-gated; composable Cargo features `+sqlite`, `+crypto-full`):**
   - **`+sqlite` (`node:sqlite` `DatabaseSync`):** bundled `libsqlite3` (~+0.8–1.1 MiB) for local caches/indexes/MCP memory tools.
   - **`+crypto-full`:** asymmetric crypto (`Ed25519`, `ECDSA`, `RSA`, X.509/PEM, `scrypt`, `createCipheriv`/`createSign`/`createVerify`, reusing `ring` when paired with `+net`) + `brotli`/`zstd` if demanded.

#### Tier 3 — Explicitly NOT Building (Even Opt-In)
- **`node:http`, `node:http2`, `node:https`, `node:net`, `node:tls`, `node:dns`, `node:dgram`** (cut in `rules/NOT-DOING.md`; legacy server surface competing against JIT runtimes).
- **`node:async_hooks` / `AsyncLocalStorage`** (cut in `rules/NOT-DOING.md`; invasive `ibex-vm` Promise/microtask hooks).
- **`node:worker_threads` / `node:cluster`** (massive multi-VM structured-clone/Atomics complexity; CLIs use async host I/O or `child_process`).
- **N-API / `node-gyp` / C++ addons / dynamic FFI**, **`node:vm` / `node:v8` / `node:inspector` / `node:domain` / `node:wasi` / legacy Streams1**, **default full ICU**, and **OpenSSL parity**.

**Question A Confidence:** **88%** *(remaining uncertainty is empirical measurement of `ibex-web-core/subtle-crypto` against the `2.1 MiB` `cli` budget and whether localhost `serve()` earns immediate demand).*

---

### Question B: Networking Stack Verdict

**Choice: `B1-tokio/hyper`** — `tokio` (`current_thread`, minimal features `["rt", "net", "time"]`, lazily spawned on a dedicated I/O thread) + `hyper` (HTTP/1.1 + HTTP/2) + `rustls` (`ring` backend) + `rustls-platform-verifier` (native OS trust store on macOS/Windows/Linux + `SSL_CERT_FILE`/`NODE_EXTRA_CA_CERTS`) + `HTTP_PROXY`/`HTTPS_PROXY`/`NO_PROXY` env support, strictly gated behind `#[cfg(feature = "net")]` (**0 bytes in default `cli`**, estimated `~3.4–4.1 MiB` total for `+net` — still ~15× smaller than Bun).

**Question B Confidence:** **91%** *(remaining uncertainty is validating `ring` vs. pure-Rust `rustls-rustcrypto` cross-compile ergonomics/size on `linux-musl` + `windows-x64` in a 1-day measurement spike before locking the crypto provider).*
