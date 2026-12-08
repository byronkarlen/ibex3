# a2-edge-router: Multi-Tenant HTTP/1.1 Webhook Gateway

Build a real local HTTP/1.1 server listening on `127.0.0.1:<port>` that authenticates, rate-limits,
evaluates per-tenant policy hooks, and responds to webhook requests.

## CLI Interface
- Usage: `<bin> [--mode interp|aot] --port <port> --secret <ascii-secret>`
  - Bind `127.0.0.1:<port>` (if `port == 0`, pick an ephemeral OS port).
  - Immediately print `READY <actual_port>\n` to stdout (flushed!) once listening.
  - Handle concurrent connections AND HTTP/1.1 persistent Keep-Alive connections cleanly.

## Routes & Behavior
1. `GET /health` -> `200 OK`, body `{"ok":true}`
2. `POST /__shutdown` -> `200 OK`, body `{"ok":true}`, then exit process cleanly with code 0.
3. `POST /webhook/<tenant>` where `<tenant>` is one of:
   - `alpha` (id `0`, rate limit `1000000`)
   - `beta` (id `1`, rate limit `1000000`)
   - `gamma` (id `2`, rate limit `1000000`)
   - `delta` (id `3`, rate limit `3`)
   Any other path -> `404 Not Found`, body `{"ok":false,"err":"not_found"}`.
4. For valid `/webhook/<tenant>`:
   - Check header `X-Signature` (case-insensitive header name) equals lowercase 64-char hex `HMAC-SHA256(secret, rawBody)` using constant-time comparison. If missing/invalid -> `401 Unauthorized`, body `{"ok":false,"err":"bad_sig"}`.
   - Parse JSON body expecting `"event"` (string), `"amount"` (i32), `"user"` (string, ASCII, <= 128 bytes). If missing/malformed -> `400 Bad Request`, body `{"ok":false,"err":"bad_json"}`.
   - Enforce per-tenant atomic/synchronized request counter: if count already >= limit -> `429 Too Many Requests`, body `{"ok":false,"err":"rate_limited"}`. Otherwise increment count.
   - Evaluate per-tenant policy hook `evalPolicy(tenantId, event, amount)`:
     - `tenantId === 0` (`alpha`): `allow = amount >= 0 && amount <= 100000`, `fee = floor(amount * 2 / 100) + 10`
     - `tenantId === 1` (`beta`): `allow = event !== "refund" && amount <= 50000`, `fee = floor(amount * 3 / 100)`
     - `tenantId === 2` (`gamma`): `allow = amount > 0`, `fee = 25`
     - `tenantId === 3` (`delta`): `allow = amount <= 10000`, `fee = 5`
     (If `!allow`, set `fee = 0`.)
   - Respond `200 OK`, `Content-Type: application/json`, exact compact RFC-8259 JSON body:
     `{"ok":true,"tenant":<tenantId>,"allow":<true|false>,"fee":<fee>,"user":"<user>"}`

## Ibex Hybrid Arm (`kernel.ibx.ts` + `app.ts` + `build.rs` + `src/main.rs`)
Read `/Users/ccheever/projects/ibex3/bench/go-vs-ibx/track2/HOST_GUIDE.md` first!
- `kernel.ibx.ts`: Certified (`no-alloc`, `bounds-eliminated`, `no-trap`, `terminates`, `bit-exact`) hot-path kernel exporting:
  - Route matching (`matchBytes`), HMAC-SHA256 verification (`@ibex/std/crypto`: `hmacSha256`, `hexEncode`, `ctBytesEqRange`), JSON field extraction (`@ibex/std/json`, `@ibex/std/text`), and RFC-8259 response formatting (`jsonFmt`).
- `app.ts`: Per-tenant policy hook `evalPolicy(tenantId, eventCode, amount)` running inside a sandboxed `ibex-vm` (`--mode interp`) or `ibex-aot` (`--mode aot`) with fuel budget `100_000` (one VM per worker thread for lock-free concurrency!).
- `src/main.rs` + `build.rs` + `Cargo.toml` (package name `a2-edge-router-hybrid`): Thin Rust `std::net::TcpListener` HTTP/1.1 server (4–8 worker threads or thread-per-connection with Keep-Alive, zero external network crates), calling `kernel_ffi` + `ibex-vm`/`ibex-aot`.
- Build with `cargo build --release --manifest-path /Users/ccheever/projects/ibex3/bench/go-vs-ibx/track2/Cargo.toml -p a2-edge-router-hybrid` and verify BOTH `--mode interp` and `--mode aot` with `node ../smoke.mjs`!
