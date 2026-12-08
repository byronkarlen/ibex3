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

## Go Arm (`main.go`)
- Write a clean idiomatic Go HTTP/1.1 server (`net/http`, `crypto/hmac`, `crypto/sha256`, `encoding/hex`, `sync/atomic`).
- Verify with `go build -o edge-router . && node ../smoke.mjs ./edge-router`.
