# a1-logpipe: Streaming JSON Log Ingestion, Aggregation & Dynamic Alert Engine

Build a complete CLI application that ingests an NDJSON log file, aggregates per-service and per-route-bucket
statistics, evaluates a dynamic per-service alert scoring rule, writes a deterministic JSON summary report,
and prints a single-line summary to stdout.

## CLI Interface
- Usage: `<bin> [--mode interp|aot] <input.ndjson> <out.json>`
  (Go / Pure-TS ignore `--mode <m>` if passed; Ibex Hybrid selects `ibex-vm` interpreter vs `ibex-aot` for `app.ts`.)

## Input Format (`<input.ndjson>`)
Each non-empty line is a flat JSON object (keys in any order):
`{"ts":<i32>,"lvl":<0..3>,"svc":"<name>","path":"<url>","ms":<i32>,"msg":"<text>"}`
Known services (indices `0..7`):
`0="auth"`, `1="pay"`, `2="edge"`, `3="api"`, `4="billing"`, `5="search"`, `6="media"`, `7="notify"`; any other service maps to `8="other"`.
Path route buckets (`0..3`):
- `0`: exact `"/health"`
- `1`: starts with `"/api/users/"`
- `2`: starts with `"/api/orders/"`
- `3`: everything else

## Aggregation & Dynamic Alert Rule
For every valid line (has `lvl`, `svc`, `path`, `ms`):
- Increment `totalLines` and `bucketCounts[bucket]`.
- For `svcIdx` (`0..8`):
  - `count++`
  - If `lvl >= 3`: `errCount++` (and `totalErrLines++`)
  - If `ms >= 100`: `slowCount++`
  - `totalMs += ms` (64-bit integer sum)
  - `maxMs = max(maxMs, ms)`

Then, for each service `i` in `0..9` (in fixed order `0..8`), evaluate the dynamic alert rule:
`evalAlert(svcName, count, errCount, slowCount, totalMs, maxMs)`:
- If `count === 0`: `{ severity: "ok", score: 0 }`
- Otherwise compute integer metrics:
  - `errPermille = floor((errCount * 1000) / count)`
  - `slowPermille = floor((slowCount * 1000) / count)`
  - `avgMs = floor(totalMs / count)`
  - `score = errPermille * 3 + slowPermille + (maxMs > 200 ? 50 : 0) + (avgMs > 80 ? 25 : 0)`
  - `severity`: `"crit"` if `score >= 400`, `"warn"` if `score >= 150`, else `"ok"`.
- Let `alertScoreSum = sum_{i=0..8} score_i`.

## Output Format
1. Write deterministic compact JSON to `<out.json>`:
   `{"totalLines":<n>,"errLines":<e>,"buckets":[b0,b1,b2,b3],"alertScoreSum":<s>,"services":[{"svc":"auth","count":...,"errCount":...,"slowCount":...,"maxMs":...,"severity":"...","score":...},...]}`
   (services always listed in fixed order `auth,pay,edge,api,billing,search,media,notify,other`).
2. Compute FNV-1a 32-bit hash (`offset=2166136261`, `prime=16777619`) of the exact bytes written to `<out.json>`.
3. Print one line to stdout:
   `OK <totalLines> <errLines> <alertScoreSum> <outHashHex8> <execMs>`
   where `<execMs>` is wall-clock milliseconds for reading+processing+writing (formatted e.g. `12.34`).

## Ibex Hybrid Arm (`kernel.ibx.ts` + `app.ts` + `build.rs` + `src/main.rs`)
Read `/Users/ccheever/projects/ibex3/bench/go-vs-ibx/track2/HOST_GUIDE.md` first!
- `kernel.ibx.ts`: Certified (`no-alloc`, `bounds-eliminated`, `no-trap`, `terminates`, `bit-exact`) hot-path log line JSON scanner, service/route classifier, and per-service accumulator (operating on caller-owned `Uint8Array` + `Int32Array` / `Float64Array` stats buffers).
- `app.ts`: Dynamic alert rule script (`evalAlert(svcName, count, errCount, slowCount, totalMs, maxMs)` + JSON report builder) running on `ibex-vm` (`--mode interp`) or `ibex-aot` (`--mode aot`).
- `src/main.rs` + `build.rs` + `Cargo.toml` (package name `a1-logpipe-hybrid`): Thin Rust CLI doing file I/O, calling `kernel_ffi` zero-copy on the file bytes, calling `app.ts` via `ibex-vm`/`ibex-aot`, writing `<out.json>`, and printing `OK ...`.
- Build with `cargo build --release --manifest-path /Users/ccheever/projects/ibex3/bench/go-vs-ibx/track2/Cargo.toml -p a1-logpipe-hybrid` and verify BOTH `--mode interp` and `--mode aot` with `node ../smoke.mjs`!
