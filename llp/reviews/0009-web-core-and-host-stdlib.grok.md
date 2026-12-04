I'll read the RFC and the rules, related design, and host code it depends on, then report only fundamental issues and a choice on each fork.The recommended plan does not hold together. Shipping Fetch globals from `ibex-web-core` while `Response.body` is null breaks the RFC's own feature-detection rule, and the WinterTC framing pulls in a server platform this repo has already refused.

## 1. `Response` with a null body breaks invariant 3

Forks 1A and 1B install `Headers`, `Request`, and `Response`. Fork 2A then makes `new Response("hi").body` return `null`.

Invariant 3 says a published global has to satisfy the spec, because libraries branch on `typeof Headers === "function"` and `typeof ReadableStream === "function"`. In Fetch, `body === null` means there is no body. `new Response("hi").body` is a `ReadableStream`. Callers that treat a null body as empty will drop every buffered payload. `settle_http_outcome` in `http.rs` returns a frozen plain object today, so `typeof Response === "undefined"` and that branch stays honest. Promoting it to `Response` removes that signal.

Option 2B has the same trap one level down. Publishing `ReadableStream` without BYOB readers, `WritableStream`, and `TransformStream` makes `typeof ReadableStream === "function"` true while those APIs are absent. WinterTC's minimum common API lists that full streams set beside `Request`, `Response`, `Blob`, and `FormData`.

I would leave `fetch` on the unbranded buffered object (`ok`, `status`, `headers.get`, `arrayBuffer` / `text` / `json`) until one change can install `Response` and a body stream that yields those bytes. I would add `Event` / `EventTarget` now, parent `AbortSignal.prototype` to it, and keep `register_abort_hook` firing before JS listeners.

## 2. The target is a server platform this project already refused

Option 1A is framed as the WinterTC pure-compute foundation. WinterTC is the common API for server runtimes. `rules/NOT-DOING.md` says ibex3 is an embeddable Exact3 VM, and that a Node or Bun replacement and a browser engine are out of scope.

That target has no stopping rule. The same minimum that justifies `Headers`, `Blob`, and `FormData` also includes the full streams suite and `CompressionStream`. LLP 0006.002, accepted the day before, deferred `Blob`, `FormData`, and `ReadableStream` until a flagship app needs them. This RFC names no app. The code has three narrower holes: `AbortSignal` is not an `EventTarget` (`abort.rs` hand-rolls listeners and builds a plain abort object), `fetch` returns a plain object, and `fs_bridge.rs` exposes six of the grant-checked `FsOp`s.

I would specify those three holes. Inherit a real `EventTarget` from `AbortSignal`. Keep buffered `fetch` unbranded until its object model can be true. Extend the fs bridge over the ops `exact-fs` already grant-checks.

## 3. The Fetch object model belongs in `.ibc`

0009 puts `Headers`, `Request`, `Response`, `Blob`, `FormData`, and `EventTarget` in `crates/ibex-web-core`. `IbexSession::new` always calls `ibex_web_core::install`.

LLP 0006.002 already drew this line: web-core is the small zero-policy set that needs VM slots and host hooks, and the live `Request` / `Response` / `Headers` wrappers live in Exact3 `js/` compiled to `.ibc`. Native spec bugs ship only with an app binary. "0 bytes when unlinked" does not bound Exact3, because the session crate already links and installs web-core on every session. The host path does not need a native Fetch implementation. `parse_fetch_args` already reduces a call to method, URL, header pairs, and body bytes, and `ExactHttpHost` checks grants after that. A JS `Request` can normalize to that shape before the host capability.

I would keep Rust for `register_abort_hook`, the signal brand, and the buffered body. When the Fetch and File classes are true, I would implement them as ahead-of-time `.ibc` and have `settle_http_outcome` fill that object.

## 4. `performance.now()` has no clock that can do what the RFC says

The RFC reads `Instant` for `HostClock::System`, uses `(vm.now_ms() - origin)` for `Fixed` and `Callback`, and requires replay to match.

`HostClock` is UTC epoch milliseconds: `SystemTime`, a fixed `i64`, or a callback. It has no monotonic instant. `IbexSession` always installs a callback over session `now_ms`, which starts at 0 and changes only when the turn driver jumps to the next timer in `caps.rs`. It does not move during a turn. `Instant::now()` is a second clock. The delivery journal records fetch, fs, and timer outcomes, so an `Instant` read cannot replay. Identical replay and a high-resolution time that advances inside a turn cannot both come from this clock. `File.lastModified` defaulting to `vm.now_ms()` uses that same source, so it stays 0 until a timer advances the session.

I would not install `performance`. A logical clock should read the session callback that `Date.now` and the timer wheel already share. A high-resolution reading needs a `HostClock` value the turn driver owns and the journal records.

## Forks

Fork 1: **1B, confidence 0.84.** Defer `Blob`, `File`, and `FormData`. Byte bodies already pass through `parse_fetch_args`, and no flagship upload is named. I would also drop `Request`, `Response`, `Headers`, and `performance` from 1B because of issues 1 and 4, and keep `EventTarget`.

Fork 2: **2A, confidence 0.70.** Defer `ReadableStream`. This holds together with leaving `Response` uninstalled. Pairing 2A with the `Response` constructor in 1A or 1B is issue 1. 2B publishes a partial stream global and still omits the rest of the WinterTC streams set.

Fork 3: **3A, confidence 0.90.** Point `fetch` at a real object model only once that model exists, and expose the grant-checked fs ops `exact-fs` already implements, passing the destination path `run_with_context` already accepts. Defer `WebSocket` until a carrier and journaled frames exist. A `WebSocket` constructor with no transport is another false global.
