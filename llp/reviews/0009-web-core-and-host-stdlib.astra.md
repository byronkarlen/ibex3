| Fork | Choice | Confidence |
| --- | --- | ---: |
| 1 · Web Core scope | **1B**, with public `Request` and `Response` deferred alongside their body dependencies | 90% |
| 2 · Streams | **2A** | 95% |
| 3 · Host I/O | **3A**, including the filesystem additions and WebSocket deferral | 99% |

1. **The proposed Fetch constructors break the RFC’s feature-detection promise.** Under 2A, a caller checking `new Response("x").body` sees `null` and skips a payload that `text()` would return. Under 2B, callers can detect `ReadableStream` and select a path that needs BYOB readers or piping. Fork 1B also omits standard body methods. I would ship `EventTarget` and `Headers` independently and introduce public `Request` and `Response` once their body contract works. Their first conforming streams can read already-buffered bytes. Cross-thread HTTP streaming can come later.

2. **Redirects require a host and journal change.** A direct `200` and a `200` reached through a redirect can produce identical `{status, headers, body}` records, yet `Response.url` and `Response.redirected` must distinguish them. The grant check shown also covers only the initial origin. Give `ExactHttpHost` control over each redirect so it can authorize the destination before following it. Carry the final URL, redirect state, and carrier-provided status text through both live delivery and replay.

3. **The HTTP memory limit is enforced after the allocation it is meant to bound.** `HttpTransport::execute` returns a complete `Vec<u8>` before `execute_for_js` checks its length. An oversized response can exhaust the session’s memory before JS receives a rejection. Reserve capacity against the session before dispatch and pass that reservation to the carrier so it enforces the limit as bytes arrive.

4. **Native Fetch wrappers reverse an accepted deployment decision.** LLP 0006.002 assigns the wrappers to Exact3’s AOT `.ibc` layer and gates multipart on a flagship requirement. Putting them in `ibex_web_core::install` makes even a realm opting in for URL parsing pay their installation cost. Keep the wrappers in the `+fetch` prelude and use Rust for byte transfer and host hooks. Revisit native placement or multipart with a named failing workload and measurements of linked size and boot time.

5. **The delivery journal cannot reproduce live elapsed-time observations.** Two `performance.now()` reads in one turn can observe distinct `Instant` values without generating a journal event. Replaying the same deliveries can therefore change a JS branch. Give the session a wall-clock origin and a monotonic clock shared by `performance` and `Event.timeStamp`. Drive recording and replay from the same virtual clock, or record the samples JS observes during live recording.