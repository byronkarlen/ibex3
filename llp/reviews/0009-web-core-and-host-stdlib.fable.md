**Verdict:** four fundamental concerns, the largest being that this is built in the wrong layer.

**Access caveat:** the three `exact3-wt-ibex3` files were permission-denied, so anything about `http.rs`, `fs_bridge.rs` and `caps.rs` rests on the RFC's description of them. I ran nothing; the ibex3 findings come from reading the source.

## Fundamental issues

**1. Wrong layer: these classes should be AOT-compiled JS over a few natives, not hand-rooted Rust.**
- **Issue:** 0006.002 (Accepted a day earlier) puts the "Live JS `fetch`/`Request`/`Response`/`Headers` wrappers" in Exact3's `js/` workspace compiled to `.ibc`. It admits to `ibex-web-core` only primitives that "benefit from direct VM cell access". 0009 reverses both without saying so.
- **Why fundamental:** the native ABI cannot express class semantics.
  - `ExternalNativeFn` (`builtins.rs:22`) has no `new.target`, and `ibex_slow_construct` passes `this = undefined` (`slow.rs:1053`), so `Event("x")` and `new Event("x")` are indistinguishable.
  - `super()` lowers to a plain call with a pre-allocated `this` (`ibex-compile/src/class.rs:653`). The existing `AbortController` constructor ignores `this` and returns a fresh object (`abort.rs:416`), so a subclass instance loses its prototype. Subclassing is the main way `EventTarget` and `Event` get used.
  - `abort.rs` is 617 lines for roughly 80 lines of JS. Option 1A in that style is several thousand lines with user callbacks re-entering at every step.
  - Rust APIs are frozen into the app-store binary under one `+web-core` flag, while JS ships and gets fixed over the air.
- **Instead:**
  - Write these as TS classes with `#private` state, warmed into the `RealmTemplate` so boot stays a memcpy.
  - Keep in Rust only the abort-hook registry, codecs, URL parser and one primitive-in/primitive-out fetch capability.
  - Drop `make_response` and `extract_request`, so the bridge never walks user-controlled objects after grant admission.
  - Measure the template and boot delta; the RFC states no budget.

**2. Invariant 4's "brand checks" do not hold on the current substrate.**
- **Issue:** internal state is stored as `"\0#…"` string-keyed properties (`abort.rs:36-43`). `is_hidden_prop_key` is consulted only on enumeration and JSON paths; I found no guard on get or set.
- **Why fundamental:** user code can apparently forge or rewrite these, including a `Headers` "immutable" guard. Signal IDs and the hook registry are process-global (`abort.rs:55-61`), so `AbortController.prototype.abort.call({"\0#ac_signal": {"\0#as_id": n}})` looks able to fire another session's cancellation hooks. That cuts against 0006.005.
- **Instead:** confirm with a one-line test. Whichever way issue 1 goes, add real internal slots and make the registry per-VM before building more on this.

**3. Invariant 3 is contradicted by the recommended options and has no falsifiable bar.**
- **Issue:** 2A ships `Response`, `Request` and `Blob` without `body` streams or `stream()`, which is exactly the partial API the invariant forbids. The RFC has no acceptance criteria.
- **Why fundamental:** "every normative step" tests written by the implementer share the implementer's misreadings. Node is not the spec either.
- **Instead:** declare the subset explicitly, including what feature detection sees. React Native's long-standing body-less `fetch` is the shape SDKs already handle. Run pinned upstream WPT `.any.js` files asynchronously with an expected-failures list, and report counts as Test262 is reported.

**4. No named consumer.**
- **Issue:** "apps and SDKs hit immediately" names none. 0006.002 deferred `Blob`/`FormData` "until a flagship app requires them", and 1A un-defers them a day later.
- **Why fundamental:** the rules require naming what a doing-list addition unblocks and what comes off. "Full WinterTC" is a server-runtime target, which NOT-DOING fences out.
- **Instead:** compile the flagship apps and the 0006.004 corpus, list the Web globals they actually reference, and ship that set.

Not fundamental, but you asked: the `HostClock::System` branch reads `Instant` inside web-core, bypassing the clock Invariant 2 says all time flows through. `HostClock` is integer epoch-ms wall time (`host.rs:18-50`). Add a monotonic reading to `HostEnv` instead.

## Forks

| Fork | Choice | Confidence | Reason |
|---|---|---|---|
| 1 | 1B | 0.70 | `Blob`'s representation (in-heap, file-backed or `SharedBytes`) belongs with the upload-path design. |
| 2 | 2A | 0.85 | 2B flips `typeof ReadableStream` detection into paths needing `TransformStream`/`pipeThrough`, while the host still buffers. |
| 3 | 3A | 0.85 | 3B is a spec with no transport behind it. Confidence is capped by the unread exact3 files. |
