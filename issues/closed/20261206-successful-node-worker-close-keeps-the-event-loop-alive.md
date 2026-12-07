# Closing an idle Node worker keeps the parent process alive for two extra seconds

**Status:** Closed
**Resolution:** Cleared and unref'd the forced-shutdown timer and closed readline on worker exit in sdk/ts/ibex3_agent.mjs so idle Node parent processes exit immediately.
**Systems:** Node SDK, Worker lifecycle
**Severity:** P3
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Mid-flight cancellation and teardown · Lost wakeups and stalled pumps
**Verification:** Measured a short-lived Node process that checked one program and closed its worker cleanly.

After one successful worker check, `close()` returned in about 2 ms. The otherwise idle parent process took about 2.14 seconds to exit. The two-second forced-shutdown timer remains referenced even when the normal child-exit promise has already won the race.

Clear the timer when normal shutdown completes or remove its ability to keep Node alive. Check parent-process exit as well as settlement of the SDK promise. [SDK close, lines 836–847](../../sdk/ts/ibex3_agent.mjs)
