# Session checkpoints keep the same base-state digest after a binding changes

**Status:** Closed
**Resolution:** Advanced deterministic base_state_chain across stateful turns, mixed it into compute_base_state_digest, and serialized/restored it across checkpoints and rollbacks.
**Systems:** Agent sessions, Checkpoints, Replay
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06

In a stateful worker with an empty tool registry, I ran `let reviewCounter = 1; reviewCounter;` and took a checkpoint. I then ran `reviewCounter = 2; reviewCounter;` and took another. The worker returned the two distinct values, and the checkpoint epochs advanced from 2 to 3, but both `checkpointResult` frames carried the same `baseStateDigest`.

The digest incorporates binding names, configuration and workspace metadata. It omits the prior turn history required by the replay format. The stored `base_state_chain` is initialized but is neither advanced at turn completion nor read by the digest computation. Resume uses this digest to decide whether the session matches the ledger's starting state. [Digest computation](../crates/ibex-agent/src/session/mod.rs#L462) · [Resume check](../crates/ibex-agent/src/session/mod.rs#L859) · [Replay contract](../llp/0016.002-causal-async-replay-durable-turns.rfc.md#L59)

Advance a deterministic state-history digest for turns that can change observable state and restore it with checkpoints. Cover assignment to an existing binding, divergent histories at the same turn count, and restoration of the original digest after rollback.

Reviewed at `9bce902`.
