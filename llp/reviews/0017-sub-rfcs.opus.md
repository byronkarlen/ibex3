I read all four sub-RFCs, both rules files, and checked the key claims against `crates/ibex-agent`, `crates/ibex-seam`, `crates/ibex-vm` and `sdk/`. The two P0s in 0017.000 are real (`tools/mod.rs:502-507`; `checkpoint.rs:303`). Four of the five issues below are in 0017.000 or 0017.002. **0017.001 and 0017.003 are directionally sound and ready to implement.**

## 1. `commitPlan` makes the stale-read problem worse — 0017.000 §2.6 (soundness)

**Issue:** At commit time, `commitPlan` reuses the Read results recorded during plan instead of reading again. It then dispatches the approved effects. So the effects run against state that may be out of date. The design promises the opposite of what it delivers.

**Why it's fundamental:** Acceptance test 6 builds the bug into the spec. It changes the live counter, then expects the approved write to run anyway. If the plan read 5 and staged `set(6)`, and the counter is now 10, the commit writes 6 and the update to 10 is lost.

There is a second problem. `commit_plan` restores `pre_plan_checkpoint`. If other turns ran between plan and commit, their heap state is silently thrown away, while the side effects they caused outside the VM stay. Keeping up to 16 plan checkpoints can also hold up to 16 full heap copies in worker RAM.

**What I'd do instead:**
- Make `commitPlan` a live run with an effect guard. Re-run the Reads (they have no side effects), and check each Effect/Idempotent call against the approved `(tool, requestedArgsSha256)` sequence before dispatch.
- Require the current `baseStateDigest` to equal the plan's, and fail closed if it doesn't.
- Then the plan needs to store only the digest list. No checkpoint, read ledger or FIFO is needed. You get both "what runs is what was approved" and "it ran against current reads".

## 2. IDs the host keeps are still taken from snapshot state, which rewinds — 0017.000 §2.1, §2.2, §2.4

**Issue:** Today `rollback` restores the exact artifact `HandleTable` (`checkpoint.rs:540`). The worker's `rollback` handler (`worker/mod.rs:1184-1206`) does not clear `artifact_handles`. After a rollback, the next upload reuses the same `(slot, gen, epoch)`, so an `artifactId` the host already holds now points to different bytes. That is the same P0#2 aliasing bug, reached through rollback instead of import.

**Why it's fundamental:** The fix in §2.4 stores `public_id` in the record and keeps it in the Checkpoint. Rollback restores that store too, so the counter rewinds and the bug comes back on the most-used path. Rollback is used by plan, `evalWithHeapRollback`, the new `resultSchema` gate and `commitPlan`. §2.4 is also not decided: the text still contains open deliberation ("Wait: JSON Number loses precision… wait:").

Saving `turnEpoch` in the envelope, plus the host-supplied `min_turn_epoch` floor, isn't needed:
- `session_id` is already random per process (`sandbox.rs:189`), and neither SDK sets it to a fixed value.
- Resume already reuses each ledger entry's recorded key (`dispatch.rs:257`).
- P0#1 is fixed by adding `turn_epoch += 1` in `begin_turn`, as `rollback`/`reset` already do.

**What I'd do instead:** Rule that any ID visible outside the VM never comes from snapshot state. This covers wire `artifactId`s and `turn_epoch`.
- Keep these as per-process counters that only go up and that rollback never restores.
- Add a fresh random per-process nonce, so IDs minted by a worker that imported a checkpoint can't match IDs the old worker handed out.
- On import, issue new wire IDs for the artifacts listed in the envelope.
- Exact-topology `HandleTable` restore is still correct for references inside the JS heap. Just don't expose `(slot, gen)` on the wire.

## 3. The `resultSchema` gate rolls back the heap after side effects have run — 0017.002 §2.4 (soundness)

**Issue:** The existing heap-rollback path deliberately runs only under `EffectMode::Forbid` (`session/mod.rs:693`). The new gate rolls back the heap on normal turns, including turns that already sent emails or created issues.

**Why it's fundamental:** After rollback, the session no longer remembers those effects. Rollback also bumps `turn_epoch` (`checkpoint.rs:547`), so when the LLM retries, it gets fresh idempotency keys. The result is duplicate side effects outside the VM. Acceptance test 5 only mutates the heap, so it won't catch this.

**What I'd do instead:** Allow `rollbackOnInvalidResult` only when the turn committed zero Effect/Idempotent calls (or ran under Forbid/StageDryRun). Otherwise return `result_schema_invalid` without rolling back, and include the `effectLedger` so the host can repair and resume.

## 4. Three separate chunked-transfer protocols where one would do — 0017.000 §2.4–2.5 (simpler design)

**Issue:**
- Chunked `artifactGet`, `exportCheckpoint` and `importCheckpoint` each get their own chunked protocol. Export lists two alternative shapes without picking one. Import adds an inline `artifactBlobs` map.
- The envelope already embeds the snapshot as base64 inside JSON (`ibs0B64`, `checkpoint.rs:150`). The protocol then base64-encodes that again for the wire. That is about 1.78× the size of a 16–32 MiB heap, sent on every durable turn.

**What I'd do instead:** Use one chunked blob channel.
- Inbound: reuse the existing `artifactPutBegin/Chunk/Finish` to upload the envelope as a host-only blob, then call `importCheckpoint { envelopeBlobId }`.
- Outbound: one chunked `artifactGet`; `exportCheckpoint` just stores the envelope as a host-only blob for download.
- Make the envelope binary (a header plus the raw snapshot), so it is base64-encoded only once.

## 5. The 1,500-line cap will be exceeded — 0017.000 and 0017.002, with smaller additions from 0017.001 and 0017.003

**Issue:** `session/mod.rs` is already at 1,233 lines. As written it absorbs:
- `plan_with_handle` and `commit_plan` (0017.000)
- the macOS entropy change (0017.001)
- the global-name cache, `check()` and the type-inference walker for bindings (0017.002)
- prelude declaration output (0017.003)

That is roughly 350–450 more lines, over the cap that `caps.mjs` blocks on. `preflight.rs` (811) takes six new analyses. `tools/dispatch.rs` (1,298) and `session/exec.rs` (1,242) are also close. Only `worker/mod.rs` and `artifacts.rs` have planned splits.

**What I'd do instead:** Name the splits in the RFCs now, for example `session/plan.rs`, `session/inspect.rs`, and a `preflight/` directory.

## What checked out

- **0017.001:** The `/dev/urandom` bug is real (`session/mod.rs:1130-1137`). The seccomp tables and the stdin-EOF behavior match the code. Opt-in `--abort-on-stdin-eof` is the right call.
- **0017.002, apart from the gate:** The analyses are sound and conservative.
- **0017.003:** Nothing wrong found.
- **Hard constraints:** No RFC touches `dispatch.c`, none adds a new crate, and none conflicts with `NOT-DOING.md`.
- **Checkpoint import:** Running it inside the confined worker is sound. Snapshot validation is written for untrusted input (`snapshot_validate.rs`, `snapshot_restore.rs:424`), and bytecode is verified per function before it runs.

**Verdict:** `revise-then-implement`. 0017.001 and 0017.003 can start now. 0017.002 needs issue 3 fixed and a split plan. 0017.000 needs §2.1, §2.4, §2.5 and §2.6 reworked.

**Confidence:** 75%
