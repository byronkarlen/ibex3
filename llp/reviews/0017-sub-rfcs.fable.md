# Pass B review: LLP 0017.000–0017.003

**Verdict: `revise-then-implement`** — 0017.000 needs revision in §2.6 and §2.2/§2.5, and 0017.002 needs a one-paragraph fix to its §2.4 rollback gate. 0017.001 and 0017.003 have no fundamental issues and are ready as written.

Both P0 claims in 0017.000 check out against the code, and the per-turn `turn_epoch` bump and exact-topology handle restore are the right fixes for them.

## Fundamental issues, most serious first

### 1. `commitPlan` is only sound up to the first staged effect (0017.000 §2.6)

- **Issue:** the design assumes the dry-run trace is a valid script for the live run. It is not, once an effect has been staged.
- **Evidence:** in `StageDryRun`, an effect tool returns the placeholder `{staged: true, tool, args}` to the guest (`tools/dispatch.rs:157-193`). Everything after that runs on a fake result.
- **Why it is fundamental:**
  - A later effect whose arguments depend on an earlier effect's result (create, then reference the new id) will never match its approved digest. `PlanDiverged` then fires after the first effect has already executed, so the "0 live writes" guarantee is false.
  - Reads recorded after a staged effect were taken against a world where the effect never happened. Replaying them on commit hands the guest stale data.
  - Acceptance test 6 only covers one read followed by one write, so this would ship unnoticed.
- **Instead:**
  - Replay only the reads recorded before the first staged effect; everything after it runs live.
  - Check each later effect against its approved digest at dispatch. On mismatch, stop and return a partial-commit report with the ledger, rather than claiming atomicity.
  - Alternatively, drop read replay and reuse the existing mid-turn approval frames (`worker/mod.rs:267`), which already approve exact arguments at dispatch time.
  - Add a two-effect dependent test.

### 2. Resume is not bound to the pre-turn state (0017.000 §2.6)

- **Issue:** the RFC treats `baseStateDigest` as identifying the state a ledger belongs to. It does not.
- **Evidence:**
  - `compute_base_state_digest` hashes configuration and binding names only, with no heap contents (`session/mod.rs:522-536`).
  - `eval_resuming` never compares the digest (`session/mod.rs:889-931`).
  - A failed `run` leaves the heap partially mutated; nothing takes a pre-turn checkpoint automatically.
- **Why it is fundamental:** `run(resume=ledger)` against the wrong heap replays the effect prefix cleanly while local mutations apply twice. That is silent state corruption in the feature whose purpose is exactly-once.
- **Instead:** make resume name its base, as `resume: { fromCheckpoint, ledger }`. The worker rolls back to that checkpoint and resumes atomically, and fails closed if the checkpoint is missing. Either `run` captures the pre-turn checkpoint itself, or the failed `runResult` returns its id.

### 3. `rollbackOnInvalidResult` rolls back the heap after effects have committed (0017.002 §2.4)

- **Issue:** the gate validates the result after the turn completes, then rolls back the heap. The RFC says nothing about effect mode.
- **Evidence:** the existing rule is that heap rollback only runs with effects forbidden. `eval_with_heap_rollback` uses `EffectMode::Forbid` (`session/mod.rs:678-702`), enforced at `tools/dispatch.rs:146`.
- **Why it is fundamental:** the session forgets effects that really happened, and the natural retry repeats them. This reintroduces the duplicate-effect problem 0017.000 exists to solve.
- **Instead:** either force `Forbid` when the flag is set, or require the `result_schema_invalid` reply to carry the effect ledger and checkpoint id so the retry goes through the resume path from issue 2.

### 4. Import takes authority from the envelope the RFC itself calls untrusted (0017.000 §2.1, §2.2, §2.4, §2.5)

- **Optional epoch floor:** `minTurnEpoch` is optional. Importing an older checkpoint under a pinned `--session-id` rewinds `turn_epoch`, so the idempotency-key collision is reachable again through the new import path. In-process `rollback` deliberately never rewinds (`session/checkpoint.rs:544-547`).
- **Per-artifact flags:** `taintMaskHex` and `guestReadable` come from the manifest; the host floor covers only the session mask. A forged manifest can mark a tainted, unread artifact as clean and readable.
- **Rehydration:** matching blobs already in the worker's store by `sha256` lets the manifest relabel a sealed blob the host uploaded.
- **§2.4 is not one design:** the text is live deliberation between four addressing schemes. The final `public_id` choice is workable only if its allocator is never restored from a checkpoint.
- **Instead:**
  - Treat import as a fork and derive a fresh branch identity, as `fork()` already does (`session/checkpoint.rs:565`). The epoch floor then becomes unnecessary.
  - Take per-artifact flags from the host when it supplies the blob, as `artifactPut` does. The manifest contributes topology and digests only; on disagreement, the stricter value wins.
  - Rewrite §2.4 to state the single chosen scheme.

### 5. The 1,500-line cap will break in files with no planned split (0017.000, 0017.002, 0017.003)

- **Issue:** splits are planned only for `worker/mod.rs` and `artifacts.rs`, but all four RFCs land code in three other files that are already near the cap:

| File | Lines today | Added by |
|---|---|---|
| `session/mod.rs` | 1,233 | 0017.000, 0017.001, 0017.002, 0017.003 |
| `session/exec.rs` | 1,242 | 0017.000, 0017.002 |
| `tools/dispatch.rs` | 1,298 | 0017.000, 0017.002 |

- **Why it matters:** `caps` is a blocking check, so this stops the landing rather than degrading it.
- **Instead:** name the new modules now — for example `session/plan.rs`, `session/inspect.rs` and a resume-matching module out of `tools/dispatch.rs` — and land the splits first, as 0017.000 §2.3 does for the worker.

## What I checked and found sound

- **0017.001:** no fundamental issues. The existing filter defaults to `EPERM`, so an untested aarch64 table fails closed. The entropy bug is real (`session/mod.rs:1130-1137`), and stdin-EOF abort fits the existing reader thread.
- **0017.003:** no fundamental issues. Span-slicing needs no new crate, the sidecar hash binding is sound, and the JSON scanner fits beside the existing fuel-charged artifact readers.
- **Constraints:** `dispatch.c` is untouched by all four. No new external crates are needed; `oxc_semantic`, `libc` and `sha2` are already locked. The working set is 10 of 15. I saw no `NOT-DOING.md` conflict.

I did not run any tests or build anything; this is a read of the RFCs against the source.

**Confidence: 80%** — highest on issues 1–3, which I traced through the dispatch and session code; lower on issue 4, whose severity depends on how much weight the untrusted-envelope threat model is meant to carry.
