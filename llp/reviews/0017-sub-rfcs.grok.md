I'll review the four sub-RFCs against the binding rules and the code they depend on, and report only fundamental issues.The RFCs make several load-bearing claims about idempotency, checkpoints, seccomp, and preflight. I'll check those against the code next.**Revise, then implement.** Three of the four sub-RFCs are aimed at real bugs, and none of them need a `dispatch.c` edit, a new crate, or a `NOT-DOING.md` exception. Two soundness holes in `0017.000` and `0017.002` will ship wrong behavior if implemented as written. `0017.001` and `0017.003` are directionally sound.

## 1. `0017.000` — resuming a turn rewinds `turn_epoch` under the host floor

The idempotency key is already `{session, branch, turn_epoch, call_seq, tool, argsSha256}` (`replay_ledger.rs`). `begin_turn()` resets `next_seq` to 1 and does not bump `turn_epoch` (`tools/mod.rs`, `session/exec.rs`), and `Checkpoint` does not store it. Consecutive turns really do collide. Bumping and persisting the epoch fixes that.

The resume rule undoes the import rule. Import sets `turn_epoch = max(envelope, host min_turn_epoch)` so a worker cannot rewind. Resume then "reuses `resume.ledger.turn_epoch`" for the prefix. Those disagree whenever the host floor is above the ledger epoch (later turns, fork, pool branch). New calls after the frontier bump are minted in an epoch the host has already used, so dedupe returns the old result or skips the write.

Prefix replay does not need that rewind. Committed entries are not re-dispatched, and in-doubt entries already re-dispatch with the stored `idempotency_key` (`ResumeMatch::ReuseIdemKey` in `tools/dispatch.rs`).

Keep the runtime epoch monotonic: persist it, restore `max(envelope, floor)`, bump on a new turn and on divergence. Re-dispatch in-doubt calls with the ledger's key string verbatim.

## 2. `0017.000` — import trusts per-handle seal and taint from an untrusted envelope

Session `taint_mask` is floored and `turn_epoch` is floored. `guestReadable` and per-handle `taintMaskHex` are restored from the envelope the RFC itself calls untrusted worker output.

`guest_readable: false` is what makes `artifacts.text` / `lines` / `grep` throw `FLAG_CAP_DENIED` (`artifacts.rs`). A compromised worker can export the same bytes with `guestReadable: true` and `taintMaskHex: "0x0"`. After import, the new guest can read the secret. The session floor does not close that. A read latches only the handle's mask, which is now zero, so `forbids_taint` sinks never see the bit.

Apply the same monotonic rule per handle. Imported `taint` is `envelope | host_floor`. Imported `guest_readable` stays false unless the host's own record says it was readable. If the host has no independent record, import the bytes sealed.

## 3. `0017.002` — `rollbackOnInvalidResult` is not an undo of the turn

The gate captures a pre-turn `Checkpoint`, runs the turn, then on schema mismatch rolls the heap back and keeps the bumped `turn_epoch` and spent `TaskBudget`. External tool effects are not in that checkpoint. `StageDryRun` already treats `Effect` / `Idempotent` as irreversible (`tools/dispatch.rs`).

Structured-extraction turns are the stated client, and they call tools before returning a JSON object. Rollback restores `counter` and leaves the write committed. The next plain `run` uses a new epoch, so the same tool and arguments get a new idempotency key and run again. `0017.000`'s `effectLedger` is what would make a retry safe, and this path does not require it.

Validate `result_json` and return `result_schema_invalid` with the effect ledger. Roll the heap back only when that ledger has no dispatched `Effect` or `Idempotent` call. Otherwise leave the committed heap in place so repair-and-resume is the retry.

## 4. `0017.002` — own keys of `globalThis` are not the global environment

`global_obj` is created with `Object.prototype` as its prototype (`intrinsics.rs`: `alloc_object_with_proto(vm, op, 64)`). `toString`, `valueOf`, `hasOwnProperty`, `isPrototypeOf`, `propertyIsEnumerable`, `toLocaleString`, and `constructor` resolve as bare identifiers. They are not own keys of `globalThis`.

`freeze_global_this` defaults to true (`sandbox.rs`). The RFC makes an unguarded miss `E_UNBOUND_IDENT` at error severity, which blocks the turn. The conformance oracle never calls `hasOwnProperty` as a free identifier, so the acceptance test stays green.

Build the allowlist by walking the prototype chain and taking every own string key, enumerable or not, the same way the output-schema check already ignores `Object.prototype` methods. Keep the error severity only for names absent from that set.

`0017.001` matches the existing cBPF subset, the aarch64 numbers match `libc`'s generic table, and `request_abort()` is already polled from `ibex_slow_budget` every fuel slice, including when fuel is `u64::MAX`. `0017.003` stays inside Oxc and the host-side artifact bytes. Neither one needs a new approach.

**Verdict:** `revise-then-implement`. **Confidence:** 82%.
