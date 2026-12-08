# k5-pool-map-churn: Generational SlotPool + Key-to-Slot Map Churn

Execute `numOps` commands encoded as 3 consecutive `i32`s per command in `ops` (`ops[3*i] = kind`,
`ops[3*i+1] = key`, `ops[3*i+2] = val`, where `key >= 1`), maintaining a bounded key -> slot map
(capacity `cap = 8192` slots, map table capacity `16384`, power of two; concurrent live keys never exceed `4096`):
- `kind == 0` (upsert `(key, val)`):
  - If `key` already exists in the map (pointing to `slot`), update `slotVals[slot] = val`.
  - Otherwise allocate a fresh slot from the generational slot pool (reusing freed slots via free-list
    before bumping `nextFresh`), store `slotVals[slot] = val`, and insert `(key -> slot)` into the map.
- `kind == 1` (lookup `key`):
  - If `key` is live in the map (pointing to `slot`), accumulate `checksum = (checksum * 31 + slotVals[slot])` (wrapping 32-bit).
  - Otherwise accumulate `checksum = (checksum * 31 - 1)` (wrapping 32-bit).
- `kind == 2` (delete `key`):
  - If `key` is live in the map (pointing to `slot`), free `slot` back into the generational pool
    (incrementing its generation so stale handles are invalid) and delete `key` from the map.
- Return the final wrapping `i32` `checksum`.
- State (`gens`, `freeList`, `slotVals`, `poolState`, `mapStates`, `mapKeys`, `mapVals`) is persistent across
  calls so callers can run batches sequentially (`poolState` = `[nextFresh, freeTop, liveCount]`).

## Ibex TS Target (`kernel.ibx.ts`)
Export:
```ts
export function runChurnBatch(
  ops: In<Int32Array>,
  numOps: i32,
  gens: InOut<Int32Array>,
  freeList: InOut<Int32Array>,
  slotVals: InOut<Int32Array>,
  poolState: InOut<Int32Array>,
  mapStates: InOut<Uint8Array>,
  mapKeys: InOut<Int32Array>,
  mapVals: InOut<Int32Array>,
  initChecksum: i32,
): i32
```
Requirements:
- Must include `certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact")`.
- Allowed preconditions: `numOps >= 0 && numOps <= 1000000 && ops.length >= numOps * 3 && gens.length === freeList.length && gens.length === slotVals.length && poolState.length >= 3 && mapStates.length > 0 && mapStates.length === mapKeys.length && mapStates.length === mapVals.length && (mapStates.length & (mapStates.length - 1)) === 0`.
- Use `@ibex/std/pool` (`slotAlloc`, `slotFree`) and `@ibex/std/map` (`bsMapI32Find`, `bsMapI32Insert`, `bsMapI32Delete`).
- Run `node smoke.mjs` to verify certification and exact checksum parity.
