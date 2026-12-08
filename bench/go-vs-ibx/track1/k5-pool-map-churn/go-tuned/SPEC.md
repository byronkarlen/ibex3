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

## Go Target (`kernel.go`)
Write high-performance zero-allocation tuned Go in `kernel.go` (package `main`, NO Go `map` — flat open-addressed linear-probing table over pre-allocated slices + generational slot pool).
Implement in `package main`:
```go
type ChurnState struct { /* your fields */ }
func NewChurnState(slotCap int, mapCap int) *ChurnState
func (s *ChurnState) RunChurnBatch(ops []int32, numOps int32, initChecksum int32) int32
func (s *ChurnState) LiveCount() int32
```
Run `go test -v ./...` to verify exact checksum parity.
