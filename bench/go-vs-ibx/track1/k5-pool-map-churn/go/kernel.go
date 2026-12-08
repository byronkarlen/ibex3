package main

// ChurnState holds the persistent generational slot pool and key-to-slot map
// state across sequential churn batches.
type ChurnState struct {
	gens      []int32
	freeList  []int32
	slotVals  []int32
	keyToSlot map[int32]int32
	nextFresh int32
	freeTop   int32
	liveCount int32
}

// NewChurnState allocates a ChurnState with pre-sized generational slot pool
// slices of length slotCap and a key-to-slot map hinted for mapCap entries.
func NewChurnState(slotCap int, mapCap int) *ChurnState {
	if slotCap < 0 {
		slotCap = 0
	}
	if mapCap < 0 {
		mapCap = 0
	}
	return &ChurnState{
		gens:      make([]int32, slotCap),
		freeList:  make([]int32, slotCap),
		slotVals:  make([]int32, slotCap),
		keyToSlot: make(map[int32]int32, mapCap),
	}
}

// RunChurnBatch executes numOps commands encoded as 3 consecutive int32 values
// per command (kind, key, val) in ops, updating s in place and returning the
// wrapping 32-bit checksum starting from initChecksum.
func (s *ChurnState) RunChurnBatch(ops []int32, numOps int32, initChecksum int32) int32 {
	if numOps <= 0 {
		return initChecksum
	}
	ops = ops[:int(numOps)*3]

	keyToSlot := s.keyToSlot
	slotVals := s.slotVals
	gens := s.gens
	freeList := s.freeList
	nextFresh := s.nextFresh
	freeTop := s.freeTop
	liveCount := s.liveCount
	checksum := initChecksum

	for ; len(ops) >= 3; ops = ops[3:] {
		kind := ops[0]
		key := ops[1]
		switch kind {
		case 0: // upsert (key, val)
			val := ops[2]
			if slot, ok := keyToSlot[key]; ok {
				slotVals[slot] = val
			} else {
				if freeTop > 0 {
					freeTop--
					slot = freeList[freeTop]
				} else {
					if int(nextFresh) >= len(slotVals) {
						continue
					}
					slot = nextFresh
					nextFresh++
				}
				liveCount++
				slotVals[slot] = val
				keyToSlot[key] = slot
			}
		case 1: // lookup key
			if slot, ok := keyToSlot[key]; ok {
				checksum = checksum*31 + slotVals[slot]
			} else {
				checksum = checksum*31 - 1
			}
		case 2: // delete key
			if slot, ok := keyToSlot[key]; ok {
				delete(keyToSlot, key)
				gens[slot]++
				freeList[freeTop] = slot
				freeTop++
				liveCount--
			}
		}
	}

	s.nextFresh = nextFresh
	s.freeTop = freeTop
	s.liveCount = liveCount
	return checksum
}

// LiveCount returns the number of currently live keys in the pool and map.
func (s *ChurnState) LiveCount() int32 {
	return s.liveCount
}
