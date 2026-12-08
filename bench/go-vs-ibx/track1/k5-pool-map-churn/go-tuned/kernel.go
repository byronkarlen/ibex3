package main

import (
	"math/bits"
	"unsafe"
)

const fibMul32 uint32 = 0x9E3779B9

type ChurnState struct {
	// Flat open-addressed linear-probing table over a single pre-allocated slice.
	// Each uint64 packs key (low 32 bits) and 1-based slot index (high 32 bits).
	// Entry == 0 means empty; occupied entries have slot in 1..slotCap.
	entries []uint64
	mask    uintptr
	shift   uint
	mul     uint32

	// Generational slot pool (1-based slots 1..slotCap; slot 0 is unused sentinel).
	slotVals  []int32
	gens      []int32
	freeList  []int32
	nextFresh int32
	freeTop   int32
	liveCount int32
}

func NewChurnState(slotCap int, mapCap int) *ChurnState {
	if slotCap < 1 {
		slotCap = 1
	}
	// Power-of-two table capacity strictly greater than slotCap so at least one
	// empty bucket always exists and linear probing always terminates.
	capPow2 := 2
	for capPow2 < mapCap || capPow2 <= slotCap {
		capPow2 <<= 1
	}
	shift := uint(32 - bits.TrailingZeros(uint(capPow2)))

	return &ChurnState{
		entries:   make([]uint64, capPow2),
		mask:      uintptr(capPow2 - 1),
		shift:     shift,
		mul:       fibMul32,
		slotVals:  make([]int32, slotCap+1),
		gens:      make([]int32, slotCap+1),
		freeList:  make([]int32, slotCap),
		nextFresh: 1,
	}
}

func (s *ChurnState) RunChurnBatch(ops []int32, numOps int32, initChecksum int32) int32 {
	if numOps <= 0 {
		return initChecksum
	}
	n := int(numOps)
	if n*3 > len(ops) {
		n = len(ops) / 3
	}
	if n == 0 {
		return initChecksum
	}

	entBase := unsafe.Pointer(unsafe.SliceData(s.entries))
	valBase := unsafe.Pointer(unsafe.SliceData(s.slotVals))
	genBase := unsafe.Pointer(unsafe.SliceData(s.gens))
	freeBase := unsafe.Pointer(unsafe.SliceData(s.freeList))
	slotLimit := uintptr(len(s.slotVals))
	mask := s.mask
	shift := s.shift & 31
	mul := s.mul

	nextFresh := uintptr(s.nextFresh)
	freeTop := uintptr(s.freeTop)
	liveCount := s.liveCount
	checksum := initChecksum

	p := unsafe.Pointer(unsafe.SliceData(ops))
	for rem := n; ; {
		op := (*[3]int32)(p)
		kind := op[0]
		key := op[1]

		x := uint32(key)
		idx := uintptr((x^(x>>16))*mul) >> shift

		switch kind {
		case 1: // lookup key
			for {
				e := *(*uint64)(unsafe.Add(entBase, (idx&mask)*8))
				if e == 0 {
					checksum = checksum*31 - 1
					break
				}
				if int32(e) == key {
					checksum = checksum*31 + *(*int32)(unsafe.Add(valBase, uintptr(e>>32)*4))
					break
				}
				idx++
			}

		case 0: // upsert (key, val)
			val := op[2]
			for {
				ep := (*uint64)(unsafe.Add(entBase, (idx&mask)*8))
				e := *ep
				if e == 0 {
					var slot uintptr
					if freeTop > 0 {
						freeTop--
						slot = uintptr(*(*uint32)(unsafe.Add(freeBase, freeTop*4)))
					} else {
						if nextFresh >= slotLimit {
							panic("slot pool exhausted")
						}
						slot = nextFresh
						nextFresh++
					}
					liveCount++
					*(*int32)(unsafe.Add(valBase, slot*4)) = val
					*ep = uint64(uint32(key)) | (uint64(slot) << 32)
					break
				}
				if int32(e) == key {
					*(*int32)(unsafe.Add(valBase, uintptr(e>>32)*4)) = val
					break
				}
				idx++
			}

		case 2: // delete key
			for {
				e := *(*uint64)(unsafe.Add(entBase, (idx&mask)*8))
				if e == 0 {
					break
				}
				if int32(e) == key {
					slot := uintptr(e >> 32)
					*(*int32)(unsafe.Add(genBase, slot*4))++
					*(*int32)(unsafe.Add(freeBase, freeTop*4)) = int32(slot)
					freeTop++
					liveCount--

					// Backward-shift deletion (Knuth Algorithm R): zero tombstones.
					hole := idx
					j := hole + 1
					for {
						ej := *(*uint64)(unsafe.Add(entBase, (j&mask)*8))
						if ej == 0 {
							*(*uint64)(unsafe.Add(entBase, (hole&mask)*8)) = 0
							break
						}
						kx := uint32(ej)
						h := uintptr((kx^(kx>>16))*mul) >> shift
						if ((hole - h) & mask) < ((j - h) & mask) {
							*(*uint64)(unsafe.Add(entBase, (hole&mask)*8)) = ej
							hole = j
						}
						j++
					}
					break
				}
				idx++
			}
		}

		rem--
		if rem == 0 {
			break
		}
		p = unsafe.Add(p, 12)
	}

	s.nextFresh = int32(nextFresh)
	s.freeTop = int32(freeTop)
	s.liveCount = liveCount
	return checksum
}

func (s *ChurnState) LiveCount() int32 {
	return s.liveCount
}
