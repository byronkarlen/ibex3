package main

import (
	"encoding/binary"
	"flag"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"time"
	"unsafe"
)

const (
	dt           = 1.0 / 240.0
	bounds       = 100.0
	twoBounds    = 200.0
	halfBounds   = 50.0
	bounceDamp   = 0.9
	entitySize   = 24
	headerSize   = 8
	snapshotStep = 200

	xorshiftSeed uint32 = 0x9E3779B9
	fnvOffset32  uint32 = 2166136261
	fnvPrime32   uint32 = 16777619
)

// Entity matches the packed 24-byte little-endian AoS layout (6 x f32).
type Entity struct {
	X  float32
	Y  float32
	VX float32
	VY float32
	AX float32
	AY float32
}

type TickResult struct {
	DAX   float64
	DAY   float64
	Bonus int64
}

func isLittleEndian() bool {
	var v uint16 = 1
	return *(*byte)(unsafe.Pointer(&v)) == 1
}

func initEntities(entities []Entity) {
	s := xorshiftSeed
	next := func() uint32 {
		s ^= s << 13
		s ^= s >> 17
		s ^= s << 5
		return s
	}
	for i := range entities {
		x := float32(next()%10000) * 0.01
		y := float32(next()%10000) * 0.01
		vx := (float32(next()%2000) - 1000.0) * 0.02
		vy := (float32(next()%2000) - 1000.0) * 0.02
		ax := (float32(next()%200) - 100.0) * 0.01
		ay := float32(-9.8)
		entities[i] = Entity{X: x, Y: y, VX: vx, VY: vy, AX: ax, AY: ay}
	}
}

func fnv1a32U32LE(h, v uint32) uint32 {
	h = (h ^ uint32(uint8(v))) * fnvPrime32
	h = (h ^ uint32(uint8(v>>8))) * fnvPrime32
	h = (h ^ uint32(uint8(v>>16))) * fnvPrime32
	h = (h ^ uint32(uint8(v>>24))) * fnvPrime32
	return h
}

func stepPhysicsAndHash(entities []Entity) (q0, q1, q2, q3 int, hash uint32) {
	h := fnvOffset32
	for i := range entities {
		e := &entities[i]
		ax32 := e.AX
		ay32 := e.AY
		x := float64(e.X)
		y := float64(e.Y)
		vx := float64(e.VX)
		vy := float64(e.VY)
		ax := float64(ax32)
		ay := float64(ay32)

		// Explicit float64(...) prevents FMA contraction so rounding is strict IEEE-754 f64.
		vx += float64(ax * dt)
		vy += float64(ay * dt)
		x += float64(vx * dt)
		y += float64(vy * dt)

		if x < 0.0 {
			x = -x
			vx = -vx * bounceDamp
		} else if x > bounds {
			x = twoBounds - x
			vx = -vx * bounceDamp
		}
		if y < 0.0 {
			y = -y
			vy = -vy * bounceDamp
		} else if y > bounds {
			y = twoBounds - y
			vy = -vy * bounceDamp
		}

		fx := float32(x)
		fy := float32(y)
		fvx := float32(vx)
		fvy := float32(vy)
		e.X = fx
		e.Y = fy
		e.VX = fvx
		e.VY = fvy

		if fx >= halfBounds {
			if fy >= halfBounds {
				q3++
			} else {
				q1++
			}
		} else {
			if fy >= halfBounds {
				q2++
			} else {
				q0++
			}
		}

		h = fnv1a32U32LE(h, math.Float32bits(fx))
		h = fnv1a32U32LE(h, math.Float32bits(fy))
		h = fnv1a32U32LE(h, math.Float32bits(fvx))
		h = fnv1a32U32LE(h, math.Float32bits(fvy))
		h = fnv1a32U32LE(h, math.Float32bits(ax32))
		h = fnv1a32U32LE(h, math.Float32bits(ay32))
	}
	return q0, q1, q2, q3, h
}

func applyAccelDelta(entities []Entity, dax, day float64) {
	for i := range entities {
		e := &entities[i]
		e.AX = float32(float64(e.AX) + dax)
		e.AY = float32(float64(e.AY) + day)
	}
}

func onTick(tick, q0, q1, q2, q3 int, _ uint32) TickResult {
	var d03, d12 int
	if q0 > q3 {
		d03 = q0 - q3
	} else {
		d03 = q3 - q0
	}
	if q1 > q2 {
		d12 = q1 - q2
	} else {
		d12 = q2 - q1
	}
	bonus := int64(d03 + d12)

	var dax, day float64
	if tick%10 == 0 {
		if q0 > q1 {
			dax = 0.5
		} else {
			dax = -0.5
		}
		if q2 > q3 {
			day = 0.25
		} else {
			day = -0.25
		}
	}
	return TickResult{DAX: dax, DAY: day, Bonus: bonus}
}

func serializeEntitiesLE(dst []byte, entities []Entity) {
	for i, e := range entities {
		off := i * entitySize
		binary.LittleEndian.PutUint32(dst[off+0:off+4], math.Float32bits(e.X))
		binary.LittleEndian.PutUint32(dst[off+4:off+8], math.Float32bits(e.Y))
		binary.LittleEndian.PutUint32(dst[off+8:off+12], math.Float32bits(e.VX))
		binary.LittleEndian.PutUint32(dst[off+12:off+16], math.Float32bits(e.VY))
		binary.LittleEndian.PutUint32(dst[off+16:off+20], math.Float32bits(e.AX))
		binary.LittleEndian.PutUint32(dst[off+20:off+24], math.Float32bits(e.AY))
	}
}

func writeSnapshot(path string, raw []byte, tickPlus1, hash uint32) error {
	binary.LittleEndian.PutUint32(raw[0:4], tickPlus1)
	binary.LittleEndian.PutUint32(raw[4:8], hash)
	return os.WriteFile(path, raw, 0o644)
}

func percentileUs(sortedNs []int64, q float64) float64 {
	n := len(sortedNs)
	if n == 0 {
		return 0
	}
	idx := int(math.Ceil(q*float64(n))) - 1
	if idx < 0 {
		idx = 0
	} else if idx >= n {
		idx = n - 1
	}
	return float64(sortedNs[idx]) / 1000.0
}

func main() {
	var (
		mode        string
		numEntities int
		numTicks    int
		snapDir     string
	)
	flag.StringVar(&mode, "mode", "aot", "execution mode (interp|aot, ignored by Go arm)")
	flag.IntVar(&numEntities, "entities", -1, "number of entities")
	flag.IntVar(&numTicks, "ticks", -1, "number of ticks")
	flag.StringVar(&snapDir, "snap-dir", "", "directory for binary snapshots")
	flag.Parse()

	if numEntities < 0 || numTicks < 0 || snapDir == "" {
		fmt.Fprintf(os.Stderr, "usage: %s [--mode interp|aot] --entities <N> --ticks <T> --snap-dir <dir>\n", os.Args[0])
		os.Exit(2)
	}
	if err := os.MkdirAll(snapDir, 0o755); err != nil {
		fmt.Fprintf(os.Stderr, "failed to create snap-dir: %v\n", err)
		os.Exit(1)
	}

	littleEndian := isLittleEndian() && unsafe.Sizeof(Entity{}) == entitySize

	var (
		raw      []byte
		entities []Entity
	)
	if littleEndian {
		// Single 8-byte-aligned buffer: 8-byte header followed by N * 24-byte entities.
		words := make([]uint64, 1+numEntities*3)
		raw = unsafe.Slice((*byte)(unsafe.Pointer(&words[0])), headerSize+numEntities*entitySize)
		if numEntities > 0 {
			entities = unsafe.Slice((*Entity)(unsafe.Pointer(&words[1])), numEntities)
		}
	} else {
		raw = make([]byte, headerSize+numEntities*entitySize)
		entities = make([]Entity, numEntities)
	}

	initEntities(entities)

	tickNs := make([]int64, numTicks)
	var totalScore int64
	var finalHash uint32

	for t := 0; t < numTicks; t++ {
		start := time.Now()

		q0, q1, q2, q3, hash := stepPhysicsAndHash(entities)

		res := onTick(t, q0, q1, q2, q3, hash)
		totalScore += res.Bonus
		if res.DAX != 0.0 || res.DAY != 0.0 {
			applyAccelDelta(entities, res.DAX, res.DAY)
		}

		if (t+1)%snapshotStep == 0 || t+1 == numTicks {
			if !littleEndian {
				serializeEntitiesLE(raw[headerSize:], entities)
			}
			snapPath := filepath.Join(snapDir, "snap_"+strconv.Itoa(t+1)+".bin")
			if err := writeSnapshot(snapPath, raw, uint32(t+1), hash); err != nil {
				fmt.Fprintf(os.Stderr, "failed to write snapshot %s: %v\n", snapPath, err)
				os.Exit(1)
			}
		}

		tickNs[t] = time.Since(start).Nanoseconds()
		finalHash = hash
	}

	var sumNs int64
	for _, ns := range tickNs {
		sumNs += ns
	}
	slices.Sort(tickNs)

	var meanUs, p50Us, p99Us, p999Us, maxUs float64
	if numTicks > 0 {
		meanUs = float64(sumNs) / float64(numTicks) / 1000.0
		p50Us = percentileUs(tickNs, 0.50)
		p99Us = percentileUs(tickNs, 0.99)
		p999Us = percentileUs(tickNs, 0.999)
		maxUs = float64(tickNs[numTicks-1]) / 1000.0
	}

	fmt.Printf("OK %08x %d %.3f %.3f %.3f %.3f %.3f\n",
		finalHash, totalScore, meanUs, p50Us, p99Us, p999Us, maxUs)
}
