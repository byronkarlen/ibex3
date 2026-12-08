package main

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

const (
	fnvOffset32 uint32 = 2166136261
	fnvPrime32  uint32 = 16777619
)

var (
	startTable [256]byte
	contTable  [256]byte
)

func init() {
	for c := byte('a'); c <= 'z'; c++ {
		startTable[c] = c
		contTable[c] = c
	}
	for c := byte('A'); c <= 'Z'; c++ {
		lc := c + ('a' - 'A')
		startTable[c] = lc
		contTable[c] = lc
	}
	startTable['_'] = '_'
	contTable['_'] = '_'
	for c := byte('0'); c <= '9'; c++ {
		contTable[c] = c
	}
}

func fnv1a32String(s string) uint32 {
	h := fnvOffset32
	for i := 0; i < len(s); i++ {
		h ^= uint32(s[i])
		h *= fnvPrime32
	}
	return h
}

func fnv1a32Lower(s string) uint32 {
	h := fnvOffset32
	for i := 0; i < len(s); i++ {
		b := s[i]
		if b >= 'A' && b <= 'Z' {
			b += 'a' - 'A'
		}
		h ^= uint32(b)
		h *= fnvPrime32
	}
	return h
}

type u32Set struct {
	slots   []uint32
	mask    uint32
	count   int
	growAt  int
	hasZero bool
}

func newU32Set(initialCap int) *u32Set {
	size := 1024
	for size < initialCap {
		size <<= 1
	}
	return &u32Set{
		slots:  make([]uint32, size),
		mask:   uint32(size - 1),
		growAt: size >> 1,
	}
}

func (s *u32Set) add(h uint32) {
	if h == 0 {
		s.hasZero = true
		return
	}
	idx := (h ^ (h >> 16)) & s.mask
	for {
		cur := s.slots[idx]
		if cur == h {
			return
		}
		if cur == 0 {
			s.slots[idx] = h
			s.count++
			if s.count >= s.growAt {
				s.grow()
			}
			return
		}
		idx = (idx + 1) & s.mask
	}
}

func (s *u32Set) grow() {
	oldSlots := s.slots
	newSize := len(oldSlots) << 1
	newSlots := make([]uint32, newSize)
	newMask := uint32(newSize - 1)
	for _, h := range oldSlots {
		if h == 0 {
			continue
		}
		idx := (h ^ (h >> 16)) & newMask
		for newSlots[idx] != 0 {
			idx = (idx + 1) & newMask
		}
		newSlots[idx] = h
	}
	s.slots = newSlots
	s.mask = newMask
	s.growAt = newSize >> 1
}

func (s *u32Set) merge(other *u32Set) {
	if other.hasZero {
		s.hasZero = true
	}
	for _, h := range other.slots {
		if h != 0 {
			s.add(h)
		}
	}
}

func (s *u32Set) len() int {
	if s.hasZero {
		return s.count + 1
	}
	return s.count
}

type fileEntry struct {
	relPath  string
	fullPath string
}

func hasIndexedExt(name string) bool {
	n := len(name)
	if n < 3 {
		return false
	}
	if name[n-3] != '.' {
		return false
	}
	c1, c2 := name[n-2], name[n-1]
	return (c1 == 't' && c2 == 's') ||
		(c1 == 'r' && c2 == 's') ||
		(c1 == 'g' && c2 == 'o') ||
		(c1 == 'm' && c2 == 'd')
}

func collectFiles(root string) ([]fileEntry, error) {
	var files []fileEntry
	var walk func(absDir, relPrefix string) error
	walk = func(absDir, relPrefix string) error {
		entries, err := os.ReadDir(absDir)
		if err != nil {
			return err
		}
		for _, e := range entries {
			name := e.Name()
			var rel string
			if relPrefix == "" {
				rel = name
			} else {
				rel = relPrefix + "/" + name
			}
			full := filepath.Join(absDir, name)
			if e.IsDir() {
				if err := walk(full, rel); err != nil {
					return err
				}
			} else if e.Type().IsRegular() && hasIndexedExt(name) {
				files = append(files, fileEntry{
					relPath:  rel,
					fullPath: full,
				})
			}
		}
		return nil
	}
	if err := walk(root, ""); err != nil {
		return nil, err
	}
	slices.SortFunc(files, func(a, b fileEntry) int {
		return strings.Compare(a.relPath, b.relPath)
	})
	return files, nil
}

func readFileReuse(path string, buf []byte) ([]byte, error) {
	f, err := os.Open(path)
	if err != nil {
		return buf[:0], err
	}
	defer f.Close()
	buf = buf[:0]
	for {
		if len(buf) == cap(buf) {
			newCap := cap(buf) * 2
			if newCap < 65536 {
				newCap = 65536
			}
			nb := make([]byte, len(buf), newCap)
			copy(nb, buf)
			buf = nb
		}
		n, err := f.Read(buf[len(buf):cap(buf)])
		buf = buf[:len(buf)+n]
		if err != nil {
			if err == io.EOF {
				return buf, nil
			}
			return buf, err
		}
	}
}

func tokenizeFile(data []byte, set *u32Set, qHashes []uint32, qMask1, qMask2 uint64, docTF []int) int64 {
	var total int64
	n := len(data)
	slots := set.slots
	mask := set.mask
	i := 0
	for i < n {
		lb := startTable[data[i]]
		if lb == 0 {
			i++
			continue
		}
		h := (fnvOffset32 ^ uint32(lb)) * fnvPrime32
		start := i
		i++
		for i < n {
			cb := contTable[data[i]]
			if cb == 0 {
				break
			}
			h = (h ^ uint32(cb)) * fnvPrime32
			i++
		}
		tokLen := i - start
		if tokLen >= 2 && tokLen <= 32 {
			total++
			if h == 0 {
				set.hasZero = true
			} else {
				idx := (h ^ (h >> 16)) & mask
				for {
					cur := slots[idx]
					if cur == h {
						break
					}
					if cur == 0 {
						slots[idx] = h
						set.count++
						if set.count >= set.growAt {
							set.grow()
							slots = set.slots
							mask = set.mask
						}
						break
					}
					idx = (idx + 1) & mask
				}
			}
			if (qMask1&(uint64(1)<<(h&63))) != 0 && (qMask2&(uint64(1)<<((h>>6)&63))) != 0 {
				for qi, qh := range qHashes {
					if h == qh {
						docTF[qi]++
					}
				}
			}
		}
	}
	return total
}

type docScore struct {
	relPath string
	score   int64
}

func parseArgs(args []string) (corpusDir string, queryTerms []uint32, err error) {
	var pos []string
	for i := 0; i < len(args); i++ {
		arg := args[i]
		if arg == "--mode" {
			if i+1 >= len(args) {
				return "", nil, fmt.Errorf("missing value for --mode")
			}
			i++
			continue
		}
		if strings.HasPrefix(arg, "--mode=") {
			continue
		}
		pos = append(pos, arg)
	}
	if len(pos) < 2 {
		return "", nil, fmt.Errorf("usage: fastindex [--mode interp|aot] <corpus-dir> <term1,term2,...>")
	}
	corpusDir = pos[0]
	rawTerms := strings.Split(pos[1], ",")
	queryTerms = make([]uint32, 0, len(rawTerms))
	for _, t := range rawTerms {
		t = strings.TrimSpace(t)
		if t == "" {
			continue
		}
		queryTerms = append(queryTerms, fnv1a32Lower(t))
	}
	return corpusDir, queryTerms, nil
}

type indexResult struct {
	filesIndexed int
	totalTokens  int64
	uniqueHashes int
	topHash      uint32
}

func indexCorpus(corpusDir string, qHashes []uint32) (indexResult, error) {
	files, err := collectFiles(corpusDir)
	if err != nil {
		return indexResult{}, fmt.Errorf("error walking %s: %w", corpusDir, err)
	}

	numFiles := len(files)
	numQ := len(qHashes)

	var qMask1, qMask2 uint64
	for _, qh := range qHashes {
		qMask1 |= uint64(1) << (qh & 63)
		qMask2 |= uint64(1) << ((qh >> 6) & 63)
	}

	tf := make([]int, numFiles*numQ)
	var totalTokens int64
	var globalSet *u32Set

	if numFiles < 32 {
		globalSet = newU32Set(4096)
		buf := make([]byte, 0, 65536)
		for i := 0; i < numFiles; i++ {
			data, err := readFileReuse(files[i].fullPath, buf)
			if err != nil {
				return indexResult{}, fmt.Errorf("error reading %s: %w", files[i].fullPath, err)
			}
			buf = data
			docTF := tf[i*numQ : (i+1)*numQ]
			totalTokens += tokenizeFile(data, globalSet, qHashes, qMask1, qMask2, docTF)
		}
	} else {
		numWorkers := runtime.GOMAXPROCS(0)
		if numWorkers > 8 {
			numWorkers = 8
		}
		if maxW := numFiles / 4; numWorkers > maxW {
			numWorkers = maxW
		}
		if numWorkers < 1 {
			numWorkers = 1
		}

		workerSets := make([]*u32Set, numWorkers)
		workerTotals := make([]int64, numWorkers)
		var nextIdx atomic.Int64
		var errOnce sync.Once
		var firstErr error
		var wg sync.WaitGroup

		for w := 0; w < numWorkers; w++ {
			wg.Add(1)
			go func(wid int) {
				defer wg.Done()
				localSet := newU32Set(8192)
				buf := make([]byte, 0, 65536)
				var localTotal int64
				for {
					idx := int(nextIdx.Add(1) - 1)
					if idx >= numFiles {
						break
					}
					data, err := readFileReuse(files[idx].fullPath, buf)
					if err != nil {
						errOnce.Do(func() {
							firstErr = fmt.Errorf("error reading %s: %w", files[idx].fullPath, err)
						})
						return
					}
					buf = data
					docTF := tf[idx*numQ : (idx+1)*numQ]
					localTotal += tokenizeFile(data, localSet, qHashes, qMask1, qMask2, docTF)
				}
				workerSets[wid] = localSet
				workerTotals[wid] = localTotal
			}(w)
		}
		wg.Wait()

		if firstErr != nil {
			return indexResult{}, firstErr
		}

		globalSet = workerSets[0]
		totalTokens = workerTotals[0]
		for w := 1; w < numWorkers; w++ {
			totalTokens += workerTotals[w]
			globalSet.merge(workerSets[w])
		}
	}

	df := make([]int, numQ)
	for i := 0; i < numFiles; i++ {
		base := i * numQ
		for q := 0; q < numQ; q++ {
			if tf[base+q] > 0 {
				df[q]++
			}
		}
	}

	idf := make([]int64, numQ)
	for q := 0; q < numQ; q++ {
		if df[q] > 0 {
			idf[q] = 1000 + int64(10000/df[q])
		}
	}

	var matches []docScore
	for i := 0; i < numFiles; i++ {
		base := i * numQ
		var score int64
		for q := 0; q < numQ; q++ {
			c := tf[base+q]
			if c > 0 {
				score += int64(c) * idf[q]
			}
		}
		if score > 0 {
			matches = append(matches, docScore{
				relPath: files[i].relPath,
				score:   score,
			})
		}
	}

	slices.SortFunc(matches, func(a, b docScore) int {
		if a.score != b.score {
			if a.score > b.score {
				return -1
			}
			return 1
		}
		return strings.Compare(a.relPath, b.relPath)
	})

	if len(matches) > 5 {
		matches = matches[:5]
	}

	var sb strings.Builder
	var numBuf [32]byte
	for i, m := range matches {
		if i > 0 {
			sb.WriteByte(',')
		}
		sb.WriteString(m.relPath)
		sb.WriteByte(':')
		sb.Write(strconv.AppendInt(numBuf[:0], m.score, 10))
	}
	topHash := fnv1a32String(sb.String())

	return indexResult{
		filesIndexed: numFiles,
		totalTokens:  totalTokens,
		uniqueHashes: globalSet.len(),
		topHash:      topHash,
	}, nil
}

func main() {
	startTime := time.Now()

	corpusDir, qHashes, err := parseArgs(os.Args[1:])
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}

	res, err := indexCorpus(corpusDir, qHashes)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}

	execMs := float64(time.Since(startTime).Microseconds()) / 1000.0
	fmt.Printf("OK %d %d %d %08x %.2f\n", res.filesIndexed, res.totalTokens, res.uniqueHashes, res.topHash, execMs)
}
