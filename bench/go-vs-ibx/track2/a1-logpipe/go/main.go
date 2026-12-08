package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"os"
	"strings"
	"time"
)

const numServices = 9

var serviceNames = [numServices]string{
	"auth",
	"pay",
	"edge",
	"api",
	"billing",
	"search",
	"media",
	"notify",
	"other",
}

var (
	pathHealth   = []byte("/health")
	prefixUsers  = []byte("/api/users/")
	prefixOrders = []byte("/api/orders/")
)

type serviceAgg struct {
	count     int64
	errCount  int64
	slowCount int64
	totalMs   int64
	maxMs     int64
}

type aggregator struct {
	totalLines    int64
	totalErrLines int64
	bucketCounts  [4]int64
	services      [numServices]serviceAgg
}

type alertResult struct {
	severity string
	score    int64
}

type serviceSummary struct {
	Svc       string `json:"svc"`
	Count     int64  `json:"count"`
	ErrCount  int64  `json:"errCount"`
	SlowCount int64  `json:"slowCount"`
	MaxMs     int64  `json:"maxMs"`
	Severity  string `json:"severity"`
	Score     int64  `json:"score"`
}

type reportOutput struct {
	TotalLines    int64                       `json:"totalLines"`
	ErrLines      int64                       `json:"errLines"`
	Buckets       [4]int64                    `json:"buckets"`
	AlertScoreSum int64                       `json:"alertScoreSum"`
	Services      [numServices]serviceSummary `json:"services"`
}

const (
	seenLvl uint8 = 1 << iota
	seenSvc
	seenPath
	seenMs
	seenAll = seenLvl | seenSvc | seenPath | seenMs
)

const (
	parseInvalid = 0
	parseOK      = 1
	parseFall    = 2
)

func main() {
	inPath, outPath, err := parseArgs(os.Args[1:])
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\nusage: %s [--mode interp|aot] <input.ndjson> <out.json>\n", err, os.Args[0])
		os.Exit(1)
	}

	start := time.Now()

	agg, err := ingestFile(inPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error reading %s: %v\n", inPath, err)
		os.Exit(1)
	}

	report := buildReport(&agg)
	outBytes, err := json.Marshal(report)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error marshaling report: %v\n", err)
		os.Exit(1)
	}

	if err := os.WriteFile(outPath, outBytes, 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "error writing %s: %v\n", outPath, err)
		os.Exit(1)
	}

	outHash := fnv1a32(outBytes)
	execMs := float64(time.Since(start).Nanoseconds()) / 1e6

	fmt.Printf("OK %d %d %d %08x %.2f\n",
		report.TotalLines,
		report.ErrLines,
		report.AlertScoreSum,
		outHash,
		execMs,
	)
}

func parseArgs(args []string) (inPath, outPath string, err error) {
	pos := make([]string, 0, 2)
	for i := 0; i < len(args); i++ {
		arg := args[i]
		if arg == "--mode" {
			if i+1 >= len(args) {
				return "", "", fmt.Errorf("missing value for --mode")
			}
			i++
			continue
		}
		if strings.HasPrefix(arg, "--mode=") {
			continue
		}
		pos = append(pos, arg)
	}
	if len(pos) != 2 {
		return "", "", fmt.Errorf("expected 2 positional arguments, got %d", len(pos))
	}
	return pos[0], pos[1], nil
}

func ingestFile(path string) (aggregator, error) {
	var agg aggregator

	f, err := os.Open(path)
	if err != nil {
		return agg, err
	}
	defer f.Close()

	br := bufio.NewReaderSize(f, 256*1024)
	var longLine []byte
	firstLine := true

	for {
		frag, readErr := br.ReadSlice('\n')
		if readErr == bufio.ErrBufferFull {
			longLine = append(longLine, frag...)
			continue
		}

		var line []byte
		if len(longLine) > 0 {
			longLine = append(longLine, frag...)
			line = longLine
			longLine = longLine[:0]
		} else {
			line = frag
		}

		if firstLine {
			firstLine = false
			line = bytes.TrimPrefix(line, []byte{0xEF, 0xBB, 0xBF})
		}

		if len(line) > 0 {
			processLine(line, &agg)
		}

		if readErr != nil {
			if readErr == io.EOF {
				break
			}
			return agg, readErr
		}
	}

	return agg, nil
}

func processLine(line []byte, agg *aggregator) {
	lvl, svcIdx, bucket, ms, ok := parseLogLine(line)
	if !ok {
		return
	}

	agg.totalLines++
	agg.bucketCounts[bucket]++

	s := &agg.services[svcIdx]
	s.count++
	if lvl >= 3 {
		s.errCount++
		agg.totalErrLines++
	}
	if ms >= 100 {
		s.slowCount++
	}
	s.totalMs += ms
	if ms > s.maxMs {
		s.maxMs = ms
	}
}

func parseLogLine(line []byte) (lvl int64, svcIdx int, bucket int, ms int64, ok bool) {
	n := len(line)
	i := skipWS(line, 0)
	if i >= n || line[i] != '{' {
		return 0, 0, 0, 0, false
	}
	i = skipWS(line, i+1)
	if i >= n || line[i] == '}' {
		return 0, 0, 0, 0, false
	}

	var seen uint8

	for {
		i = skipWS(line, i)
		if i >= n || line[i] != '"' {
			return 0, 0, 0, 0, false
		}
		kStart := i + 1
		kEnd, st := scanPlainString(line, kStart)
		if st == parseFall {
			return parseLogLineFallback(line)
		}
		if st == parseInvalid {
			return 0, 0, 0, 0, false
		}
		key := line[kStart:kEnd]
		i = skipWS(line, kEnd+1)
		if i >= n || line[i] != ':' {
			return 0, 0, 0, 0, false
		}
		i = skipWS(line, i+1)
		if i >= n {
			return 0, 0, 0, 0, false
		}

		switch string(key) {
		case "lvl":
			v, next, numSt := parseFastInt64(line, i)
			if numSt == parseFall {
				return parseLogLineFallback(line)
			}
			if numSt == parseInvalid {
				return 0, 0, 0, 0, false
			}
			lvl = v
			seen |= seenLvl
			i = next

		case "ms":
			v, next, numSt := parseFastInt64(line, i)
			if numSt == parseFall {
				return parseLogLineFallback(line)
			}
			if numSt == parseInvalid {
				return 0, 0, 0, 0, false
			}
			ms = v
			seen |= seenMs
			i = next

		case "svc":
			if line[i] != '"' {
				return parseLogLineFallback(line)
			}
			vStart := i + 1
			vEnd, strSt := scanPlainString(line, vStart)
			if strSt == parseFall {
				return parseLogLineFallback(line)
			}
			if strSt == parseInvalid {
				return 0, 0, 0, 0, false
			}
			svcIdx = mapService(line[vStart:vEnd])
			seen |= seenSvc
			i = vEnd + 1

		case "path":
			if line[i] != '"' {
				return parseLogLineFallback(line)
			}
			vStart := i + 1
			vEnd, strSt := scanPlainString(line, vStart)
			if strSt == parseFall {
				return parseLogLineFallback(line)
			}
			if strSt == parseInvalid {
				return 0, 0, 0, 0, false
			}
			bucket = mapBucket(line[vStart:vEnd])
			seen |= seenPath
			i = vEnd + 1

		default:
			next, skipSt := skipSimpleValue(line, i)
			if skipSt == parseFall {
				return parseLogLineFallback(line)
			}
			if skipSt == parseInvalid {
				return 0, 0, 0, 0, false
			}
			i = next
		}

		i = skipWS(line, i)
		if i >= n {
			return 0, 0, 0, 0, false
		}
		if line[i] == ',' {
			i++
			continue
		}
		if line[i] == '}' {
			i = skipWS(line, i+1)
			if i != n {
				return 0, 0, 0, 0, false
			}
			return lvl, svcIdx, bucket, ms, seen == seenAll
		}
		return 0, 0, 0, 0, false
	}
}

func parseLogLineFallback(line []byte) (lvl int64, svcIdx int, bucket int, ms int64, ok bool) {
	var obj map[string]json.RawMessage
	if err := json.Unmarshal(line, &obj); err != nil || obj == nil {
		return 0, 0, 0, 0, false
	}
	rawLvl, hasLvl := obj["lvl"]
	rawSvc, hasSvc := obj["svc"]
	rawPath, hasPath := obj["path"]
	rawMs, hasMs := obj["ms"]
	if !hasLvl || !hasSvc || !hasPath || !hasMs {
		return 0, 0, 0, 0, false
	}

	var lvlVal, msVal *float64
	var svcPtr, pathPtr *string
	if err := json.Unmarshal(rawLvl, &lvlVal); err != nil || lvlVal == nil || math.IsNaN(*lvlVal) || math.IsInf(*lvlVal, 0) {
		return 0, 0, 0, 0, false
	}
	if err := json.Unmarshal(rawMs, &msVal); err != nil || msVal == nil || math.IsNaN(*msVal) || math.IsInf(*msVal, 0) {
		return 0, 0, 0, 0, false
	}
	if err := json.Unmarshal(rawSvc, &svcPtr); err != nil || svcPtr == nil {
		return 0, 0, 0, 0, false
	}
	if err := json.Unmarshal(rawPath, &pathPtr); err != nil || pathPtr == nil {
		return 0, 0, 0, 0, false
	}

	return int64(*lvlVal), mapServiceStr(*svcPtr), mapBucketStr(*pathPtr), int64(*msVal), true
}

func skipWS(b []byte, i int) int {
	for i < len(b) {
		switch b[i] {
		case ' ', '\t', '\r', '\n':
			i++
		default:
			return i
		}
	}
	return i
}

// scanPlainString scans from the first byte after '"' until the closing '"'.
// Returns parseFall if an escape sequence is encountered.
func scanPlainString(b []byte, i int) (end int, status int) {
	for i < len(b) {
		c := b[i]
		if c == '"' {
			return i, parseOK
		}
		if c == '\\' {
			return 0, parseFall
		}
		if c < 0x20 {
			return 0, parseInvalid
		}
		i++
	}
	return 0, parseInvalid
}

func skipSimpleString(b []byte, i int) (next int, status int) {
	// b[i] is '"'
	i++
	for i < len(b) {
		c := b[i]
		if c == '"' {
			return i + 1, parseOK
		}
		if c == '\\' {
			i++
			if i >= len(b) {
				return 0, parseInvalid
			}
			switch b[i] {
			case '"', '\\', '/', 'b', 'f', 'n', 'r', 't':
				i++
			case 'u':
				return 0, parseFall
			default:
				return 0, parseInvalid
			}
			continue
		}
		if c < 0x20 {
			return 0, parseInvalid
		}
		i++
	}
	return 0, parseInvalid
}

func parseFastInt64(b []byte, i int) (val int64, next int, status int) {
	n := len(b)
	neg := false
	if i < n && b[i] == '-' {
		neg = true
		i++
	}
	if i >= n || b[i] < '0' || b[i] > '9' {
		return 0, 0, parseFall
	}
	if b[i] == '0' {
		i++
		if i < n {
			c := b[i]
			if c >= '0' && c <= '9' {
				return 0, 0, parseInvalid
			}
			if c == '.' || c == 'e' || c == 'E' {
				return 0, 0, parseFall
			}
		}
		return 0, i, parseOK
	}

	var v int64
	digits := 0
	for i < n {
		c := b[i]
		if c < '0' || c > '9' {
			if c == '.' || c == 'e' || c == 'E' {
				return 0, 0, parseFall
			}
			break
		}
		digits++
		if digits > 18 {
			return 0, 0, parseFall
		}
		v = v*10 + int64(c-'0')
		i++
	}
	if neg {
		v = -v
	}
	return v, i, parseOK
}

func skipSimpleValue(b []byte, i int) (next int, status int) {
	n := len(b)
	switch b[i] {
	case '"':
		return skipSimpleString(b, i)
	case '-', '0', '1', '2', '3', '4', '5', '6', '7', '8', '9':
		_, next, st := parseFastInt64(b, i)
		return next, st
	case 't':
		if i+4 <= n && string(b[i:i+4]) == "true" {
			return i + 4, parseOK
		}
		return 0, parseInvalid
	case 'f':
		if i+5 <= n && string(b[i:i+5]) == "false" {
			return i + 5, parseOK
		}
		return 0, parseInvalid
	case 'n':
		if i+4 <= n && string(b[i:i+4]) == "null" {
			return i + 4, parseOK
		}
		return 0, parseInvalid
	default:
		return 0, parseFall
	}
}

func mapService(b []byte) int {
	switch string(b) {
	case "auth":
		return 0
	case "pay":
		return 1
	case "edge":
		return 2
	case "api":
		return 3
	case "billing":
		return 4
	case "search":
		return 5
	case "media":
		return 6
	case "notify":
		return 7
	default:
		return 8
	}
}

func mapServiceStr(s string) int {
	switch s {
	case "auth":
		return 0
	case "pay":
		return 1
	case "edge":
		return 2
	case "api":
		return 3
	case "billing":
		return 4
	case "search":
		return 5
	case "media":
		return 6
	case "notify":
		return 7
	default:
		return 8
	}
}

func mapBucket(b []byte) int {
	if bytes.Equal(b, pathHealth) {
		return 0
	}
	if bytes.HasPrefix(b, prefixUsers) {
		return 1
	}
	if bytes.HasPrefix(b, prefixOrders) {
		return 2
	}
	return 3
}

func mapBucketStr(s string) int {
	if s == "/health" {
		return 0
	}
	if strings.HasPrefix(s, "/api/users/") {
		return 1
	}
	if strings.HasPrefix(s, "/api/orders/") {
		return 2
	}
	return 3
}

func buildReport(agg *aggregator) reportOutput {
	out := reportOutput{
		TotalLines: agg.totalLines,
		ErrLines:   agg.totalErrLines,
		Buckets:    agg.bucketCounts,
	}

	var scoreSum int64
	for i := 0; i < numServices; i++ {
		s := agg.services[i]
		name := serviceNames[i]
		alert := evalAlert(name, s.count, s.errCount, s.slowCount, s.totalMs, s.maxMs)
		scoreSum += alert.score
		out.Services[i] = serviceSummary{
			Svc:       name,
			Count:     s.count,
			ErrCount:  s.errCount,
			SlowCount: s.slowCount,
			MaxMs:     s.maxMs,
			Severity:  alert.severity,
			Score:     alert.score,
		}
	}
	out.AlertScoreSum = scoreSum
	return out
}

func evalAlert(_ string, count, errCount, slowCount, totalMs, maxMs int64) alertResult {
	if count == 0 {
		return alertResult{severity: "ok", score: 0}
	}

	errPermille := floorDiv(errCount*1000, count)
	slowPermille := floorDiv(slowCount*1000, count)
	avgMs := floorDiv(totalMs, count)

	score := errPermille*3 + slowPermille
	if maxMs > 200 {
		score += 50
	}
	if avgMs > 80 {
		score += 25
	}

	severity := "ok"
	if score >= 400 {
		severity = "crit"
	} else if score >= 150 {
		severity = "warn"
	}

	return alertResult{severity: severity, score: score}
}

func floorDiv(a, b int64) int64 {
	q := a / b
	r := a % b
	if r != 0 && (a < 0) != (b < 0) {
		q--
	}
	return q
}

func fnv1a32(data []byte) uint32 {
	const (
		offset32 = 2166136261
		prime32  = 16777619
	)
	var h uint32 = offset32
	for _, b := range data {
		h ^= uint32(b)
		h *= prime32
	}
	return h
}
