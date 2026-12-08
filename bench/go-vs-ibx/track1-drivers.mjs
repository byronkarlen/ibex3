/**
 * Deterministic C11, Go, and Go-stdlib benchmark drivers for Track 1 (k1..k6).
 * Every arm generates bit-for-bit identical inputs via the same xorshift32 PRNG
 * and prints: OK <checksum> <mean_ms> <p50_us> <p99_us> <max_us>
 */

const C_TIMING_PREAMBLE = `
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

static uint32_t xorshift32(uint32_t *s) {
  uint32_t x = *s;
  x ^= x << 13;
  x ^= x >> 17;
  x ^= x << 5;
  *s = x;
  return x;
}

static uint32_t fnv1a32(const uint8_t *p, size_t n) {
  uint32_t h = 2166136261u;
  for (size_t i = 0; i < n; i++) {
    h ^= (uint32_t)p[i];
    h *= 16777619u;
  }
  return h;
}

static double now_us(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec * 1e-3;
}

static int cmp_double(const void *a, const void *b) {
  double da = *(const double *)a, db = *(const double *)b;
  return (da > db) - (da < db);
}

static void print_stats(const char *chk, double *us, int n) {
  qsort(us, (size_t)n, sizeof(double), cmp_double);
  double sum = 0.0;
  for (int i = 0; i < n; i++) sum += us[i];
  double mean_ms = (sum / (double)n) / 1000.0;
  double p50 = us[n / 2];
  double p99 = us[(n * 99) / 100];
  double mx = us[n - 1];
  printf("OK %s %.4f %.2f %.2f %.2f\\n", chk, mean_ms, p50, p99, mx);
}

static void parse_args(int argc, char **argv, int *warmup, int *runs) {
  for (int i = 1; i + 1 < argc; i++) {
    if (strcmp(argv[i], "--warmup") == 0) *warmup = atoi(argv[++i]);
    else if (strcmp(argv[i], "--runs") == 0) *runs = atoi(argv[++i]);
  }
}
`;

const GO_TIMING_PREAMBLE = `package main

import (
	"fmt"
	"os"
	"sort"
	"strconv"
	"time"
)

func xorshift32(s *uint32) uint32 {
	x := *s
	x ^= x << 13
	x ^= x >> 17
	x ^= x << 5
	*s = x
	return x
}

func fnv1a32(p []byte) uint32 {
	h := uint32(2166136261)
	for _, b := range p {
		h ^= uint32(b)
		h *= 16777619
	}
	return h
}

func parseArgs(defWarmup, defRuns int) (int, int) {
	w, r := defWarmup, defRuns
	for i := 1; i+1 < len(os.Args); i++ {
		switch os.Args[i] {
		case "--warmup":
			i++
			if v, err := strconv.Atoi(os.Args[i]); err == nil {
				w = v
			}
		case "--runs":
			i++
			if v, err := strconv.Atoi(os.Args[i]); err == nil {
				r = v
			}
		}
	}
	return w, r
}

func printStats(chk string, us []float64) {
	sort.Float64s(us)
	var sum float64
	for _, v := range us {
		sum += v
	}
	n := len(us)
	meanMs := (sum / float64(n)) / 1000.0
	fmt.Printf("OK %s %.4f %.2f %.2f %.2f\\n", chk, meanMs, us[n/2], us[(n*99)/100], us[n-1])
}
`;

export function makeK1Drivers() {
  const c = `${C_TIMING_PREAMBLE}
#include "kernel.h"

int main(int argc, char **argv) {
  int warmup = 3, runs = 15;
  parse_args(argc, argv, &warmup, &runs);
  const int N = 100000;
  const char *svcs[8] = {"auth","pay","edge","api-v2","billing","search","media","notify"};
  const char *msgs[4] = {"ok","slow \\\\\\"tx\\\\\\"","retry 2","timeout"};
  size_t cap = (size_t)N * 96;
  uint8_t *inp = (uint8_t *)malloc(cap);
  int32_t *starts = (int32_t *)malloc((size_t)N * sizeof(int32_t));
  int32_t *ends = (int32_t *)malloc((size_t)N * sizeof(int32_t));
  uint32_t rng = 0x12345678u;
  size_t pos = 0;
  for (int i = 0; i < N; i++) {
    uint32_t r = xorshift32(&rng);
    int lvl = (int)(r % 4);
    int ms = (int)((r >> 4) % 250);
    const char *svc = svcs[(r >> 12) & 7];
    const char *msg = msgs[(r >> 15) & 3];
    starts[i] = (int32_t)pos;
    int n = 0;
    if ((i & 1) == 0) {
      n = snprintf((char *)(inp + pos), cap - pos, "{\\"lvl\\":%d,\\"svc\\":\\"%s\\",\\"ms\\":%d,\\"msg\\":\\"%s\\"}", lvl, svc, ms, msg);
    } else {
      n = snprintf((char *)(inp + pos), cap - pos, "{\\"svc\\":\\"%s\\",\\"ms\\":%d,\\"lvl\\":%d,\\"msg\\":\\"%s\\"}", svc, ms, lvl, msg);
    }
    pos += (size_t)n;
    ends[i] = (int32_t)pos;
    inp[pos++] = '\\n';
  }
  uint32_t out_cap = (uint32_t)(N * 64);
  uint8_t *out = (uint8_t *)malloc(out_cap);
  int32_t written = 0;
  const char *trap = NULL;
  for (int w = 0; w < warmup; w++) {
    uint32_t st = ibx_filterJsonLogs(inp, (uint32_t)pos, starts, (uint32_t)N, ends, (uint32_t)N, N, 80, out, out_cap, &written, &trap);
    if (st != 0) { fprintf(stderr, "trap %u: %s\\n", st, trap ? trap : ""); return 2; }
  }
  double *samples = (double *)malloc((size_t)runs * sizeof(double));
  for (int r = 0; r < runs; r++) {
    double t0 = now_us();
    uint32_t st = ibx_filterJsonLogs(inp, (uint32_t)pos, starts, (uint32_t)N, ends, (uint32_t)N, N, 80, out, out_cap, &written, &trap);
    double t1 = now_us();
    if (st != 0) { fprintf(stderr, "trap %u: %s\\n", st, trap ? trap : ""); return 2; }
    samples[r] = t1 - t0;
  }
  uint32_t h = fnv1a32(out, (size_t)written);
  char chk[64];
  snprintf(chk, sizeof(chk), "%d:%08x", written, h);
  print_stats(chk, samples, runs);
  free(samples); free(out); free(ends); free(starts); free(inp);
  return 0;
}
`;
  const go = `${GO_TIMING_PREAMBLE}
func main() {
	warmup, runs := parseArgs(3, 15)
	const N = 100000
	svcs := [8]string{"auth", "pay", "edge", "api-v2", "billing", "search", "media", "notify"}
	msgs := [4]string{"ok", "slow \\\\\\"tx\\\\\\"", "retry 2", "timeout"}
	inp := make([]byte, 0, N*96)
	starts := make([]int32, N)
	ends := make([]int32, N)
	rng := uint32(0x12345678)
	for i := 0; i < N; i++ {
		r := xorshift32(&rng)
		lvl := int(r % 4)
		ms := int((r >> 4) % 250)
		svc := svcs[(r>>12)&7]
		msg := msgs[(r>>15)&3]
		starts[i] = int32(len(inp))
		if (i & 1) == 0 {
			inp = fmt.Appendf(inp, \`{"lvl":%d,"svc":"%s","ms":%d,"msg":"%s"}\`, lvl, svc, ms, msg)
		} else {
			inp = fmt.Appendf(inp, \`{"svc":"%s","ms":%d,"lvl":%d,"msg":"%s"}\`, svc, ms, lvl, msg)
		}
		ends[i] = int32(len(inp))
		inp = append(inp, '\\n')
	}
	out := make([]byte, N*64)
	var written int32
	for w := 0; w < warmup; w++ {
		written = filterJsonLogs(inp, starts, ends, N, 80, out)
	}
	samples := make([]float64, runs)
	for r := 0; r < runs; r++ {
		t0 := time.Now()
		written = filterJsonLogs(inp, starts, ends, N, 80, out)
		samples[r] = float64(time.Since(t0).Nanoseconds()) / 1e3
	}
	h := fnv1a32(out[:written])
	printStats(fmt.Sprintf("%d:%08x", written, h), samples)
}
`;
  const goStdlib = `package main

import "encoding/json"

type logRecIn struct {
	Lvl *int32  \`json:"lvl"\`
	Svc *string \`json:"svc"\`
	Ms  *int32  \`json:"ms"\`
}

type logRecOut struct {
	Svc string \`json:"svc"\`
	Ms  int32  \`json:"ms"\`
	Lvl int32  \`json:"lvl"\`
}

func filterJsonLogs(input []byte, starts []int32, ends []int32, numLines int32, minMs int32, out []byte) int32 {
	pos := 0
	for i := int32(0); i < numLines; i++ {
		s, e := starts[i], ends[i]
		if s < 0 || e < s || int(e) > len(input) {
			continue
		}
		var rec logRecIn
		if err := json.Unmarshal(input[s:e], &rec); err != nil {
			continue
		}
		if rec.Lvl == nil || rec.Svc == nil || rec.Ms == nil {
			continue
		}
		if *rec.Lvl < 2 || *rec.Ms < minMs {
			continue
		}
		svcLen := len(*rec.Svc)
		if svcLen > 4096 || len(out)-pos < 64+6*svcLen {
			return int32(pos)
		}
		b, err := json.Marshal(logRecOut{Svc: *rec.Svc, Ms: *rec.Ms, Lvl: *rec.Lvl})
		if err != nil {
			continue
		}
		pos += copy(out[pos:], b)
		out[pos] = '\\n'
		pos++
	}
	return int32(pos)
}
`;
  return { c, go, goStdlib };
}

export function makeK2Drivers() {
  const c = `${C_TIMING_PREAMBLE}
#include "kernel.h"

int main(int argc, char **argv) {
  int warmup = 3, runs = 15;
  parse_args(argc, argv, &warmup, &runs);
  const int N = 20000;
  uint8_t *frames = (uint8_t *)malloc((size_t)N * 256);
  uint32_t rng = 0xCAFEBABEu;
  for (int i = 0; i < N; i++) {
    uint8_t *f = frames + (size_t)i * 256;
    uint32_t r = xorshift32(&rng);
    uint16_t magic = ((r & 7) == 0) ? 0xBEEFu : 0xCAFEu;
    uint16_t flags = (uint16_t)((r >> 8) & 0xFFFFu);
    uint32_t seq = (uint32_t)(i * 17 + 3);
    f[0] = (uint8_t)(magic >> 8); f[1] = (uint8_t)(magic & 0xFF);
    f[2] = (uint8_t)(flags >> 8); f[3] = (uint8_t)(flags & 0xFF);
    f[4] = (uint8_t)(seq >> 24); f[5] = (uint8_t)(seq >> 16);
    f[6] = (uint8_t)(seq >> 8); f[7] = (uint8_t)(seq & 0xFF);
    for (int k = 8; k < 256; k++) f[k] = (uint8_t)((r + (uint32_t)(k * 31 + i)) & 0xFFu);
  }
  uint8_t *hex_out = (uint8_t *)malloc((size_t)N * 64);
  uint32_t *seq_out = (uint32_t *)malloc((size_t)N * sizeof(uint32_t));
  uint32_t meta[1] = {0};
  uint8_t sdig[32], shex[64];
  int32_t valid = 0;
  const char *trap = NULL;
  for (int w = 0; w < warmup; w++) {
    uint32_t st = ibx_processFrames(frames, (uint32_t)(N * 256), N, hex_out, (uint32_t)(N * 64), seq_out, (uint32_t)N, meta, 1, sdig, 32, shex, 64, &valid, &trap);
    if (st != 0) { fprintf(stderr, "trap %u: %s\\n", st, trap ? trap : ""); return 2; }
  }
  double *samples = (double *)malloc((size_t)runs * sizeof(double));
  for (int r = 0; r < runs; r++) {
    double t0 = now_us();
    uint32_t st = ibx_processFrames(frames, (uint32_t)(N * 256), N, hex_out, (uint32_t)(N * 64), seq_out, (uint32_t)N, meta, 1, sdig, 32, shex, 64, &valid, &trap);
    double t1 = now_us();
    if (st != 0) { fprintf(stderr, "trap %u: %s\\n", st, trap ? trap : ""); return 2; }
    samples[r] = t1 - t0;
  }
  uint32_t hh = fnv1a32(hex_out, (size_t)valid * 64);
  char chk[64];
  snprintf(chk, sizeof(chk), "%d:%08x:%08x", valid, meta[0], hh);
  print_stats(chk, samples, runs);
  free(samples); free(seq_out); free(hex_out); free(frames);
  return 0;
}
`;
  const go = `${GO_TIMING_PREAMBLE}
func main() {
	warmup, runs := parseArgs(3, 15)
	const N = 20000
	frames := make([]byte, N*256)
	rng := uint32(0xCAFEBABE)
	for i := 0; i < N; i++ {
		f := frames[i*256 : (i+1)*256]
		r := xorshift32(&rng)
		magic := uint16(0xCAFE)
		if (r & 7) == 0 {
			magic = 0xBEEF
		}
		flags := uint16((r >> 8) & 0xFFFF)
		seq := uint32(i*17 + 3)
		f[0], f[1] = byte(magic>>8), byte(magic)
		f[2], f[3] = byte(flags>>8), byte(flags)
		f[4], f[5], f[6], f[7] = byte(seq>>24), byte(seq>>16), byte(seq>>8), byte(seq)
		for k := 8; k < 256; k++ {
			f[k] = byte((r + uint32(k*31+i)) & 0xFF)
		}
	}
	hexOut := make([]byte, N*64)
	seqOut := make([]uint32, N)
	meta := make([]uint32, 1)
	var valid int32
	for w := 0; w < warmup; w++ {
		valid = processFrames(frames, N, hexOut, seqOut, meta)
	}
	samples := make([]float64, runs)
	for r := 0; r < runs; r++ {
		t0 := time.Now()
		valid = processFrames(frames, N, hexOut, seqOut, meta)
		samples[r] = float64(time.Since(t0).Nanoseconds()) / 1e3
	}
	hh := fnv1a32(hexOut[:int(valid)*64])
	printStats(fmt.Sprintf("%d:%08x:%08x", valid, meta[0], hh), samples)
}
`;
  return { c, go };
}

export function makeK3Drivers() {
  const c = `${C_TIMING_PREAMBLE}
#include "kernel.h"

static void init_particles(float *f, int n) {
  uint32_t rng = 0x9E3779B9u;
  for (int i = 0; i < n; i++) {
    f[i*6+0] = (float)(xorshift32(&rng) % 10000) * 0.01f;
    f[i*6+1] = (float)(xorshift32(&rng) % 10000) * 0.01f;
    f[i*6+2] = ((float)(xorshift32(&rng) % 2000) - 1000.0f) * 0.02f;
    f[i*6+3] = ((float)(xorshift32(&rng) % 2000) - 1000.0f) * 0.02f;
    f[i*6+4] = ((float)(xorshift32(&rng) % 200) - 100.0f) * 0.01f;
    f[i*6+5] = -9.8f;
  }
}

int main(int argc, char **argv) {
  int warmup = 3, runs = 15;
  parse_args(argc, argv, &warmup, &runs);
  const int N = 16384;
  const int STEPS = 250;
  size_t bytes = (size_t)N * 24;
  uint8_t *orig = (uint8_t *)malloc(bytes);
  uint8_t *buf = (uint8_t *)malloc(bytes);
  init_particles((float *)orig, N);
  double ans = 0.0;
  const char *trap = NULL;
  for (int w = 0; w < warmup; w++) {
    memcpy(buf, orig, bytes);
    uint32_t st = ibx_stepParticles(buf, (uint32_t)bytes, 0.016, 100.0, STEPS, &ans, &trap);
    if (st != 0) { fprintf(stderr, "trap %u: %s\\n", st, trap ? trap : ""); return 2; }
  }
  double *samples = (double *)malloc((size_t)runs * sizeof(double));
  for (int r = 0; r < runs; r++) {
    memcpy(buf, orig, bytes);
    double t0 = now_us();
    uint32_t st = ibx_stepParticles(buf, (uint32_t)bytes, 0.016, 100.0, STEPS, &ans, &trap);
    double t1 = now_us();
    if (st != 0) { fprintf(stderr, "trap %u: %s\\n", st, trap ? trap : ""); return 2; }
    samples[r] = t1 - t0;
  }
  char chk[64];
  snprintf(chk, sizeof(chk), "%.3f", ans);
  print_stats(chk, samples, runs);
  free(samples); free(buf); free(orig);
  return 0;
}
`;
  const go = `${GO_TIMING_PREAMBLE}
func initParticles(ps []Particle) {
	rng := uint32(0x9E3779B9)
	for i := range ps {
		ps[i] = Particle{
			X:  float32(xorshift32(&rng)%10000) * 0.01,
			Y:  float32(xorshift32(&rng)%10000) * 0.01,
			Vx: (float32(xorshift32(&rng)%2000) - 1000.0) * 0.02,
			Vy: (float32(xorshift32(&rng)%2000) - 1000.0) * 0.02,
			Ax: (float32(xorshift32(&rng)%200) - 100.0) * 0.01,
			Ay: -9.8,
		}
	}
}

func main() {
	warmup, runs := parseArgs(3, 15)
	const N = 16384
	const STEPS = 250
	orig := make([]Particle, N)
	buf := make([]Particle, N)
	initParticles(orig)
	var ans float64
	for w := 0; w < warmup; w++ {
		copy(buf, orig)
		ans = stepParticles(buf, 0.016, 100.0, STEPS)
	}
	samples := make([]float64, runs)
	for r := 0; r < runs; r++ {
		copy(buf, orig)
		t0 := time.Now()
		ans = stepParticles(buf, 0.016, 100.0, STEPS)
		samples[r] = float64(time.Since(t0).Nanoseconds()) / 1e3
	}
	printStats(fmt.Sprintf("%.3f", ans), samples)
}
`;
  return { c, go };
}

export function makeK4Drivers() {
  const c = `${C_TIMING_PREAMBLE}
#include "kernel.h"

int main(int argc, char **argv) {
  int warmup = 3, runs = 15;
  parse_args(argc, argv, &warmup, &runs);
  const int N = 500000;
  const char *pool[12] = {
    "/health","/v1/events","/v1/metrics","/v1/auth/login",
    "/v2/users/alice_99-x","/v12/orders/481516","/static/js/app.min.js",
    "/static/img/logo.png","/static/theme.css","/static/.js",
    "/v2/orders/abc","/unknown/api/v9/foo"
  };
  size_t cap = (size_t)N * 28;
  uint8_t *buf = (uint8_t *)malloc(cap);
  int32_t *starts = (int32_t *)malloc((size_t)N * sizeof(int32_t));
  int32_t *ends = (int32_t *)malloc((size_t)N * sizeof(int32_t));
  uint32_t rng = 0x55AA55AAu;
  size_t pos = 0;
  for (int i = 0; i < N; i++) {
    const char *s = pool[xorshift32(&rng) % 12];
    size_t sl = strlen(s);
    starts[i] = (int32_t)pos;
    memcpy(buf + pos, s, sl);
    pos += sl;
    ends[i] = (int32_t)pos;
  }
  int32_t counts[8];
  int32_t ans = 0;
  const char *trap = NULL;
  for (int w = 0; w < warmup; w++) {
    uint32_t st = ibx_classifyPaths(buf, (uint32_t)pos, starts, (uint32_t)N, ends, (uint32_t)N, N, counts, 8, &ans, &trap);
    if (st != 0) { fprintf(stderr, "trap %u: %s\\n", st, trap ? trap : ""); return 2; }
  }
  double *samples = (double *)malloc((size_t)runs * sizeof(double));
  for (int r = 0; r < runs; r++) {
    double t0 = now_us();
    uint32_t st = ibx_classifyPaths(buf, (uint32_t)pos, starts, (uint32_t)N, ends, (uint32_t)N, N, counts, 8, &ans, &trap);
    double t1 = now_us();
    if (st != 0) { fprintf(stderr, "trap %u: %s\\n", st, trap ? trap : ""); return 2; }
    samples[r] = t1 - t0;
  }
  char chk[64];
  snprintf(chk, sizeof(chk), "%d:%d:%d", ans, counts[4], counts[6]);
  print_stats(chk, samples, runs);
  free(samples); free(ends); free(starts); free(buf);
  return 0;
}
`;
  const go = `${GO_TIMING_PREAMBLE}
func main() {
	warmup, runs := parseArgs(3, 15)
	const N = 500000
	pool := [12]string{
		"/health", "/v1/events", "/v1/metrics", "/v1/auth/login",
		"/v2/users/alice_99-x", "/v12/orders/481516", "/static/js/app.min.js",
		"/static/img/logo.png", "/static/theme.css", "/static/.js",
		"/v2/orders/abc", "/unknown/api/v9/foo",
	}
	buf := make([]byte, 0, N*28)
	starts := make([]int32, N)
	ends := make([]int32, N)
	rng := uint32(0x55AA55AA)
	for i := 0; i < N; i++ {
		s := pool[xorshift32(&rng)%12]
		starts[i] = int32(len(buf))
		buf = append(buf, s...)
		ends[i] = int32(len(buf))
	}
	counts := make([]int32, 8)
	var ans int32
	for w := 0; w < warmup; w++ {
		ans = classifyPaths(buf, starts, ends, N, counts)
	}
	samples := make([]float64, runs)
	for r := 0; r < runs; r++ {
		t0 := time.Now()
		ans = classifyPaths(buf, starts, ends, N, counts)
		samples[r] = float64(time.Since(t0).Nanoseconds()) / 1e3
	}
	printStats(fmt.Sprintf("%d:%d:%d", ans, counts[4], counts[6]), samples)
}
`;
  const goStdlib = `package main

import "regexp"

var (
	reUsers  = regexp.MustCompile(\`^/v[0-9]+/users/[a-z0-9_-]+$\`)
	reOrders = regexp.MustCompile(\`^/v[0-9]+/orders/[0-9]+$\`)
	reStatic = regexp.MustCompile(\`^/static/[a-z0-9._/-]+\\.(js|css|png)$\`)
)

func classifyPaths(paths []byte, starts []int32, ends []int32, numPaths int32, countsOut []int32) int32 {
	for i := 0; i < 8; i++ {
		countsOut[i] = 0
	}
	var sum int32
	for i := int32(0); i < numPaths; i++ {
		p := paths[starts[i]:ends[i]]
		var b int32
		switch string(p) {
		case "/health":
			b = 0
		case "/v1/events":
			b = 1
		case "/v1/metrics":
			b = 2
		case "/v1/auth/login":
			b = 3
		default:
			if reUsers.Match(p) {
				b = 4
			} else if reOrders.Match(p) {
				b = 5
			} else if reStatic.Match(p) {
				b = 6
			} else {
				b = 7
			}
		}
		countsOut[b]++
		sum += (i + 1) * (b + 1)
	}
	return sum
}
`;
  return { c, go, goStdlib };
}

export function makeK5Drivers() {
  const c = `${C_TIMING_PREAMBLE}
#include "kernel.h"

int main(int argc, char **argv) {
  int warmup = 2, runs = 5;
  parse_args(argc, argv, &warmup, &runs);
  const int BATCHES = 50;
  const int PER_BATCH = 10000;
  const int TOTAL_OPS = BATCHES * PER_BATCH;
  int32_t *ops = (int32_t *)malloc((size_t)TOTAL_OPS * 3 * sizeof(int32_t));
  uint32_t rng = 0xDEADBEEFu;
  for (int i = 0; i < TOTAL_OPS; i++) {
    uint32_t r = xorshift32(&rng);
    int32_t kind = (int32_t)(r % 10 < 4 ? 0 : (r % 10 < 8 ? 1 : 2));
    int32_t key = (int32_t)((r >> 4) % 3072) + 1;
    int32_t val = (int32_t)((r >> 16) & 0xFFFF);
    ops[i*3+0] = kind; ops[i*3+1] = key; ops[i*3+2] = val;
  }
  const uint32_t SCAP = 8192, MCAP = 16384;
  int32_t *gens = (int32_t *)calloc(SCAP, sizeof(int32_t));
  int32_t *fl = (int32_t *)calloc(SCAP, sizeof(int32_t));
  int32_t *svals = (int32_t *)calloc(SCAP, sizeof(int32_t));
  int32_t pstate[3] = {0, 0, 0};
  uint8_t *mstates = (uint8_t *)calloc(MCAP, 1);
  int32_t *mkeys = (int32_t *)calloc(MCAP, sizeof(int32_t));
  int32_t *mvals = (int32_t *)calloc(MCAP, sizeof(int32_t));
  const char *trap = NULL;
  int32_t chk = 0;
  for (int w = 0; w < warmup; w++) {
    memset(gens, 0, SCAP*4); memset(fl, 0, SCAP*4); memset(svals, 0, SCAP*4);
    pstate[0]=0; pstate[1]=0; pstate[2]=0;
    memset(mstates, 0, MCAP); memset(mkeys, 0, MCAP*4); memset(mvals, 0, MCAP*4);
    chk = 0;
    for (int b = 0; b < BATCHES; b++) {
      uint32_t st = ibx_runChurnBatch(ops + b*PER_BATCH*3, (uint32_t)(PER_BATCH*3), PER_BATCH, gens, SCAP, fl, SCAP, svals, SCAP, pstate, 3, mstates, MCAP, mkeys, MCAP, mvals, MCAP, chk, &chk, &trap);
      if (st != 0) { fprintf(stderr, "trap %u: %s\\n", st, trap ? trap : ""); return 2; }
    }
  }
  double *batch_us = (double *)malloc((size_t)(runs * BATCHES) * sizeof(double));
  int bi = 0;
  for (int r = 0; r < runs; r++) {
    memset(gens, 0, SCAP*4); memset(fl, 0, SCAP*4); memset(svals, 0, SCAP*4);
    pstate[0]=0; pstate[1]=0; pstate[2]=0;
    memset(mstates, 0, MCAP); memset(mkeys, 0, MCAP*4); memset(mvals, 0, MCAP*4);
    chk = 0;
    for (int b = 0; b < BATCHES; b++) {
      double t0 = now_us();
      uint32_t st = ibx_runChurnBatch(ops + b*PER_BATCH*3, (uint32_t)(PER_BATCH*3), PER_BATCH, gens, SCAP, fl, SCAP, svals, SCAP, pstate, 3, mstates, MCAP, mkeys, MCAP, mvals, MCAP, chk, &chk, &trap);
      double t1 = now_us();
      if (st != 0) { fprintf(stderr, "trap %u: %s\\n", st, trap ? trap : ""); return 2; }
      batch_us[bi++] = t1 - t0;
    }
  }
  // Report mean per full 500k-op run (mean_ms) AND per-10k-op batch p50/p99/max (us)!
  qsort(batch_us, (size_t)bi, sizeof(double), cmp_double);
  double sum = 0.0;
  for (int i = 0; i < bi; i++) sum += batch_us[i];
  double mean_run_ms = (sum / (double)runs) / 1000.0;
  printf("OK %d:%d %.4f %.2f %.2f %.2f\\n", chk, pstate[2], mean_run_ms, batch_us[bi/2], batch_us[(bi*99)/100], batch_us[bi-1]);
  free(batch_us); free(mvals); free(mkeys); free(mstates); free(svals); free(fl); free(gens); free(ops);
  return 0;
}
`;
  const go = `${GO_TIMING_PREAMBLE}
func main() {
	warmup, runs := parseArgs(2, 5)
	const BATCHES = 50
	const PER_BATCH = 10000
	const TOTAL_OPS = BATCHES * PER_BATCH
	ops := make([]int32, TOTAL_OPS*3)
	rng := uint32(0xDEADBEEF)
	for i := 0; i < TOTAL_OPS; i++ {
		r := xorshift32(&rng)
		var kind int32
		if r%10 < 4 {
			kind = 0
		} else if r%10 < 8 {
			kind = 1
		} else {
			kind = 2
		}
		ops[i*3+0] = kind
		ops[i*3+1] = int32((r>>4)%3072) + 1
		ops[i*3+2] = int32((r >> 16) & 0xFFFF)
	}
	var chk, live int32
	for w := 0; w < warmup; w++ {
		st := NewChurnState(8192, 16384)
		chk = 0
		for b := 0; b < BATCHES; b++ {
			chk = st.RunChurnBatch(ops[b*PER_BATCH*3:(b+1)*PER_BATCH*3], PER_BATCH, chk)
		}
		live = st.LiveCount()
	}
	batchUs := make([]float64, 0, runs*BATCHES)
	for r := 0; r < runs; r++ {
		st := NewChurnState(8192, 16384)
		chk = 0
		for b := 0; b < BATCHES; b++ {
			t0 := time.Now()
			chk = st.RunChurnBatch(ops[b*PER_BATCH*3:(b+1)*PER_BATCH*3], PER_BATCH, chk)
			batchUs = append(batchUs, float64(time.Since(t0).Nanoseconds())/1e3)
		}
		live = st.LiveCount()
	}
	sort.Float64s(batchUs)
	var sum float64
	for _, v := range batchUs {
		sum += v
	}
	n := len(batchUs)
	meanRunMs := (sum / float64(runs)) / 1000.0
	fmt.Printf("OK %d:%d %.4f %.2f %.2f %.2f\\n", chk, live, meanRunMs, batchUs[n/2], batchUs[(n*99)/100], batchUs[n-1])
}
`;
  return { c, go };
}

export function makeK6Drivers() {
  const c = `${C_TIMING_PREAMBLE}
#include "kernel.h"

int main(int argc, char **argv) {
  int warmup = 3, runs = 15;
  parse_args(argc, argv, &warmup, &runs);
  const int W = 512, H = 512, S_ITERS = 20;
  const int AN = 65536, A_ITERS = 20;
  double *g0 = (double *)malloc((size_t)(W*H) * sizeof(double));
  double *g1 = (double *)malloc((size_t)(W*H) * sizeof(double));
  double *ga = (double *)malloc((size_t)(W*H) * sizeof(double));
  double *gb = (double *)malloc((size_t)(W*H) * sizeof(double));
  for (int i = 0; i < W*H; i++) g0[i] = sin((double)i * 0.001) * 10.0;
  float *ain = (float *)malloc((size_t)AN * sizeof(float));
  float *aout = (float *)malloc((size_t)AN * sizeof(float));
  for (int i = 0; i < AN; i++) ain[i] = (float)(sin((double)i * 0.05) * 0.7);
  double coeffs[20];
  for (int s = 0; s < 4; s++) {
    coeffs[s*5+0] = 0.25; coeffs[s*5+1] = 0.5; coeffs[s*5+2] = 0.25;
    coeffs[s*5+3] = -0.2; coeffs[s*5+4] = 0.05;
  }
  double state[8];
  double ssum = 0.0, energy = 0.0;
  const char *trap = NULL;
  for (int w = 0; w < warmup; w++) {
    memcpy(ga, g0, (size_t)(W*H)*sizeof(double));
    for (int it = 0; it < S_ITERS; it++) {
      ibx_stencil2d((it&1)?gb:ga, (uint32_t)(W*H), (it&1)?ga:gb, (uint32_t)(W*H), W, H, &ssum, &trap);
    }
    memset(state, 0, sizeof(state));
    for (int it = 0; it < A_ITERS; it++) {
      ibx_biquadCascade(ain, (uint32_t)AN, aout, (uint32_t)AN, coeffs, 20, state, 8, AN, &energy, &trap);
    }
  }
  double *samples = (double *)malloc((size_t)runs * sizeof(double));
  for (int r = 0; r < runs; r++) {
    memcpy(ga, g0, (size_t)(W*H)*sizeof(double));
    memset(state, 0, sizeof(state));
    double t0 = now_us();
    for (int it = 0; it < S_ITERS; it++) {
      uint32_t st = ibx_stencil2d((it&1)?gb:ga, (uint32_t)(W*H), (it&1)?ga:gb, (uint32_t)(W*H), W, H, &ssum, &trap);
      if (st != 0) { fprintf(stderr, "trap %u\\n", st); return 2; }
    }
    for (int it = 0; it < A_ITERS; it++) {
      uint32_t st = ibx_biquadCascade(ain, (uint32_t)AN, aout, (uint32_t)AN, coeffs, 20, state, 8, AN, &energy, &trap);
      if (st != 0) { fprintf(stderr, "trap %u\\n", st); return 2; }
    }
    samples[r] = now_us() - t0;
  }
  char chk[64];
  snprintf(chk, sizeof(chk), "%.3f:%.3f", ssum, energy);
  print_stats(chk, samples, runs);
  free(samples); free(aout); free(ain); free(gb); free(ga); free(g1); free(g0);
  return 0;
}
`;
  const go = `${GO_TIMING_PREAMBLE.replace('"os"', '"math"\n\t"os"')}
func main() {
	warmup, runs := parseArgs(3, 15)
	const W, H, S_ITERS = 512, 512, 20
	const AN, A_ITERS = 65536, 20
	g0 := make([]float64, W*H)
	ga := make([]float64, W*H)
	gb := make([]float64, W*H)
	for i := 0; i < W*H; i++ {
		g0[i] = math.Sin(float64(i)*0.001) * 10.0
	}
	ain := make([]float32, AN)
	aout := make([]float32, AN)
	for i := 0; i < AN; i++ {
		ain[i] = float32(math.Sin(float64(i)*0.05) * 0.7)
	}
	coeffs := make([]float64, 20)
	for s := 0; s < 4; s++ {
		copy(coeffs[s*5:], []float64{0.25, 0.5, 0.25, -0.2, 0.05})
	}
	state := make([]float64, 8)
	var ssum, energy float64
	for w := 0; w < warmup; w++ {
		copy(ga, g0)
		for it := 0; it < S_ITERS; it++ {
			if (it & 1) == 0 {
				ssum = stencil2d(ga, gb, W, H)
			} else {
				ssum = stencil2d(gb, ga, W, H)
			}
		}
		clear(state)
		for it := 0; it < A_ITERS; it++ {
			energy = biquadCascade(ain, aout, coeffs, state, AN)
		}
	}
	samples := make([]float64, runs)
	for r := 0; r < runs; r++ {
		copy(ga, g0)
		clear(state)
		t0 := time.Now()
		for it := 0; it < S_ITERS; it++ {
			if (it & 1) == 0 {
				ssum = stencil2d(ga, gb, W, H)
			} else {
				ssum = stencil2d(gb, ga, W, H)
			}
		}
		for it := 0; it < A_ITERS; it++ {
			energy = biquadCascade(ain, aout, coeffs, state, AN)
		}
		samples[r] = float64(time.Since(t0).Nanoseconds()) / 1e3
	}
	printStats(fmt.Sprintf("%.3f:%.3f", ssum, energy), samples)
}
`;
  return { c, go };
}
