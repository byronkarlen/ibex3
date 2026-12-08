package main

import (
	"bytes"
	"context"
	"crypto/hmac"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"hash"
	"io"
	"net"
	"net/http"
	"os"
	"strconv"
	"sync"
	"sync/atomic"
	"time"
	"unicode/utf8"
)

const (
	maxUserBytes   = 128
	maxPooledBuf   = 64 * 1024
	shutdownGrace  = 2 * time.Second
	hexLowerDigits = "0123456789abcdef"
)

var (
	bodyOK          = []byte(`{"ok":true}`)
	bodyNotFound    = []byte(`{"ok":false,"err":"not_found"}`)
	bodyBadSig      = []byte(`{"ok":false,"err":"bad_sig"}`)
	bodyBadJSON     = []byte(`{"ok":false,"err":"bad_json"}`)
	bodyRateLimited = []byte(`{"ok":false,"err":"rate_limited"}`)
)

type tenant struct {
	id    int
	limit int64
	count atomic.Int64
	_     [40]byte // avoid false sharing across tenant counters
}

func (t *tenant) tryAcquire() bool {
	for {
		cur := t.count.Load()
		if cur >= t.limit {
			return false
		}
		if t.count.CompareAndSwap(cur, cur+1) {
			return true
		}
	}
}

type webhookPayload struct {
	Event  *string `json:"event"`
	Amount *int32  `json:"amount"`
	User   *string `json:"user"`
}

type router struct {
	tenants    [4]tenant
	macPool    sync.Pool
	bufPool    sync.Pool
	shutdownCh chan struct{}
}

func newRouter(secret []byte) *router {
	key := append([]byte(nil), secret...)
	r := &router{
		tenants: [4]tenant{
			{id: 0, limit: 1000000}, // alpha
			{id: 1, limit: 1000000}, // beta
			{id: 2, limit: 1000000}, // gamma
			{id: 3, limit: 3},       // delta
		},
		shutdownCh: make(chan struct{}, 1),
	}
	r.macPool = sync.Pool{
		New: func() any {
			return hmac.New(sha256.New, key)
		},
	}
	r.bufPool = sync.Pool{
		New: func() any {
			return bytes.NewBuffer(make([]byte, 0, 512))
		},
	}
	return r
}

func (rt *router) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	switch r.URL.Path {
	case "/health":
		if r.Method == http.MethodGet {
			writeJSON(w, http.StatusOK, bodyOK)
			return
		}
	case "/__shutdown":
		if r.Method == http.MethodPost {
			rt.handleShutdown(w, r)
			return
		}
	case "/webhook/alpha":
		if r.Method == http.MethodPost {
			rt.handleWebhook(w, r, &rt.tenants[0])
			return
		}
	case "/webhook/beta":
		if r.Method == http.MethodPost {
			rt.handleWebhook(w, r, &rt.tenants[1])
			return
		}
	case "/webhook/gamma":
		if r.Method == http.MethodPost {
			rt.handleWebhook(w, r, &rt.tenants[2])
			return
		}
	case "/webhook/delta":
		if r.Method == http.MethodPost {
			rt.handleWebhook(w, r, &rt.tenants[3])
			return
		}
	}
	writeJSON(w, http.StatusNotFound, bodyNotFound)
}

func (rt *router) handleShutdown(w http.ResponseWriter, r *http.Request) {
	_, _ = io.Copy(io.Discard, r.Body)
	h := w.Header()
	h.Set("Content-Type", "application/json")
	h.Set("Content-Length", strconv.Itoa(len(bodyOK)))
	h.Set("Connection", "close")
	w.WriteHeader(http.StatusOK)
	_, _ = w.Write(bodyOK)
	if f, ok := w.(http.Flusher); ok {
		f.Flush()
	}
	select {
	case rt.shutdownCh <- struct{}{}:
	default:
	}
}

func (rt *router) handleWebhook(w http.ResponseWriter, r *http.Request, t *tenant) {
	buf := rt.bufPool.Get().(*bytes.Buffer)
	buf.Reset()
	defer func() {
		if buf.Cap() <= maxPooledBuf {
			rt.bufPool.Put(buf)
		}
	}()

	if r.ContentLength > 0 && r.ContentLength <= maxPooledBuf {
		buf.Grow(int(r.ContentLength))
	}
	if _, err := buf.ReadFrom(r.Body); err != nil {
		writeJSON(w, http.StatusBadRequest, bodyBadJSON)
		return
	}
	rawBody := buf.Bytes()

	if !rt.verifySignature(r.Header.Get("X-Signature"), rawBody) {
		writeJSON(w, http.StatusUnauthorized, bodyBadSig)
		return
	}

	event, amount, user, ok := parseWebhookPayload(rawBody)
	if !ok {
		writeJSON(w, http.StatusBadRequest, bodyBadJSON)
		return
	}

	if !t.tryAcquire() {
		writeJSON(w, http.StatusTooManyRequests, bodyRateLimited)
		return
	}

	allow, fee := evalPolicy(t.id, event, amount)

	var respBuf [1024]byte
	out := appendWebhookResponse(respBuf[:0], t.id, allow, fee, user)
	writeJSON(w, http.StatusOK, out)
}

func (rt *router) verifySignature(sig string, body []byte) bool {
	if len(sig) != 64 {
		return false
	}

	mac := rt.macPool.Get().(hash.Hash)
	mac.Reset()
	_, _ = mac.Write(body)
	var sum [sha256.Size]byte
	mac.Sum(sum[:0])
	rt.macPool.Put(mac)

	var expected [64]byte
	hex.Encode(expected[:], sum[:])

	var got [64]byte
	copy(got[:], sig)
	return subtle.ConstantTimeCompare(got[:], expected[:]) == 1
}

func parseWebhookPayload(raw []byte) (string, int32, string, bool) {
	if !utf8.Valid(raw) {
		return "", 0, "", false
	}
	var p webhookPayload
	if err := json.Unmarshal(raw, &p); err != nil {
		return "", 0, "", false
	}
	if p.Event == nil || p.Amount == nil || p.User == nil {
		return "", 0, "", false
	}
	user := *p.User
	if len(user) > maxUserBytes || !isASCII(user) {
		return "", 0, "", false
	}
	return *p.Event, *p.Amount, user, true
}

func isASCII(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] >= 0x80 {
			return false
		}
	}
	return true
}

func floorDiv(a, b int64) int64 {
	q := a / b
	if a%b < 0 {
		q--
	}
	return q
}

func evalPolicy(tenantID int, event string, amount int32) (bool, int64) {
	a := int64(amount)
	switch tenantID {
	case 0: // alpha
		if a >= 0 && a <= 100000 {
			return true, floorDiv(a*2, 100) + 10
		}
		return false, 0
	case 1: // beta
		if event != "refund" && a <= 50000 {
			return true, floorDiv(a*3, 100)
		}
		return false, 0
	case 2: // gamma
		if a > 0 {
			return true, 25
		}
		return false, 0
	case 3: // delta
		if a <= 10000 {
			return true, 5
		}
		return false, 0
	default:
		return false, 0
	}
}

func appendWebhookResponse(dst []byte, tenantID int, allow bool, fee int64, user string) []byte {
	dst = append(dst, `{"ok":true,"tenant":`...)
	dst = strconv.AppendInt(dst, int64(tenantID), 10)
	dst = append(dst, `,"allow":`...)
	dst = strconv.AppendBool(dst, allow)
	dst = append(dst, `,"fee":`...)
	dst = strconv.AppendInt(dst, fee, 10)
	dst = append(dst, `,"user":`...)
	dst = appendJSONString(dst, user)
	dst = append(dst, '}')
	return dst
}

func appendJSONString(dst []byte, s string) []byte {
	dst = append(dst, '"')
	for i := 0; i < len(s); i++ {
		c := s[i]
		switch c {
		case '"':
			dst = append(dst, '\\', '"')
		case '\\':
			dst = append(dst, '\\', '\\')
		case '\b':
			dst = append(dst, '\\', 'b')
		case '\f':
			dst = append(dst, '\\', 'f')
		case '\n':
			dst = append(dst, '\\', 'n')
		case '\r':
			dst = append(dst, '\\', 'r')
		case '\t':
			dst = append(dst, '\\', 't')
		default:
			if c < 0x20 {
				dst = append(dst, '\\', 'u', '0', '0', hexLowerDigits[c>>4], hexLowerDigits[c&0x0f])
			} else {
				dst = append(dst, c)
			}
		}
	}
	dst = append(dst, '"')
	return dst
}

func writeJSON(w http.ResponseWriter, status int, body []byte) {
	h := w.Header()
	h.Set("Content-Type", "application/json")
	h.Set("Content-Length", strconv.Itoa(len(body)))
	w.WriteHeader(status)
	_, _ = w.Write(body)
}

func main() {
	mode := flag.String("mode", "", "execution mode (accepted for CLI compatibility)")
	port := flag.Int("port", 0, "TCP port to listen on (0 for ephemeral)")
	secret := flag.String("secret", "", "ASCII HMAC-SHA256 secret")
	flag.Parse()
	_ = *mode

	if *port < 0 || *port > 65535 {
		fmt.Fprintf(os.Stderr, "invalid port: %d\n", *port)
		os.Exit(1)
	}

	ln, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", *port))
	if err != nil {
		fmt.Fprintf(os.Stderr, "listen failed: %v\n", err)
		os.Exit(1)
	}
	actualPort := ln.Addr().(*net.TCPAddr).Port

	rt := newRouter([]byte(*secret))
	httpServer := &http.Server{
		Handler:           rt,
		ReadHeaderTimeout: 10 * time.Second,
	}

	serveErr := make(chan error, 1)
	go func() {
		serveErr <- httpServer.Serve(ln)
	}()

	fmt.Printf("READY %d\n", actualPort)

	select {
	case err := <-serveErr:
		if err != nil && !errors.Is(err, http.ErrServerClosed) {
			fmt.Fprintf(os.Stderr, "server error: %v\n", err)
			os.Exit(1)
		}
	case <-rt.shutdownCh:
		ctx, cancel := context.WithTimeout(context.Background(), shutdownGrace)
		if err := httpServer.Shutdown(ctx); err != nil {
			_ = httpServer.Close()
		}
		cancel()
		<-serveErr
	}
}
