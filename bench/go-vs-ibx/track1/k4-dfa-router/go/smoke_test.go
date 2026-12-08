package main

import "testing"

func TestSmoke(t *testing.T) {
	type tc struct {
		p string
		b int32
	}
	cases := []tc{
		{"/health", 0}, {"/v1/events", 1}, {"/v1/metrics", 2}, {"/v1/auth/login", 3},
		{"/v2/users/alice_99-x", 4}, {"/v10/orders/481516", 5},
		{"/static/js/app.min.js", 6}, {"/static/img/logo.png", 6}, {"/static/theme.css", 6},
		{"/static/.js", 7}, {"/v2/orders/abc", 7}, {"/unknown/path", 7},
	}
	var buf []byte
	starts := make([]int32, len(cases))
	ends := make([]int32, len(cases))
	for i, c := range cases {
		starts[i] = int32(len(buf))
		buf = append(buf, c.p...)
		ends[i] = int32(len(buf))
	}
	counts := make([]int32, 8)
	got := classifyPaths(buf, starts, ends, int32(len(cases)), counts)
	var wantCounts [8]int32
	var wantSum int32
	for i, c := range cases {
		wantCounts[c.b]++
		wantSum += int32(i+1) * (c.b + 1)
	}
	for i := 0; i < 8; i++ {
		if counts[i] != wantCounts[i] {
			t.Fatalf("bucket %d: got %d want %d", i, counts[i], wantCounts[i])
		}
	}
	if got != wantSum {
		t.Fatalf("checksum: got %d want %d", got, wantSum)
	}
}
