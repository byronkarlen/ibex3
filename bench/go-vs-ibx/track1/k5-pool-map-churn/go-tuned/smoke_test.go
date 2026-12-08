package main

import "testing"

func TestSmoke(t *testing.T) {
	ops := []int32{
		0, 10, 100,
		0, 20, 200,
		1, 10, 0,
		0, 10, 150,
		1, 10, 0,
		2, 20, 0,
		1, 20, 0,
		0, 30, 300,
		1, 30, 0,
	}
	st := NewChurnState(64, 128)
	got := st.RunChurnBatch(ops, 9, 0)
	var want int32
	for _, v := range []int32{100, 150, -1, 300} {
		want = want*31 + v
	}
	if got != want || st.LiveCount() != 2 {
		t.Fatalf("got checksum=%d live=%d, want checksum=%d live=2", got, st.LiveCount(), want)
	}
}
