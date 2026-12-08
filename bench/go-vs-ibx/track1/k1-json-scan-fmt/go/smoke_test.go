package main

import "testing"

func TestSmoke(t *testing.T) {
	lines := []string{
		`{"lvl":1,"svc":"auth","ms":250,"msg":"debug ok"}`,
		`{"svc":"pay","lvl":3,"ms":120,"msg":"slow "tx""}`,
		`{"lvl":2,"ms":45,"svc":"edge","msg":"fast"}`,
		`{"ms":99,"lvl":2,"svc":"api-v2","msg":"warn"}`,
	}
	var input []byte
	starts := make([]int32, len(lines))
	ends := make([]int32, len(lines))
	for i, l := range lines {
		starts[i] = int32(len(input))
		input = append(input, l...)
		ends[i] = int32(len(input))
		input = append(input, '\n')
	}
	out := make([]byte, 4096)
	n := filterJsonLogs(input, starts, ends, int32(len(lines)), 80, out)
	got := string(out[:n])
	want := `{"svc":"pay","ms":120,"lvl":3}` + "\n" + `{"svc":"api-v2","ms":99,"lvl":2}` + "\n"
	if got != want {
		t.Fatalf("mismatch:\ngot:  %q\nwant: %q", got, want)
	}
}
