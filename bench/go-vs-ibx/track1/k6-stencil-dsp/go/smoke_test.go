package main

import (
	"math"
	"testing"
)

func TestSmoke(t *testing.T) {
	srcG := []float64{1, 2, 3, 4, 5, 10, 20, 6, 7, 30, 40, 8, 9, 10, 11, 12}
	dstG := make([]float64, 16)
	sum := stencil2d(srcG, dstG, 4, 4)
	want5 := 0.5*10 + 0.125*(2+30+5+20)
	if math.Abs(dstG[5]-want5) > 1e-12 || math.Abs(dstG[0]-1) > 1e-12 {
		t.Fatalf("bad stencil: dst[5]=%v want %v", dstG[5], want5)
	}
	var chk float64
	for _, v := range dstG {
		chk += v
	}
	if math.Abs(sum-chk) > 1e-12 {
		t.Fatalf("sum mismatch: %v vs %v", sum, chk)
	}
	coeffs := make([]float64, 20)
	for s := 0; s < 4; s++ {
		copy(coeffs[s*5:], []float64{0.25, 0.5, 0.25, -0.2, 0.05})
	}
	state := make([]float64, 8)
	inp := []float32{0.5, -0.5, 0.25, 0.8, -0.9, 0.1, 0.0, 0.3}
	out := make([]float32, 8)
	e := biquadCascade(inp, out, coeffs, state, 8)
	if !(e > 0) || math.IsNaN(e) {
		t.Fatalf("bad energy %v", e)
	}
}
