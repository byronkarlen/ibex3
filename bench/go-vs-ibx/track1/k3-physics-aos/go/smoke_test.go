package main

import (
	"math"
	"testing"
)

func TestSmoke(t *testing.T) {
	ps := []Particle{
		{9.5, 5.0, 20.0, -5.0, 0.0, -9.8},
		{1.0, 0.2, 2.0, -10.0, 1.0, -9.8},
	}
	ref := append([]Particle(nil), ps...)
	for s := 0; s < 5; s++ {
		for i := range ref {
			x, y := float64(ref[i].X), float64(ref[i].Y)
			vx, vy := float64(ref[i].Vx), float64(ref[i].Vy)
			ax, ay := float64(ref[i].Ax), float64(ref[i].Ay)
			vx += ax * 0.1
			vy += ay * 0.1
			x += vx * 0.1
			y += vy * 0.1
			if x < 0 {
				x = -x
				vx = -vx * 0.9
			} else if x > 10 {
				x = 20 - x
				vx = -vx * 0.9
			}
			if y < 0 {
				y = -y
				vy = -vy * 0.9
			} else if y > 10 {
				y = 20 - y
				vy = -vy * 0.9
			}
			ref[i].X, ref[i].Y, ref[i].Vx, ref[i].Vy = float32(x), float32(y), float32(vx), float32(vy)
		}
	}
	want := float64(ref[0].X) + float64(ref[0].Y) + float64(ref[1].X) + float64(ref[1].Y)
	got := stepParticles(ps, 0.1, 10.0, 5)
	if math.Abs(got-want) > 1e-6 {
		t.Fatalf("got %v want %v", got, want)
	}
}
