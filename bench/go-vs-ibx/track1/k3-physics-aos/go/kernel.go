package main

type Particle struct {
	X, Y, Vx, Vy, Ax, Ay float32
}

func stepParticles(ps []Particle, dt float64, bounds float64, steps int32) float64 {
	twoBounds := 2.0 * bounds
	for s := int32(0); s < steps; s++ {
		for i := range ps {
			p := &ps[i]
			x := float64(p.X)
			y := float64(p.Y)
			vx := float64(p.Vx)
			vy := float64(p.Vy)
			ax := float64(p.Ax)
			ay := float64(p.Ay)

			vx += ax * dt
			vy += ay * dt
			x += vx * dt
			y += vy * dt

			if x < 0.0 {
				x = -x
				vx = -vx * 0.9
			} else if x > bounds {
				x = twoBounds - x
				vx = -vx * 0.9
			}

			if y < 0.0 {
				y = -y
				vy = -vy * 0.9
			} else if y > bounds {
				y = twoBounds - y
				vy = -vy * 0.9
			}

			p.X = float32(x)
			p.Y = float32(y)
			p.Vx = float32(vx)
			p.Vy = float32(vy)
		}
	}

	var sum float64
	for i := range ps {
		p := &ps[i]
		sum += float64(p.X) + float64(p.Y)
	}
	return sum
}
