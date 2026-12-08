package main

func stencil2d(src []float64, dst []float64, w int32, h int32) float64 {
	W := int(w)
	H := int(h)
	if W <= 0 || H <= 0 {
		return 0
	}

	total := W * H
	src = src[:total]
	dst = dst[:len(src)]

	if W < 3 || H < 3 {
		var sum float64
		for i, v := range src {
			dst[i] = v
			sum += v
		}
		return sum
	}

	var sum float64

	// Top border (y == 0).
	topSrc := src[:W]
	topDst := dst[:len(topSrc)]
	for x, v := range topSrc {
		topDst[x] = v
		sum += v
	}

	// Interior rows (1 <= y < H-1).
	innerW := W - 2
	rowOff := W
	for y := 1; y < H-1; y++ {
		up := src[rowOff-W+1:][:innerW]
		cur := src[rowOff : rowOff+W]
		down := src[rowOff+W+1:][:innerW]
		drow := dst[rowOff : rowOff+W]

		left := cur[0]
		drow[0] = left
		sum += left

		cL := cur[:innerW]
		cM := cur[1:][:innerW]
		cR := cur[2:][:innerW]
		dMid := drow[1:][:innerW]

		for x := 0; x < innerW; x++ {
			v := 0.5*cM[x] + 0.125*(up[x]+down[x]+cL[x]+cR[x])
			dMid[x] = v
			sum += v
		}

		right := cur[W-1]
		drow[W-1] = right
		sum += right
		rowOff += W
	}

	// Bottom border (y == H-1).
	botSrc := src[rowOff : rowOff+W]
	botDst := dst[rowOff : rowOff+len(botSrc)]
	for x, v := range botSrc {
		botDst[x] = v
		sum += v
	}

	return sum
}

func biquadCascade(inp []float32, out []float32, coeffs []float64, state []float64, n int32) float64 {
	N := int(n)
	if N <= 0 {
		return 0
	}

	_ = coeffs[19]
	_ = state[7]

	inp = inp[:N]
	out = out[:len(inp)]

	b00, b01, b02, a01, a02 := coeffs[0], coeffs[1], coeffs[2], coeffs[3], coeffs[4]
	b10, b11, b12, a11, a12 := coeffs[5], coeffs[6], coeffs[7], coeffs[8], coeffs[9]
	b20, b21, b22, a21, a22 := coeffs[10], coeffs[11], coeffs[12], coeffs[13], coeffs[14]
	b30, b31, b32, a31, a32 := coeffs[15], coeffs[16], coeffs[17], coeffs[18], coeffs[19]

	z01, z02 := state[0], state[1]
	z11, z12 := state[2], state[3]
	z21, z22 := state[4], state[5]
	z31, z32 := state[6], state[7]

	var energy float64
	for i, sample := range inp {
		x := float64(sample)

		y := b00*x + z01
		z01 = b01*x - a01*y + z02
		z02 = b02*x - a02*y
		x = y

		y = b10*x + z11
		z11 = b11*x - a11*y + z12
		z12 = b12*x - a12*y
		x = y

		y = b20*x + z21
		z21 = b21*x - a21*y + z22
		z22 = b22*x - a22*y
		x = y

		y = b30*x + z31
		z31 = b31*x - a31*y + z32
		z32 = b32*x - a32*y
		x = y

		if x > 1.0 {
			x = 1.0
		} else if x < -1.0 {
			x = -1.0
		}
		out[i] = float32(x)
		energy += x * x
	}

	state[0], state[1] = z01, z02
	state[2], state[3] = z11, z12
	state[4], state[5] = z21, z22
	state[6], state[7] = z31, z32

	return energy
}
