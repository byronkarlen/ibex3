// Real-world kernel 4: 4-stage cascaded biquad audio EQ filter (Float32Array) +
// 2,048-point radix-2 Cooley-Tukey FFT magnitude spectrum (Float64Array) with const f64Table coefficients.

// 4 biquad stages x 5 coefficients (b0, b1, b2, a1, a2)
const BIQUAD_COEFFS: Float64Array = f64Table([
    0.0674552738890719, 0.1349105477781438, 0.0674552738890719, -1.1429805025399011, 0.4128015980961888,
    0.9230769230769231, -1.7538461538461538, 0.8461538461538461, -1.7538461538461538, 0.7692307692307693,
    0.2928932188134525, 0.5857864376269050, 0.2928932188134525, -0.0, 0.1715728752538099,
    0.8005924034645703, -1.6011848069291406, 0.8005924034645703, -1.5610180758007182, 0.6413515380575631,
]);

export function biquadCascade(samples: Float32Array, out: Float32Array): f64 {
    const n: i32 = i32(samples.length);
    for (let i = 0; i < n; i++) {
        out[i] = samples[i];
    }
    for (let st: i32 = 0; st < 4; st++) {
        const base: i32 = (st * 5) | 0;
        const b0: f64 = BIQUAD_COEFFS[base];
        const b1: f64 = BIQUAD_COEFFS[(base + 1) | 0];
        const b2: f64 = BIQUAD_COEFFS[(base + 2) | 0];
        const a1: f64 = BIQUAD_COEFFS[(base + 3) | 0];
        const a2: f64 = BIQUAD_COEFFS[(base + 4) | 0];
        let x1: f64 = 0.0;
        let x2: f64 = 0.0;
        let y1: f64 = 0.0;
        let y2: f64 = 0.0;
        for (let i = 0; i < n; i++) {
            const x0: f64 = out[i];
            const y0: f64 = b0 * x0 + b1 * x1 + b2 * x2 - a1 * y1 - a2 * y2;
            x2 = x1;
            x1 = x0;
            y2 = y1;
            y1 = y0;
            out[i] = y0;
        }
    }
    let energy: f64 = 0.0;
    for (let i = 0; i < n; i++) {
        const v: f64 = out[i];
        energy += v * v;
    }
    return energy;
}

export function fftRadix2(re: Float64Array, im: Float64Array, twCos: Float64Array, twSin: Float64Array): f64 {
    const n: i32 = i32(re.length);
    // Bit-reversal permutation
    let j: i32 = 0;
    for (let i: i32 = 1; i < n; i++) {
        let bit: i32 = n >> 1;
        while ((j & bit) !== 0) {
            j = j ^ bit;
            bit = bit >> 1;
        }
        j = j ^ bit;
        if (i < j) {
            const tr: f64 = re[i];
            re[i] = re[j];
            re[j] = tr;
            const ti: f64 = im[i];
            im[i] = im[j];
            im[j] = ti;
        }
    }
    // Iterative Cooley-Tukey butterfly stages using precomputed exact twiddle tables
    let len: i32 = 2;
    while (len <= n) {
        const half: i32 = len >> 1;
        const step: i32 = idiv(n, len);
        let i: i32 = 0;
        while (i < n) {
            let tw: i32 = 0;
            for (let k: i32 = 0; k < half; k++) {
                const wr: f64 = twCos[tw];
                const wi: f64 = twSin[tw];
                const uIdx: i32 = (i + k) | 0;
                const vIdx: i32 = (uIdx + half) | 0;
                const vr: f64 = re[vIdx];
                const vi: f64 = im[vIdx];
                const tr: f64 = wr * vr - wi * vi;
                const ti: f64 = wr * vi + wi * vr;
                const ur: f64 = re[uIdx];
                const ui: f64 = im[uIdx];
                re[uIdx] = ur + tr;
                im[uIdx] = ui + ti;
                re[vIdx] = ur - tr;
                im[vIdx] = ui - ti;
                tw = (tw + step) | 0;
            }
            i = (i + len) | 0;
        }
        len = len << 1;
    }
    let magSum: f64 = 0.0;
    for (let i = 0; i < n; i++) {
        magSum += Math.sqrt(re[i] * re[i] + im[i] * im[i]);
    }
    return Math.floor(magSum);
}
