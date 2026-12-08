//! Live Release benchmark for Migration #4: 7 Exact3 + Real-World v02 Kernels packed into ONE
//! unified `libibx_leaves.a` via `emit_leaf_pack` (`--emit-leaves`) and installed onto ONE `ibex-vm`
//! via `leaves::install_all_leaves(&mut vm)`.
//!
//! Compares exact apples-to-apples latency inside `ibex-vm` for:
//!   - Plain JS (`ibex3` bytecode interpreter, no native leaves)
//!   - `.ibx.ts` SEAM v3 Fallback (`.ibc`, no native leaves installed)
//!   - `.ibx.ts` SEAM v3 Native (`install_all_leaves(&mut vm)` -> single `libibx_leaves.a`)
//! verifying bit-identical answers and 0 silent declines across all 7 kernels!

use crate::ibx_seam_bench::{leaves, run_script};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};
use std::time::Instant;

const SUMTREE_JS: &str =
    include_str!(concat!(env!("OUT_DIR"), "/ibx_leaves/exact3_sumtree.seam.script.js"));
const SPRING_JS: &str =
    include_str!(concat!(env!("OUT_DIR"), "/ibx_leaves/exact3_spring.seam.script.js"));
const PAIR_B_JS: &str =
    include_str!(concat!(env!("OUT_DIR"), "/ibx_leaves/exact3_pair_b.seam.script.js"));
const BM25_JS: &str =
    include_str!(concat!(env!("OUT_DIR"), "/ibx_leaves/fuzzy_bm25_search.seam.script.js"));
const CRDT_JS: &str =
    include_str!(concat!(env!("OUT_DIR"), "/ibx_leaves/binary_crdt_merge.seam.script.js"));
const JSON_SCAN_JS: &str =
    include_str!(concat!(env!("OUT_DIR"), "/ibx_leaves/json_token_scan.seam.script.js"));
const SPATIAL_JS: &str = include_str!(concat!(
    env!("OUT_DIR"),
    "/ibx_leaves/spatial_hash_broadphase.seam.script.js"
));

const LIB_BYTES: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/ibx_leaves/libibx_leaves.a"));

fn median_ms(vm: &mut Vm, fn_name: &str, reps: usize, expected: i64) -> f64 {
    let f = vm.get_global(fn_name);
    let r_f = vm.push_root(f);
    // Warmup + parity check
    let w = vm.call_value(vm.root_at(r_f), Value::UNDEFINED, &[]).unwrap();
    let got = w.as_f64().unwrap() as i64;
    assert_eq!(got, expected, "{fn_name}: expected {expected}, got {got}");

    let mut samples = [0.0f64; 5];
    for s in &mut samples {
        let t0 = Instant::now();
        for _ in 0..reps {
            let v = vm.call_value(vm.root_at(r_f), Value::UNDEFINED, &[]).unwrap();
            assert_eq!(v.as_f64().unwrap() as i64, expected);
        }
        *s = (t0.elapsed().as_secs_f64() * 1000.0) / (reps as f64);
    }
    vm.pop_roots(r_f);
    samples.sort_by(f64::total_cmp);
    samples[2]
}

fn new_vm(install_leaves: bool) -> Vm {
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 128 * 1024 * 1024,
        fuel_budget: u64::MAX,
        ..VmConfig::default()
    })
    .unwrap();
    vm.lockdown_intrinsics();
    if install_leaves {
        leaves::install_all_leaves(&mut vm).expect("install_all_leaves");
    }
    vm
}

pub fn run_leaf_pack_bench() {
    println!("\n==========================================================================");
    println!(
        "  MIGRATION #4: 7 Exact3 + Real-World Kernels in ONE `--emit-leaves` Pack"
    );
    println!(
        "  Unified archive: libibx_leaves.a = {:.1} KiB (all 9 leaves incl. W2 + W4)",
        LIB_BYTES.len() as f64 / 1024.0
    );
    println!("==========================================================================");

    // One VM with ALL 9 leaves installed (`install_all_leaves`) vs one clean VM with NO native leaves!
    let mut vm_nat = new_vm(true);
    let mut vm_fb = new_vm(false);
    let mut vm_js = new_vm(false);

    // Load all 7 SEAM wrappers into BOTH `vm_nat` (native SEAM v3) and `vm_fb` (pure `.ibc` fallback).
    let seam_harness = format!(
        r#"
const {{ runBurst }} = (() => {{ {SUMTREE_JS} return {{ runBurst }}; }})();
const {{ runSpringSweep }} = (() => {{ {SPRING_JS} return {{ runSpringSweep }}; }})();
const {{ filterFeed }} = (() => {{ {PAIR_B_JS} return {{ filterFeed }}; }})();
const {{ searchAndRank }} = (() => {{ {BM25_JS} return {{ searchAndRank }}; }})();
const {{ mergeCrdtLogs }} = (() => {{ {CRDT_JS} return {{ mergeCrdtLogs }}; }})();
const {{ scanJsonTokens }} = (() => {{ {JSON_SCAN_JS} return {{ scanJsonTokens }}; }})();
const {{ detectCollisionPairs }} = (() => {{ {SPATIAL_JS} return {{ detectCollisionPairs }}; }})();

{SHARED_SETUP_JS}

globalThis.bench_sumtree = () => runBurst(G_HEIGHTS, G_SUMS, 16384);
globalThis.bench_spring = () => runSpringSweep(G_T, G_H, G_OUT, 500);
globalThis.bench_pair_b = () => {{
    let total = 0;
    for (let r = 0; r < 10; r++) total = (total + filterFeed(RAW_FEED, 1500.0, 0x15, FEED_OUT)) | 0;
    return total;
}};
globalThis.bench_bm25 = () => {{
    const k = searchAndRank(DOC_RAW, BM25_QUERY, BM25_TAG, 0x55, BM25_IDX, BM25_SCORES, 20);
    let s = Math.floor(BM25_SCORES[BM25_IDX[0]] * 1000);
    for (let i = 0; i < k; i++) s += Math.floor(BM25_SCORES[BM25_IDX[i]] * 100);
    return s;
}};
globalThis.bench_crdt = () => crdtChecksum(mergeCrdtLogs(LOG_A, LOG_B, OUT_LOG));
globalThis.bench_json = () => {{
    const c = scanJsonTokens(JSON_SRC, {{ kind: JSON_KIND, start: JSON_START, len: JSON_LEN }});
    return c + JSON_LEN[c - 2];
}};
globalThis.bench_spatial = () => detectCollisionPairs(
    {{ posX: SP_PX, posY: SP_PY, radii: SP_RAD, cellHead: SP_HEAD, nextEntity: SP_NEXT, outPairs: SP_PAIRS }},
    1.0 / 20.0
);
globalThis.__audit_native = () => {{
    for (const stem of [
        "exact3_sumtree", "exact3_spring", "exact3_pair_b",
        "fuzzy_bm25_search", "binary_crdt_merge", "json_token_scan", "spatial_hash_broadphase"
    ]) {{
        const ns = globalThis["__ibx_leaf$" + stem];
        if (!ns || !Object.isFrozen(ns) || !Object.isFrozen(ns.fns)) {{
            throw new Error("missing or unfrozen leaf namespace: " + stem);
        }}
    }}
    const __d = Symbol("chk");
    if (globalThis["__ibx_leaf$exact3_pair_b"].fns.filterFeed(__d, RAW_FEED, 1500.0, 0x15, FEED_OUT) === __d) {{
        throw new Error("exact3_pair_b silently declined!");
    }}
    if (globalThis["__ibx_leaf$fuzzy_bm25_search"].fns.searchAndRank(__d, DOC_RAW, BM25_QUERY, BM25_TAG, 0x55, BM25_IDX, BM25_SCORES, 20) === __d) {{
        throw new Error("fuzzy_bm25_search silently declined!");
    }}
    if (globalThis["__ibx_leaf$exact3_sumtree"].fns.runBurst(__d, G_HEIGHTS, G_SUMS, 16384) === __d) {{
        throw new Error("exact3_sumtree silently declined!");
    }}
    if (globalThis["__ibx_leaf$exact3_spring"].fns.runSpringSweep(__d, G_T, G_H, G_OUT, 1) === __d) {{
        throw new Error("exact3_spring silently declined!");
    }}
    if (globalThis["__ibx_leaf$binary_crdt_merge"].fns.mergeCrdtLogs(__d, LOG_A, LOG_B, OUT_LOG) === __d) {{
        throw new Error("binary_crdt_merge silently declined!");
    }}
    if (globalThis["__ibx_leaf$json_token_scan"].fns.scanJsonTokens(__d, JSON_SRC, JSON_KIND, JSON_START, JSON_LEN) === __d) {{
        throw new Error("json_token_scan silently declined!");
    }}
    if (globalThis["__ibx_leaf$spatial_hash_broadphase"].fns.detectCollisionPairs(__d, SP_PX, SP_PY, SP_RAD, SP_HEAD, SP_NEXT, SP_PAIRS, 0.05) === __d) {{
        throw new Error("spatial_hash_broadphase silently declined!");
    }}
    return 1;
}};
"#
    );

    run_script(&mut vm_nat, "pack_seam.js", &seam_harness);
    run_script(&mut vm_fb, "pack_fb.js", &seam_harness);
    run_script(
        &mut vm_js,
        "pack_plain.js",
        &format!("{SHARED_SETUP_JS}\n{PLAIN_JS_KERNELS}"),
    );

    // Direct non-decline audit on `vm_nat`: prove ALL 7 leaf namespaces are frozen & native-active!
    let f_aud = vm_nat.get_global("__audit_native");
    let aud_res = vm_nat
        .call_value(f_aud, Value::UNDEFINED, &[])
        .expect("all 7 leaves must dispatch natively with 0 declines");
    assert_eq!(aud_res.as_f64(), Some(1.0));

    // (label, fn_name, expected, reps_plain, reps_nat, ref_aot_ms_from_repo)
    let cases: [(&str, &str, i64, usize, usize, f64); 7] = [
        ("exact3-sumtree", "bench_sumtree", 1800041, 2, 10, 31.06),
        ("exact3-spring", "bench_spring", 113431, 2, 10, 17.74),
        ("exact3-pair-b", "bench_pair_b", 16600, 3, 20, 3.55),
        ("fuzzy-bm25-search", "bench_bm25", 159365, 3, 20, 3.60),
        ("binary-crdt-merge", "bench_crdt", 41527, 3, 20, 7.70),
        ("json-token-scan", "bench_json", 162703, 2, 10, 6.80),
        ("spatial-hash-broadphase", "bench_spatial", 4483, 3, 10, 3.10),
    ];

    println!(
        "  {:<25} {:>10} {:>10} {:>11} {:>10} {:>9} {:>10}",
        "Kernel", "Plain JS", "SEAM .ibc", "SEAM v3 Nat", "vs Plain", "Ref AOT", "Expected"
    );
    println!("  {}", "-".repeat(90));

    for (label, fn_name, expected, reps_p, reps_n, ref_aot) in cases {
        let ms_plain = median_ms(&mut vm_js, fn_name, reps_p, expected);
        let ms_fb = median_ms(&mut vm_fb, fn_name, reps_p, expected);
        let ms_nat = median_ms(&mut vm_nat, fn_name, reps_n, expected);
        let speedup = ms_plain / ms_nat;
        println!(
            "  {:<25} {:>8.3}ms {:>8.3}ms {:>9.4}ms {:>8.1}x {:>7.2}ms {:>10}",
            label, ms_plain, ms_fb, ms_nat, speedup, ref_aot, expected
        );
    }
}

const SHARED_SETUP_JS: &str = r#"
// 1. exact3-sumtree
const G_HEIGHTS = new Float64Array(16384);
for (let i = 0; i < 16384; i++) G_HEIGHTS[i] = 44.0 + (i & 31);
const G_SUMS = new Float64Array(32768);

// 2. exact3-spring
const G_T = new Float64Array(16);
const G_H = new Float64Array(16);
for (let i = 0; i < 16; i++) { G_T[i] = 1000.0 + i * 4.0; G_H[i] = 120.0 + i * 6.5; }
const G_OUT = new Float64Array(2400);

// 3. exact3-pair-b (25,000-row IBSL v1 TypedSlab)
const FEED_N = 25000;
const FEED_ROWS_OFF = 64 + FEED_N * 24;
const FEED_TOTAL = FEED_ROWS_OFF + FEED_N * 16;
const RAW_FEED = new Uint8Array(FEED_TOTAL);
{
    const dv = new DataView(RAW_FEED.buffer);
    RAW_FEED[0] = 73; RAW_FEED[1] = 66; RAW_FEED[2] = 83; RAW_FEED[3] = 76;
    dv.setUint32(4, 1, true); dv.setUint32(24, FEED_N, true); dv.setUint32(28, 16, true);
    dv.setUint32(36, 64, true); dv.setUint32(40, FEED_ROWS_OFF, true);
    dv.setUint32(44, FEED_TOTAL, true); dv.setUint32(56, FEED_TOTAL, true);
    for (let i = 0; i < FEED_N; i++) {
        dv.setFloat64(FEED_ROWS_OFF + i * 16, 1024.0 + ((i * 37) & 1023), true);
        dv.setUint32(FEED_ROWS_OFF + i * 16 + 8, i & 7, true);
        dv.setUint32(FEED_ROWS_OFF + i * 16 + 12, (i & 3) !== 0 ? 1 : 0, true);
    }
}
const FEED_OUT = new Uint32Array(FEED_N);

// 4. fuzzy-bm25-search (25,000-row IBSL v1 UTF-8 string slab)
function encAscii(s) { const b = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) b[i] = s.charCodeAt(i); return b; }
const DOC_RAW = (() => {
    const titles = [
        "Exact Fast Native TypeScript Engine", "Browser Zero Wasm Layout Helper",
        "Exact TypeScript Kernel Compiler", "Rust Virtualized List SumTree",
        "Audio Biquad DSP Filter Stage", "Binary CRDT Log Merge Protocol",
        "Exact Native TypeScript Slab Search", "Spatial Hash Broadphase Grid",
    ];
    const tags = ["core", "perf", "web", "dsp"];
    const tb = titles.map(encAscii), gb = tags.map(encAscii);
    const tOff = [], tLen = [], gOff = [], gLen = [];
    let poolLen = 0;
    for (let i = 0; i < tb.length; i++) { tOff.push(poolLen); tLen.push(tb[i].length); poolLen += tb[i].length; }
    for (let i = 0; i < gb.length; i++) { gOff.push(poolLen); gLen.push(gb[i].length); poolLen += gb[i].length; }
    const n = 25000, stride = 32, dirOff = 64, rowsOff = dirOff + n * 24, poolOff = rowsOff + n * stride, total = poolOff + poolLen;
    const ab = new ArrayBuffer(total), u8 = new Uint8Array(ab), dv = new DataView(ab);
    u8[0] = 73; u8[1] = 66; u8[2] = 83; u8[3] = 76;
    dv.setUint32(4, 1, true); dv.setUint32(24, n, true); dv.setUint32(28, stride, true); dv.setUint32(32, 1, true);
    dv.setUint32(36, dirOff, true); dv.setUint32(40, rowsOff, true); dv.setUint32(44, poolOff, true);
    dv.setUint32(48, poolLen, true); dv.setUint32(56, total, true);
    let p = poolOff;
    for (let i = 0; i < tb.length; i++) { u8.set(tb[i], p); p += tb[i].length; }
    for (let i = 0; i < gb.length; i++) { u8.set(gb[i], p); p += gb[i].length; }
    const u32 = new Uint32Array(ab, rowsOff, (n * stride) >>> 2);
    const f64 = new Float64Array(ab, rowsOff, (n * stride) >>> 3);
    for (let i = 0; i < n; i++) {
        const ti = i & 7, gi = (i * 3) & 3, r32 = i * 8;
        u32[r32] = tOff[ti]; u32[r32 + 1] = tLen[ti]; u32[r32 + 2] = gOff[gi]; u32[r32 + 3] = gLen[gi];
        f64[i * 4 + 2] = 1.0 + ((i * 37) & 255) * 0.125; u32[r32 + 6] = i & 7;
    }
    return u8;
})();
const BM25_QUERY = encAscii("typescript");
const BM25_TAG = encAscii("perf");
const BM25_IDX = new Uint32Array(25000);
const BM25_SCORES = new Float64Array(25000);

// 5. binary-crdt-merge (2 x 10,000-op binary logs)
function buildCrdtLog(n, seed) {
    const buf = new Uint8Array(n * 16), dv = new DataView(buf.buffer);
    let key = seed;
    for (let i = 0; i < n; i++) {
        key += 1 + ((i * 7 + seed) & 3);
        const o = i * 16;
        dv.setUint32(o, key >>> 0, true);
        dv.setUint32(o + 4, (100 + ((i * 13 + seed * 5) & 1023)) >>> 0, true);
        dv.setUint16(o + 8, (1 + ((i + seed) & 15)) >>> 0, true);
        buf[o + 10] = 1 + ((i + seed) % 3); buf[o + 11] = 0;
        dv.setFloat32(o + 12, ((i & 255) - 100) * 0.25, true);
    }
    return buf;
}
const LOG_A = buildCrdtLog(10000, 1);
const LOG_B = buildCrdtLog(10000, 2);
const OUT_LOG = new Uint8Array(20000 * 16);
function crdtChecksum(cnt) {
    const dv = new DataView(OUT_LOG.buffer);
    let s = cnt;
    for (let i = 0; i < cnt; i += 97) s = (s + (dv.getUint32(i * 16, true) & 255) + Math.floor(dv.getFloat32(i * 16 + 12, true))) | 0;
    return s;
}

// 6. json-token-scan (512 KiB NDJSON)
const JSON_SRC = (() => {
    const row = '{"id":12345,"name":"exact\\"fast\\"","score":98.75,"ok":true,"tags":["ts","rust","web"]}\n';
    const rlen = row.length, reps = Math.floor(524288 / rlen);
    const buf = new Uint8Array(reps * rlen);
    for (let r = 0; r < reps; r++) {
        const off = r * rlen;
        for (let j = 0; j < rlen; j++) buf[off + j] = row.charCodeAt(j);
    }
    return buf;
})();
const JSON_KIND = new Uint8Array(200000);
const JSON_START = new Uint32Array(200000);
const JSON_LEN = new Uint32Array(200000);

// 7. spatial-hash-broadphase (4,096 entities)
const SP_N = 4096;
const SP_PX = new Float32Array(SP_N), SP_PY = new Float32Array(SP_N), SP_RAD = new Float32Array(SP_N);
{
    let s = 123456789;
    for (let i = 0; i < SP_N; i++) {
        s = (Math.imul(s, 1664525) + 1013904223) >>> 0; SP_PX[i] = (s & 65535) * (1000.0 / 65536.0);
        s = (Math.imul(s, 1664525) + 1013904223) >>> 0; SP_PY[i] = (s & 65535) * (1000.0 / 65536.0);
        SP_RAD[i] = 4.0 + (i & 7) * 0.75;
    }
}
const SP_HEAD = new Int32Array(4096), SP_NEXT = new Int32Array(SP_N), SP_PAIRS = new Uint16Array(65536);
"#;

const PLAIN_JS_KERNELS: &str = r#"
// 1. Plain JS sumtree
function splitSum(sums, n, before, after) {
    const l = sums[n << 1];
    if (l === 0) return before;
    if (sums[(n << 1) + 1] === 0) return after;
    return Math.min(before + l, after);
}
globalThis.bench_sumtree = () => {
    const base = 16384, len = G_HEIGHTS.length;
    for (let i = 0; i < base; i++) G_SUMS[base + i] = i < len ? G_HEIGHTS[i] : 0;
    for (let n = base - 1; n >= 1; n--) G_SUMS[n] = G_SUMS[n << 1] + G_SUMS[(n << 1) + 1];
    let acc = G_SUMS[1];
    for (let k = 0; k < len; k++) {
        let n = base + k; G_SUMS[n] = 32.0 + ((k * 17) & 63);
        while (n > 1) { n >>= 1; G_SUMS[n] = G_SUMS[n << 1] + G_SUMS[(n << 1) + 1]; }
        const total = G_SUMS[1], query = total * (k & 1023) * (1.0 / 1024.0);
        let fn = 1, b = 0, a = total;
        while (fn < base) { const m = splitSum(G_SUMS, fn, b, a); fn <<= 1; if (m > query) a = m; else { b = m; fn++; } }
        const found = fn - base < len ? fn - base : -1;
        if (found >= 0) {
            let pn = 1, sp = base, rm = found, pb = 0, pa = G_SUMS[1];
            while (pn < base) { sp >>= 1; const mid = splitSum(G_SUMS, pn, pb, pa); pn <<= 1; if (rm >= sp) { pb = mid; pn++; rm -= sp; } else pa = mid; }
            acc += pb * 0.0001;
        }
    }
    return Math.floor(acc);
};

// 2. Plain JS spring
globalThis.bench_spring = () => {
    let totalFrames = 0;
    for (let r = 0; r < 500; r++) {
        let weights = 0, tSum = 0, hSum = 0;
        for (let i = 0; i < 16; i++) { const w = Math.max(0, 1 - (1064 - G_T[i]) * 0.01); weights += w; tSum += w * (G_T[i] - 1064); hSum += w * G_H[i]; }
        const meanT = tSum / weights, meanH = hSum / weights;
        let cov = 0, varT = 0;
        for (let i = 0; i < 16; i++) { const w = Math.max(0, 1 - (1064 - G_T[i]) * 0.01); const off = G_T[i] - 1064 - meanT; cov += w * off * (G_H[i] - meanH); varT += w * off * off; }
        const vel = varT > 0 ? 1000 * cov / varT : 0;
        const damping = 16.0 + (r & 31), x = 140.0, alpha = damping * 0.5, omegaSq = 300.0;
        const d = alpha * alpha - omegaSq, eps = omegaSq * 1e-12, initial = vel + alpha * x, invRate = 1 / 240.0;
        let count = 0;
        if (d < -eps) {
            const omega = Math.sqrt(-d), b = initial / omega;
            for (let step = 0; step < 2400; step++) {
                const t = step * invRate, decay = Math.exp(-alpha * t), ph = omega * t, c = Math.cos(ph), s = Math.sin(ph);
                const off = decay * (x * c + b * s), spd = decay * ((-alpha * x + b * omega) * c + (-alpha * b - x * omega) * s);
                if (Math.abs(off) < 0.05 && Math.abs(spd) < 0.05) break;
                G_OUT[step] = Math.max(0, 80.0 + off); count = step + 1;
            }
        } else if (Math.abs(d) <= eps) {
            for (let step = 0; step < 2400; step++) {
                const t = step * invRate, decay = Math.exp(-alpha * t), val = x + initial * t;
                const off = decay * val, spd = decay * (initial - alpha * val);
                if (Math.abs(off) < 0.05 && Math.abs(spd) < 0.05) break;
                G_OUT[step] = Math.max(0, 80.0 + off); count = step + 1;
            }
        } else {
            const root = Math.sqrt(d), r1 = -omegaSq / (alpha + root), r2 = -alpha - root, moving = vel - r1 * x, invDiff = 1 / (r1 - r2);
            for (let step = 0; step < 2400; step++) {
                const t = step * invRate, e1 = Math.exp(r1 * t), e2 = Math.exp(r2 * t), phi = -e1 * (Math.exp((r2 - r1) * t) - 1) * invDiff;
                const off = x * e1 + moving * phi, spd = r1 * x * e1 + moving * (r1 * phi + e2);
                if (Math.abs(off) < 0.05 && Math.abs(spd) < 0.05) break;
                G_OUT[step] = Math.max(0, 80.0 + off); count = step + 1;
            }
        }
        totalFrames = (totalFrames + count) | 0;
    }
    return totalFrames;
};

// 3. Plain JS pair-b
const _feedF64 = new Float64Array(RAW_FEED.buffer, FEED_ROWS_OFF, FEED_N * 2);
const _feedU32 = new Uint32Array(RAW_FEED.buffer, FEED_ROWS_OFF, FEED_N * 4);
globalThis.bench_pair_b = () => {
    let total = 0;
    for (let r = 0; r < 10; r++) {
        let outCount = 0;
        for (let i = 0; i < FEED_N; i++) {
            if (_feedU32[i * 4 + 3] !== 0 && _feedF64[i * 2] >= 1500.0 && (((1 << _feedU32[i * 4 + 2]) & 0x15) !== 0)) {
                FEED_OUT[outCount++] = i;
            }
        }
        total = (total + outCount) | 0;
    }
    return total;
};

// 4. Plain JS fuzzy-bm25
const _bmDv = new DataView(DOC_RAW.buffer), _bmRows = _bmDv.getUint32(40, true), _bmPoolOff = _bmDv.getUint32(44, true), _bmPoolLen = _bmDv.getUint32(48, true);
const _bmU32 = new Uint32Array(DOC_RAW.buffer, _bmRows, 25000 * 8), _bmF64 = new Float64Array(DOC_RAW.buffer, _bmRows, 25000 * 4);
const _bmPool = new Uint8Array(DOC_RAW.buffer, _bmPoolOff, _bmPoolLen), _bmPref = encAscii("Exact");
function _bmFold(pool, ho, hl, nd) {
    const nl = nd.length; if (nl > hl) return false;
    const lim = hl - nl; let n0 = nd[0]; if (n0 >= 65 && n0 <= 90) n0 += 32;
    for (let i = 0; i <= lim; i++) {
        let c = pool[ho + i]; if (c >= 65 && c <= 90) c += 32;
        if (c === n0) {
            let j = 1;
            while (j < nl) { let a = pool[ho + i + j], b = nd[j]; if (a >= 65 && a <= 90) a += 32; if (b >= 65 && b <= 90) b += 32; if (a !== b) break; j++; }
            if (j === nl) return true;
        }
    }
    return false;
}
globalThis.bench_bm25 = () => {
    let found = 0;
    for (let i = 0; i < 25000; i++) {
        const r32 = i * 8, cat = _bmU32[r32 + 6];
        if (((1 << (cat & 31)) & 0x55) === 0) continue;
        const to = _bmU32[r32], tl = _bmU32[r32 + 1];
        if (_bmFold(_bmPool, to, tl, BM25_QUERY)) {
            let s = _bmF64[i * 4 + 2] * 1.5;
            if (tl >= 5) { let ok = true; for (let k = 0; k < 5; k++) if (_bmPool[to + k] !== _bmPref[k]) { ok = false; break; } if (ok) s += 4.0; }
            const go = _bmU32[r32 + 2], gl = _bmU32[r32 + 3];
            if (gl === BM25_TAG.length) { let ok = true; for (let k = 0; k < gl; k++) if (_bmPool[go + k] !== BM25_TAG[k]) { ok = false; break; } if (ok) s += 2.5; }
            BM25_IDX[found] = found; BM25_SCORES[found] = s; found++;
        }
    }
    for (let i = 1; i < 20; i++) { const k = BM25_IDX[i]; let j = i - 1; while (j >= 0 && BM25_SCORES[BM25_IDX[j]] < BM25_SCORES[k]) { BM25_IDX[j + 1] = BM25_IDX[j]; j--; } BM25_IDX[j + 1] = k; }
    let minTop = BM25_SCORES[BM25_IDX[19]];
    for (let i = 20; i < found; i++) {
        if (BM25_SCORES[i] > minTop) {
            BM25_IDX[19] = i; let j = 19;
            while (j > 0 && BM25_SCORES[BM25_IDX[j - 1]] < BM25_SCORES[BM25_IDX[j]]) { const t = BM25_IDX[j]; BM25_IDX[j] = BM25_IDX[j - 1]; BM25_IDX[j - 1] = t; j--; }
            minTop = BM25_SCORES[BM25_IDX[19]];
        }
    }
    let s = Math.floor(BM25_SCORES[BM25_IDX[0]] * 1000);
    for (let i = 0; i < 20; i++) s += Math.floor(BM25_SCORES[BM25_IDX[i]] * 100);
    return s;
};

// 5. Plain JS binary-crdt-merge
const _dvA = new DataView(LOG_A.buffer), _dvB = new DataView(LOG_B.buffer), _dvO = new DataView(OUT_LOG.buffer);
function _copyRec(src, dvS, so, po) {
    _dvO.setUint32(po, dvS.getUint32(so, true), true); _dvO.setUint32(po + 4, dvS.getUint32(so + 4, true), true);
    _dvO.setUint16(po + 8, dvS.getUint16(so + 8, true), true);
    OUT_LOG[po + 10] = src[so + 10]; OUT_LOG[po + 11] = src[so + 11];
    _dvO.setFloat32(po + 12, dvS.getFloat32(so + 12, true), true);
}
globalThis.bench_crdt = () => {
    let pa = 0, pb = 0, po = 0; const lenA = LOG_A.length, lenB = LOG_B.length, cap = OUT_LOG.length;
    while (pa + 16 <= lenA && pb + 16 <= lenB && po + 16 <= cap) {
        const ka = _dvA.getUint32(pa, true), kb = _dvB.getUint32(pb, true);
        if (ka < kb) { _copyRec(LOG_A, _dvA, pa, po); pa += 16; po += 16; }
        else if (kb < ka) { _copyRec(LOG_B, _dvB, pb, po); pb += 16; po += 16; }
        else {
            const la = _dvA.getUint32(pa + 4, true), lb = _dvB.getUint32(pb + 4, true);
            const na = _dvA.getUint16(pa + 8, true), nb = _dvB.getUint16(pb + 8, true);
            const opa = LOG_A[pa + 10], opb = LOG_B[pb + 10];
            if (opa === 3 && opb === 3) {
                const maxL = la >= lb ? la : lb, maxN = la > lb ? na : (lb > la ? nb : (na >= nb ? na : nb));
                _dvO.setUint32(po, ka, true); _dvO.setUint32(po + 4, maxL, true); _dvO.setUint16(po + 8, maxN, true);
                OUT_LOG[po + 10] = 3; OUT_LOG[po + 11] = 0;
                _dvO.setFloat32(po + 12, _dvA.getFloat32(pa + 12, true) + _dvB.getFloat32(pb + 12, true), true);
            } else {
                const aWins = la > lb || (la === lb && na >= nb), winOp = aWins ? opa : opb;
                if (winOp === 2) {
                    _dvO.setUint32(po, ka, true); _dvO.setUint32(po + 4, aWins ? la : lb, true); _dvO.setUint16(po + 8, aWins ? na : nb, true);
                    OUT_LOG[po + 10] = 2; OUT_LOG[po + 11] = 1; _dvO.setFloat32(po + 12, 0.0, true);
                } else if (aWins) _copyRec(LOG_A, _dvA, pa, po); else _copyRec(LOG_B, _dvB, pb, po);
            }
            pa += 16; pb += 16; po += 16;
        }
    }
    while (pa + 16 <= lenA && po + 16 <= cap) { _copyRec(LOG_A, _dvA, pa, po); pa += 16; po += 16; }
    while (pb + 16 <= lenB && po + 16 <= cap) { _copyRec(LOG_B, _dvB, pb, po); pb += 16; po += 16; }
    return crdtChecksum(po >>> 4);
};

// 6. Plain JS json-token-scan
globalThis.bench_json = () => {
    const n = JSON_SRC.length, cap = JSON_KIND.length; let i = 0, count = 0;
    while (i < n && count < cap) {
        const c = JSON_SRC[i];
        switch (c) {
            case 32: case 9: case 10: case 13: i++; break;
            case 123: JSON_KIND[count] = 1; JSON_START[count] = i; JSON_LEN[count] = 1; count++; i++; break;
            case 125: JSON_KIND[count] = 2; JSON_START[count] = i; JSON_LEN[count] = 1; count++; i++; break;
            case 91: JSON_KIND[count] = 3; JSON_START[count] = i; JSON_LEN[count] = 1; count++; i++; break;
            case 93: JSON_KIND[count] = 4; JSON_START[count] = i; JSON_LEN[count] = 1; count++; i++; break;
            case 58: JSON_KIND[count] = 5; JSON_START[count] = i; JSON_LEN[count] = 1; count++; i++; break;
            case 44: JSON_KIND[count] = 6; JSON_START[count] = i; JSON_LEN[count] = 1; count++; i++; break;
            case 34: {
                const st = i; i++;
                while (i < n) { const b = JSON_SRC[i]; if (b === 92) i += 2; else if (b === 34) { i++; break; } else i++; }
                const ep = i <= n ? i : n;
                JSON_KIND[count] = 7; JSON_START[count] = st; JSON_LEN[count] = ep - st; count++; break;
            }
            default: {
                const st = i; const isNum = (c >= 48 && c <= 57) || c === 45; i++;
                while (i < n) { const b = JSON_SRC[i]; if (b === 32 || b === 9 || b === 10 || b === 13 || b === 44 || b === 125 || b === 93 || b === 58) break; i++; }
                JSON_KIND[count] = isNum ? 8 : 9; JSON_START[count] = st; JSON_LEN[count] = i - st; count++; break;
            }
        }
    }
    return count + JSON_LEN[count - 2];
};

// 7. Plain JS spatial-hash-broadphase
globalThis.bench_spatial = () => {
    const n = SP_N, mask = 4095, maxPairs = SP_PAIRS.length >> 1, inv = 1.0 / 20.0;
    for (let c = 0; c < 4096; c++) SP_HEAD[c] = -1;
    for (let i = 0; i < n; i++) {
        const cx = Math.floor(SP_PX[i] * inv) | 0, cy = Math.floor(SP_PY[i] * inv) | 0;
        const b = (Math.imul(cx, 73856093) ^ Math.imul(cy, 19349663)) & mask;
        SP_NEXT[i] = SP_HEAD[b]; SP_HEAD[b] = i;
    }
    let pairs = 0;
    for (let i = 0; i < n; i++) {
        const xi = SP_PX[i], yi = SP_PY[i], ri = SP_RAD[i];
        const cx = Math.floor(xi * inv) | 0, cy = Math.floor(yi * inv) | 0;
        for (let dy = -1; dy <= 1; dy++) {
            for (let dx = -1; dx <= 1; dx++) {
                const b = (Math.imul(cx + dx, 73856093) ^ Math.imul(cy + dy, 19349663)) & mask;
                let j = SP_HEAD[b];
                while (j >= 0) {
                    if (j > i) {
                        const ddx = SP_PX[j] - xi, ddy = SP_PY[j] - yi, rr = ri + SP_RAD[j];
                        if (ddx * ddx + ddy * ddy <= rr * rr) {
                            if (pairs < maxPairs) { SP_PAIRS[pairs << 1] = i; SP_PAIRS[(pairs << 1) | 1] = j; }
                            pairs++;
                        }
                    }
                    j = SP_NEXT[j];
                }
            }
        }
    }
    return pairs;
};
"#;
