//! End-to-end `ibex-vm` <-> `ibex-seam` -> compiled Ibex TS C11 native leaf integration test
//! and Gate 1b end-to-end boundary timing measurement (`LLP 0020.001 §2.2 & Gate 1b`).
//!
//! Demonstrates:
//!   1. Zero-copy Rust `ibex-seam::TypedSlab` -> JS `Uint8Array` inside `ibex-vm` ->
//!      `ibex_seam::views::as_bytes` raw pointer extraction -> compiled Ibex TS C11 leaf (`.dylib`).
//!   2. Content-hash OTA dispatch (hash match -> native C11; hash mismatch -> `.ibc` fallback).
//!   3. Pre-execution resumability check (`vm.fuel_remaining() != u64::MAX` -> selects `.ibc`
//!      before executing native leaf so mutable caller buffers are never torn mid-call).
//!
//! @ref LLP 0020.001#gate-1--timeboxed-exact3-workload-discovery--4-arm-kill-gate-deadline-2026-12-20

use std::ffi::CString;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

use ibex_seam::{
    DEFAULT_DECODE_BUDGET_BYTES, SlabFieldKind, StringOffsetMode, TypedSlabBuilder,
    TypedSlabSchema, alloc_uint8_array_from_bytes, as_bytes,
};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig, alloc_external_native_fn, register_external_native};

use crate::{CEmitOptions, check_and_certify, compile_to_ibc, emit_c};

type FilterFeedFn = unsafe extern "C" fn(
    *const u8,
    u32,
    f64,
    u32,
    *mut u32,
    u32,
    *mut i32,
    *mut *const core::ffi::c_char,
) -> u32;
type RunBurstFn = unsafe extern "C" fn(
    *const f64,
    u32,
    *mut f64,
    u32,
    i32,
    *mut f64,
    *mut *const core::ffi::c_char,
) -> u32;

unsafe extern "C" {
    fn dlopen(filename: *const core::ffi::c_char, flags: core::ffi::c_int) -> *mut core::ffi::c_void;
    fn dlsym(handle: *mut core::ffi::c_void, symbol: *const core::ffi::c_char) -> *mut core::ffi::c_void;
    fn dlclose(handle: *mut core::ffi::c_void) -> core::ffi::c_int;
}

const RTLD_NOW: core::ffi::c_int = 2;

static BAKED_FILTER_FN: AtomicUsize = AtomicUsize::new(0);
static BAKED_FILTER_HASH: AtomicU64 = AtomicU64::new(0);
static BAKED_SUMTREE_FN: AtomicUsize = AtomicUsize::new(0);
static BAKED_SUMTREE_HASH: AtomicU64 = AtomicU64::new(0);
static NATIVE_HITS: AtomicUsize = AtomicUsize::new(0);
static FALLBACK_HITS: AtomicUsize = AtomicUsize::new(0);

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn compile_c_to_dylib(c_source: &str, out_dylib: &Path) {
    let mut cmd = Command::new("clang");
    cmd.arg("-std=gnu11")
        .arg("-O3")
        .arg("-ffp-contract=off")
        .arg("-fno-fast-math")
        .arg("-shared")
        .arg("-fPIC")
        .arg("-x")
        .arg("c")
        .arg("-")
        .arg("-o")
        .arg(out_dylib)
        .arg("-lm")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("spawn clang -shared");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(c_source.as_bytes())
        .expect("pipe C to clang");
    let out = child.wait_with_output().expect("wait clang");
    assert!(
        out.status.success(),
        "clang -shared failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn ibx_seam_dispatcher(
    vm: &mut Vm,
    _this: Value,
    args: &[Value],
    op_id: u16,
) -> Result<Value, Value> {
    let resumable_fuel = vm.fuel_remaining() != u64::MAX;
    match op_id {
        0 => {
            let req_hash_lo = args[4].as_f64().unwrap_or(0.0) as u32;
            let baked_hash_lo = (BAKED_FILTER_HASH.load(Ordering::Acquire) & 0xFFFF_FFFF) as u32;
            let fn_addr = BAKED_FILTER_FN.load(Ordering::Acquire);
            if resumable_fuel || req_hash_lo != baked_hash_lo || fn_addr == 0 {
                FALLBACK_HITS.fetch_add(1, Ordering::Relaxed);
                return vm.call_value(args[5], Value::UNDEFINED, &args[0..4]);
            }
            // Zero-copy raw pointer extraction (all `&Vm` borrows end before calling C or raising JS error!).
            let (raw_ptr, raw_len) = {
                let raw_bytes = as_bytes(vm, args[0]).ok_or(Value::UNDEFINED)?;
                (raw_bytes.as_ptr(), raw_bytes.len() as u32)
            };
            let (out_ptr, out_len) = {
                let out_bytes = as_bytes(vm, args[3]).ok_or(Value::UNDEFINED)?;
                if !(out_bytes.as_ptr() as usize).is_multiple_of(4) {
                    return Err(Value::UNDEFINED);
                }
                (out_bytes.as_ptr() as *mut u32, (out_bytes.len() / 4) as u32)
            };
            let min_score = args[1].as_f64().unwrap_or(0.0);
            let cat_mask = args[2].as_f64().unwrap_or(0.0) as u32;
            let f: FilterFeedFn = unsafe { core::mem::transmute(fn_addr) };
            let mut count: i32 = 0;
            let mut trap_msg: *const core::ffi::c_char = core::ptr::null();
            let st = unsafe {
                f(
                    raw_ptr,
                    raw_len,
                    min_score,
                    cat_mask,
                    out_ptr,
                    out_len,
                    &mut count,
                    &mut trap_msg,
                )
            };
            if st != 0 {
                let msg = if trap_msg.is_null() {
                    "ibex-ts trap"
                } else {
                    unsafe { core::ffi::CStr::from_ptr(trap_msg) }
                        .to_str()
                        .unwrap_or("ibex-ts trap")
                };
                return Err(vm.make_range_error(msg));
            }
            NATIVE_HITS.fetch_add(1, Ordering::Relaxed);
            Ok(Value::from_f64(count as f64))
        }
        1 => {
            let req_hash_lo = args[3].as_f64().unwrap_or(0.0) as u32;
            let baked_hash_lo = (BAKED_SUMTREE_HASH.load(Ordering::Acquire) & 0xFFFF_FFFF) as u32;
            let fn_addr = BAKED_SUMTREE_FN.load(Ordering::Acquire);
            if resumable_fuel || req_hash_lo != baked_hash_lo || fn_addr == 0 {
                FALLBACK_HITS.fetch_add(1, Ordering::Relaxed);
                return vm.call_value(args[4], Value::UNDEFINED, &args[0..3]);
            }
            let (h_ptr, h_len) = {
                let h_bytes = as_bytes(vm, args[0]).ok_or(Value::UNDEFINED)?;
                if !(h_bytes.as_ptr() as usize).is_multiple_of(8) {
                    return Err(Value::UNDEFINED);
                }
                (h_bytes.as_ptr() as *const f64, (h_bytes.len() / 8) as u32)
            };
            let (s_ptr, s_len) = {
                let s_bytes = as_bytes(vm, args[1]).ok_or(Value::UNDEFINED)?;
                if !(s_bytes.as_ptr() as usize).is_multiple_of(8) {
                    return Err(Value::UNDEFINED);
                }
                (s_bytes.as_ptr() as *mut f64, (s_bytes.len() / 8) as u32)
            };
            let base = args[2].as_f64().unwrap_or(0.0) as i32;
            let f: RunBurstFn = unsafe { core::mem::transmute(fn_addr) };
            let mut ans: f64 = 0.0;
            let mut trap_msg: *const core::ffi::c_char = core::ptr::null();
            let st = unsafe { f(h_ptr, h_len, s_ptr, s_len, base, &mut ans, &mut trap_msg) };
            if st != 0 {
                let msg = if trap_msg.is_null() {
                    "ibex-ts trap"
                } else {
                    unsafe { core::ffi::CStr::from_ptr(trap_msg) }
                        .to_str()
                        .unwrap_or("ibex-ts trap")
                };
                return Err(vm.make_range_error(msg));
            }
            NATIVE_HITS.fetch_add(1, Ordering::Relaxed);
            Ok(Value::from_f64(ans))
        }
        _ => Err(Value::UNDEFINED),
    }
}

#[test]
fn gate1b_end_to_end_ibex_vm_seam_native_leaf_and_hash_fuel_fallbacks() {
    // 1. Real Exact3 Pair B kernel + real Exact3 SumTree kernel in pure-2A Ibex TS!
    let pair_b_src = r#"
type FeedRow = Value<{ readonly score: f64; readonly category: u32; readonly unread: boolean }>;

export function filterFeed(slab: SlabView<FeedRow>, minScore: f64, catMask: u32, outIdx: Uint32Array): i32 {
    let outCount: i32 = 0;
    const cap: i32 = i32(outIdx.length);
    for (let i = 0; i < slab.length; i++) {
        if (slab.at(i).unread && slab.at(i).score >= minScore && ((1 << slab.at(i).category) & catMask) !== 0) {
            if (outCount < cap) {
                outIdx[outCount] = u32(i);
                outCount = (outCount + 1) | 0;
            }
        }
    }
    return outCount;
}

export function filterFeedBytes(raw: Uint8Array, minScore: f64, catMask: u32, outIdx: Uint32Array): i32 {
    const slab: SlabView<FeedRow> = openSlab<FeedRow>(raw);
    return filterFeed(slab, minScore, catMask, outIdx);
}
"#;

    let sumtree_src = r#"
function splitSum(sums: Float64Array, n: i32, before: f64, after: f64): f64 {
    const l: f64 = sums[(n << 1) | 0];
    if (l === 0.0) return before;
    if (sums[((n << 1) + 1) | 0] === 0.0) return after;
    return Math.min(before + l, after);
}
function buildSums(heights: Float64Array, sums: Float64Array, base: i32): f64 {
    const len: i32 = i32(heights.length);
    for (let i = 0; i < base; i++) {
        sums[(base + i) | 0] = i < len ? heights[i] : 0.0;
    }
    let n: i32 = (base - 1) | 0;
    while (n >= 1) {
        sums[n] = sums[(n << 1) | 0] + sums[((n << 1) + 1) | 0];
        n = (n - 1) | 0;
    }
    return sums[1];
}
function setHeight(sums: Float64Array, base: i32, idx: i32, h: f64): void {
    let n: i32 = (base + idx) | 0;
    sums[n] = h;
    while (n > 1) {
        n = n >> 1;
        sums[n] = sums[(n << 1) | 0] + sums[((n << 1) + 1) | 0];
    }
}
function prefixOffset(sums: Float64Array, base: i32, len: i32, end: i32): f64 {
    if (end >= len) return sums[1];
    let n: i32 = 1;
    let span: i32 = base;
    let rem: i32 = end;
    let before: f64 = 0.0;
    let after: f64 = sums[1];
    while (n < base) {
        span = span >> 1;
        const mid: f64 = splitSum(sums, n, before, after);
        n = (n << 1) | 0;
        if (rem >= span) { before = mid; n = (n + 1) | 0; rem = (rem - span) | 0; }
        else { after = mid; }
    }
    return before;
}
function findOffset(sums: Float64Array, base: i32, len: i32, offset: f64): i32 {
    const total: f64 = sums[1];
    if (len === 0 || total === 0.0 || !(total > offset)) return -1;
    let n: i32 = 1;
    let before: f64 = 0.0;
    let after: f64 = total;
    while (n < base) {
        const b: f64 = splitSum(sums, n, before, after);
        n = (n << 1) | 0;
        if (b > offset) { after = b; } else { before = b; n = (n + 1) | 0; }
    }
    const i: i32 = (n - base) | 0;
    return i < len ? i : -1;
}
export function runBurst(heights: Float64Array, sums: Float64Array, base: i32): f64 {
    const len: i32 = i32(heights.length);
    let acc: f64 = buildSums(heights, sums, base);
    for (let k = 0; k < len; k++) {
        setHeight(sums, base, k, 32.0 + f64((k * 17) & 63));
        const total: f64 = sums[1];
        const query: f64 = total * f64(k & 1023) * (1.0 / 1024.0);
        const found: i32 = findOffset(sums, base, len, query);
        if (found >= 0) { acc += prefixOffset(sums, base, len, found) * 0.0001; }
    }
    return Math.floor(acc);
}
"#;

    let ch_pb = check_and_certify("pair_b.ibx.ts", pair_b_src, false).expect("check pair_b");
    let ch_st = check_and_certify("sumtree.ibx.ts", sumtree_src, false).expect("check sumtree");

    let c_opts = CEmitOptions {
        emit_main: false,
        symbol_prefix: String::new(),
        fast_build: false,
        ubsan: false,
        ..Default::default()
    };
    let ext = std::env::consts::DLL_EXTENSION;
    let pb_dylib = std::env::temp_dir().join(format!("ibx_pair_b_{}.{ext}", std::process::id()));
    let st_dylib = std::env::temp_dir().join(format!("ibx_sumtree_{}.{ext}", std::process::id()));
    compile_c_to_dylib(&emit_c(&ch_pb.module, &c_opts), &pb_dylib);
    compile_c_to_dylib(&emit_c(&ch_st.module, &c_opts), &st_dylib);

    let pb_cpath = CString::new(pb_dylib.to_string_lossy().as_bytes()).unwrap();
    let st_cpath = CString::new(st_dylib.to_string_lossy().as_bytes()).unwrap();
    let pb_handle = unsafe { dlopen(pb_cpath.as_ptr(), RTLD_NOW) };
    let st_handle = unsafe { dlopen(st_cpath.as_ptr(), RTLD_NOW) };
    assert!(!pb_handle.is_null() && !st_handle.is_null(), "dlopen failed");

    let sym_pb = CString::new("ibx_filterFeed").unwrap();
    let sym_st = CString::new("ibx_runBurst").unwrap();
    let pb_ptr = unsafe { dlsym(pb_handle, sym_pb.as_ptr()) } as usize;
    let st_ptr = unsafe { dlsym(st_handle, sym_st.as_ptr()) } as usize;
    assert!(pb_ptr != 0 && st_ptr != 0, "dlsym failed");

    let pb_hash = fnv1a_64(pair_b_src.as_bytes());
    let st_hash = fnv1a_64(sumtree_src.as_bytes());
    BAKED_FILTER_FN.store(pb_ptr, Ordering::Release);
    BAKED_FILTER_HASH.store(pb_hash, Ordering::Release);
    BAKED_SUMTREE_FN.store(st_ptr, Ordering::Release);
    BAKED_SUMTREE_HASH.store(st_hash, Ordering::Release);
    NATIVE_HITS.store(0, Ordering::Relaxed);
    FALLBACK_HITS.store(0, Ordering::Relaxed);

    // 2. Build a real 25,000-row IBSL v1 TypedSlab using `ibex-seam` in Rust!
    let n_rows = 25_000usize;
    let schema = TypedSlabSchema::new(
        0xFEED_0001,
        vec![
            ("score".into(), SlabFieldKind::F64, false),
            ("category".into(), SlabFieldKind::U32, false),
            ("unread".into(), SlabFieldKind::Bool, false),
        ],
    )
    .expect("schema");
    let mut b = TypedSlabBuilder::new(
        &schema,
        1,
        n_rows,
        StringOffsetMode::Utf8Bytes,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    for i in 0..n_rows {
        b.begin_row(i as u64, 1, 0).unwrap();
        b.set_f64(0, 1024.0 + ((i * 37) & 1023) as f64).unwrap();
        b.set_u32(1, (i & 7) as u32).unwrap();
        b.set_bool(2, (i & 3) != 0).unwrap();
        b.finish_row().unwrap();
    }
    let slab = b.finish().expect("finish 25k slab");

    // 3. Boot `ibex-vm`, inject slab bytes + register external native seam dispatcher, load .ibc fallbacks!
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let mod_id = register_external_native(&mut vm, ibx_seam_dispatcher);
    let fn_pb = alloc_external_native_fn(&mut vm, "__ibxLeafFilter", mod_id, 0).unwrap();
    let fn_st = alloc_external_native_fn(&mut vm, "__ibxLeafSumTree", mod_id, 1).unwrap();
    vm.set_global("__ibxLeafFilter", Value::from_object(fn_pb)).unwrap();
    vm.set_global("__ibxLeafSumTree", Value::from_object(fn_st)).unwrap();
    let (slab_js, _slab_ab) = alloc_uint8_array_from_bytes(&mut vm, slab.as_bytes()).unwrap();
    vm.set_global("RAW_FEED", slab_js).unwrap();

    vm.run_module(compile_to_ibc(&ch_pb.module, false).unwrap())
        .unwrap();
    vm.run_module(compile_to_ibc(&ch_st.module, false).unwrap())
        .unwrap();

    // Load a small JS driver inside `ibex-vm` that exercises native seam, hash mismatch OTA, and fuel resumability!
    let pb_hash_lo = (pb_hash & 0xFFFF_FFFF) as u32;
    let st_hash_lo = (st_hash & 0xFFFF_FFFF) as u32;
    let driver = format!(
        r#"
const OUT_A = new Uint32Array(25000);
const OUT_B = new Uint32Array(25000);
const G_HEIGHTS = new Float64Array(16384);
for (let i = 0; i < 16384; i++) G_HEIGHTS[i] = 44.0 + (i & 31);
const G_SUMS = new Float64Array(32768);

function callFilterNative() {{
    let total = 0;
    for (let r = 0; r < 10; r++) total += __ibxLeafFilter(RAW_FEED, 1500.0, 0x15, OUT_A, {pb_hash_lo}, filterFeedBytes);
    return total;
}}
function callFilterOtaFallback() {{
    let total = 0;
    for (let r = 0; r < 10; r++) total += __ibxLeafFilter(RAW_FEED, 1500.0, 0x15, OUT_B, {pb_hash_lo} ^ 1, filterFeedBytes);
    return total;
}}
function callFilterOnceNative() {{
    return __ibxLeafFilter(RAW_FEED, 1500.0, 0x15, OUT_A, {pb_hash_lo}, filterFeedBytes);
}}
function callSumTreeNative() {{
    return __ibxLeafSumTree(G_HEIGHTS, G_SUMS, 16384, {st_hash_lo}, runBurst);
}}
function callSumTreeIbc() {{
    return __ibxLeafSumTree(G_HEIGHTS, G_SUMS, 16384, {st_hash_lo} ^ 1, runBurst);
}}
function checkOutputsEqual(count) {{
    for (let i = 0; i < count; i++) if (OUT_A[i] !== OUT_B[i]) return 0;
    return 1;
}}
function testNativeTrapCatchable() {{
    let ok = 0;
    // 1. Corrupt slab trapped in native C11 leaf -> catchable JS RangeError!
    try {{
        __ibxLeafFilter(new Uint8Array([1, 2, 3, 4]), 1500.0, 0x15, OUT_A, {pb_hash_lo}, filterFeedBytes);
    }} catch (e) {{
        if (e instanceof RangeError) ok += 1;
    }}
    // 2. Aliased mutable buffer in SumTree native C11 leaf -> catchable JS RangeError!
    try {{
        __ibxLeafSumTree(G_SUMS, G_SUMS, 16384, {st_hash_lo}, runBurst);
    }} catch (e) {{
        if (e instanceof RangeError) ok += 1;
    }}
    return ok;
}}
"#
    );
    let d_ibc = ibex_compile::compile_source(
        &driver,
        &ibex_compile::CompileOptions {
            is_typescript: false,
            filename: "driver.js".into(),
            ..Default::default()
        },
    )
    .unwrap();
    vm.run_module(d_ibc).unwrap();

    // (A) Verify Pair B: native seam vs OTA hash-mismatch .ibc produce identical counts AND identical OUT_A == OUT_B!
    let f_nat = vm.get_global("callFilterNative");
    let f_ota = vm.get_global("callFilterOtaFallback");
    let f_eq = vm.get_global("checkOutputsEqual");

    // 1 warmup + median of 3 (matches Gate 1b benchmark methodology).
    let v_nat = vm.call_value(f_nat, Value::UNDEFINED, &[]).unwrap();
    let v_ota = vm.call_value(f_ota, Value::UNDEFINED, &[]).unwrap();
    let mut pb_nat_samples = [0.0f64; 3];
    let mut pb_ibc_samples = [0.0f64; 3];
    for i in 0..3 {
        let t0 = Instant::now();
        let vn = vm.call_value(f_nat, Value::UNDEFINED, &[]).unwrap();
        pb_nat_samples[i] = t0.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(vn.as_f64(), v_nat.as_f64());

        let t1 = Instant::now();
        let vo = vm.call_value(f_ota, Value::UNDEFINED, &[]).unwrap();
        pb_ibc_samples[i] = t1.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(vo.as_f64(), v_ota.as_f64());
    }
    pb_nat_samples.sort_by(f64::total_cmp);
    pb_ibc_samples.sort_by(f64::total_cmp);
    let pb_nat_ms = pb_nat_samples[1];
    let pb_ibc_ms = pb_ibc_samples[1];

    assert_eq!(v_nat.as_f64(), v_ota.as_f64(), "Pair B native != OTA .ibc!");
    let single_count = (v_nat.as_f64().unwrap() / 10.0) as i32;
    let eq = vm
        .call_value(f_eq, Value::UNDEFINED, &[Value::from_f64(single_count as f64)])
        .unwrap();
    assert_eq!(eq.as_f64(), Some(1.0), "OUT_A != OUT_B contents mismatch!");
    assert_eq!(NATIVE_HITS.load(Ordering::Relaxed), 40);
    assert_eq!(FALLBACK_HITS.load(Ordering::Relaxed), 40);

    // (B) Verify pre-execution resumability rule: when fuel budget is active, dispatcher selects .ibc BEFORE native!
    let f_once = vm.get_global("callFilterOnceNative");
    vm.set_fuel_budget(50_000_000);
    let v_fuel = vm.call_value(f_once, Value::UNDEFINED, &[]).unwrap();
    vm.set_fuel_budget(u64::MAX);
    assert_eq!(v_fuel.as_f64(), Some(single_count as f64));
    assert_eq!(NATIVE_HITS.load(Ordering::Relaxed), 40, "resumable fuel call MUST NOT enter native leaf!");
    assert_eq!(FALLBACK_HITS.load(Ordering::Relaxed), 41, "resumable fuel call MUST select .ibc before entry!");

    // (C) Verify SumTree end-to-end: ibex-vm -> ibex-seam -> C11 native leaf vs .ibc!
    let s_nat = vm.get_global("callSumTreeNative");
    let s_ibc = vm.get_global("callSumTreeIbc");
    let sv_nat = vm.call_value(s_nat, Value::UNDEFINED, &[]).unwrap();
    let sv_ibc = vm.call_value(s_ibc, Value::UNDEFINED, &[]).unwrap();
    let mut st_nat_samples = [0.0f64; 3];
    let mut st_ibc_samples = [0.0f64; 3];
    for i in 0..3 {
        let t2 = Instant::now();
        let sn = vm.call_value(s_nat, Value::UNDEFINED, &[]).unwrap();
        st_nat_samples[i] = t2.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(sn.as_f64(), sv_nat.as_f64());

        let t3 = Instant::now();
        let si = vm.call_value(s_ibc, Value::UNDEFINED, &[]).unwrap();
        st_ibc_samples[i] = t3.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(si.as_f64(), sv_ibc.as_f64());
    }
    st_nat_samples.sort_by(f64::total_cmp);
    st_ibc_samples.sort_by(f64::total_cmp);
    let st_nat_ms = st_nat_samples[1];
    let st_ibc_ms = st_ibc_samples[1];
    assert_eq!(sv_nat.as_f64(), sv_ibc.as_f64(), "SumTree native != .ibc!");

    // (D) Verify non-aborting native C11 leaf traps surface as catchable JS `RangeError` inside `ibex-vm`!
    let f_trap = vm.get_global("testNativeTrapCatchable");
    let caught = vm.call_value(f_trap, Value::UNDEFINED, &[]).unwrap();
    assert_eq!(
        caught.as_f64(),
        Some(2.0),
        "native C11 leaf traps MUST be catchable as JS RangeError inside ibex-vm!"
    );

    eprintln!(
        "E2E ibex-vm <-> ibex-seam <-> Ibex TS C11 leaf:\n  \
         exact3-pair-b (25k slab x10): native-seam={pb_nat_ms:.3}ms vs ibc={pb_ibc_ms:.3}ms ({:.1}x)\n  \
         exact3-sumtree (16k burst):   native-seam={st_nat_ms:.3}ms vs ibc={st_ibc_ms:.3}ms ({:.1}x)",
        pb_ibc_ms / pb_nat_ms.max(1e-6),
        st_ibc_ms / st_nat_ms.max(1e-6),
    );

    unsafe {
        dlclose(pb_handle);
        dlclose(st_handle);
    }
    let _ = std::fs::remove_file(&pb_dylib);
    let _ = std::fs::remove_file(&st_dylib);
}
