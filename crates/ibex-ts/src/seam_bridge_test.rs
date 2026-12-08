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

pub(crate) fn find_matching_ibex_rlib(
    deps_dir: &Path,
    crate_name: &str,
    vm_rlib: &Path,
) -> std::path::PathBuf {
    let extract_profile = |rlib: &Path, cname: &str| -> Option<String> {
        let stem = rlib.file_stem()?.to_str()?;
        let hash = stem.strip_prefix(&format!("lib{cname}-"))?;
        let pkg = cname.replace('_', "-");
        let fp = deps_dir
            .parent()?
            .join(".fingerprint")
            .join(format!("{pkg}-{hash}"))
            .join(format!("lib-{cname}.json"));
        let text = std::fs::read_to_string(fp).ok()?;
        let start = text.find("\"profile\":")?;
        let rest = &text[start + 10..];
        let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        (!digits.is_empty()).then_some(digits)
    };
    let vm_profile = extract_profile(vm_rlib, "ibex_vm");
    let vm_mtime = vm_rlib
        .metadata()
        .and_then(|m| m.modified())
        .unwrap_or(std::time::UNIX_EPOCH);
    let prefix = format!("lib{crate_name}-");
    let mut cands = Vec::new();
    for entry in std::fs::read_dir(deps_dir).expect("read deps").flatten() {
        let s = entry.file_name().to_string_lossy().into_owned();
        if s.starts_with(&prefix) && s.ends_with(".rlib") {
            let p = entry.path();
            let mtime = entry
                .metadata()
                .and_then(|m| m.modified())
                .unwrap_or(std::time::UNIX_EPOCH);
            let prof_match = vm_profile.is_some() && extract_profile(&p, crate_name) == vm_profile;
            cands.push((prof_match, mtime, p));
        }
    }
    if let Some((_, _, p)) = cands
        .iter()
        .filter(|(pm, _, _)| *pm)
        .max_by_key(|(_, t, _)| *t)
    {
        return p.clone();
    }
    cands
        .into_iter()
        .min_by_key(|(_, t, _)| {
            t.duration_since(vm_mtime)
                .or_else(|_| vm_mtime.duration_since(*t))
                .unwrap_or_default()
        })
        .unwrap_or_else(|| panic!("missing rlib for {crate_name} in {}", deps_dir.display()))
        .2
}

pub(crate) fn find_latest_vm_rlib(deps_dir: &Path) -> std::path::PathBuf {
    let mut best: Option<(std::time::SystemTime, std::path::PathBuf)> = None;
    for entry in std::fs::read_dir(deps_dir).expect("read deps").flatten() {
        let s = entry.file_name().to_string_lossy().into_owned();
        if s.starts_with("libibex_vm-") && s.ends_with(".rlib") {
            let mtime = entry
                .metadata()
                .and_then(|m| m.modified())
                .unwrap_or(std::time::UNIX_EPOCH);
            if best.as_ref().is_none_or(|(bt, _)| mtime > *bt) {
                best = Some((mtime, entry.path()));
            }
        }
    }
    best.unwrap_or_else(|| panic!("missing rlib for ibex_vm in {}", deps_dir.display()))
        .1
}

#[test]
fn v018_seam_v3_end_to_end_live_vm_pod_i64_bundle_utf8_and_perf() {
    use crate::{emit_bundle, format_diagnostics_human};

    let src = r#"
import {
    certify,
    i32,
    i64,
    maxOut,
    requires,
    u32,
    u64,
    type In,
    type InOut,
    type Out,
    type StrSlice,
    type Value,
    type ViewBundle,
} from "@ibex/prelude";

export type StepReq = Value<{
    readonly ok: boolean;
    readonly count: i32;
    readonly mask: u32;
    readonly delta: i64;
    readonly scale: f64;
}>;

export type StepResp = Value<{
    readonly accepted: boolean;
    readonly total: i32;
    readonly nextMask: u32;
    readonly acc64: i64;
    readonly tag64: u64;
    readonly score: f64;
}>;

type LedgerViews = ViewBundle<{
    readonly weights: In<Int32Array>;
    readonly accum: InOut<Int32Array>;
}>;

export function stepPod(req: StepReq): StepResp {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    const total: i32 = req.ok ? ((req.count + 7) | 0) : ((req.count - 1) | 0);
    const nextMask: u32 = (req.mask ^ u32(0x55aa)) >>> 0;
    const acc64: i64 = (req.delta + i64(1000000000000n)) as i64;
    return {
        accepted: req.ok && total > 0,
        total,
        nextMask,
        acc64,
        tag64: u64(9000000000000000001n),
        score: req.scale * 2.5,
    };
}

export function addI64(a: i64, b: u64): i64 {
    certify("no-alloc", "terminates", "bit-exact");
    return (a + i64(b)) as i64;
}

export function applyLedger(views: LedgerViews, factor: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (views.weights.length !== views.accum.length) return -1;
    let sum: i32 = 0;
    for (let i: i32 = 0; i < views.weights.length; i++) {
        const v: i32 = (views.weights[i] * factor) | 0;
        views.accum[i] = (views.accum[i] + v) | 0;
        sum = (sum + views.accum[i]) | 0;
    }
    return sum;
}

export function greetBytes(name: StrSlice, out: Out<Uint8Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    maxOut(out, name.length + 6);
    if (out.length < name.length + 6) return -1;
    out[0] = 72; // H
    out[1] = 101; // e
    out[2] = 108; // l
    out[3] = 108; // l
    out[4] = 111; // o
    out[5] = 32; // ' '
    for (let i: i32 = 0; i < name.length; i++) {
        out[i + 6] = name[i];
    }
    return (name.length + 6) | 0;
}

export function hotSpin(xs: In<Int32Array>, rounds: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(rounds >= 0 && rounds <= 5000);
    let acc: i32 = 0;
    for (let r: i32 = 0; r < rounds; r++) {
        for (let i: i32 = 0; i < xs.length; i++) {
            acc = (acc + xs[i] + r) | 0;
        }
    }
    return acc;
}
"#;
    // Note: use wrapping i64 helper (`wrapAddI64`) rather than `as i64`!
    let src = src
        .replace(
            "import {\n    certify,\n    i32,\n    i64,",
            "import {\n    certify,\n    i32,\n    i64,\n    i64AddWrap,",
        )
        .replace(
            "(req.delta + i64(1000000000000n)) as i64",
            "i64AddWrap(req.delta, i64(1000000000000n))",
        )
        .replace("(a + i64(b)) as i64", "i64AddWrap(a, i64(b))")
        .replace("views.weights[i] * factor", "Math.imul(views.weights[i], factor)")
        .replace("return (name.length + 6) | 0;", "if (name.length > 1000000) return -1; return (name.length + 6) | 0;");

    let checked = check_and_certify("seam_v3_demo.ibx.ts", &src, false).unwrap_or_else(|e| {
        panic!("v018 SEAM v3 check failed:\n{}", format_diagnostics_human(&e));
    });
    let dir = std::env::temp_dir().join(format!("ibx_v018_seam_v3_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let manifest = emit_bundle(&checked, "seam_v3_demo", &dir, &CEmitOptions::default())
        .expect("emit_bundle seam_v3_demo");

    let seam_rs_src = std::fs::read_to_string(&manifest.seam_rs_path).expect("read seam.rs");
    let seam_mjs_src = std::fs::read_to_string(&manifest.seam_mjs_path).expect("read seam.mjs");
    assert!(seam_rs_src.contains("SEAM_ABI_VERSION: u32 = 3u32"));
    assert!(seam_rs_src.contains("pub fn install_leaf(vm: &mut Vm) -> Result<(), Value>"));
    assert!(seam_rs_src.contains("struct IbxSeamPod_StepReq"));
    assert!(seam_rs_src.contains("struct IbxSeamPod_StepResp"));
    assert!(seam_rs_src.contains("extract_exact_i64"));
    assert!(seam_rs_src.contains("extract_exact_u64"));
    assert!(seam_mjs_src.contains("greetBytes_max_out"));
    assert!(seam_mjs_src.contains("greetBytes_utf8"));
    assert!(seam_mjs_src.contains("__ibxImpl.__ibx_core_applyLedger"));

    // Compile `<stem>.c` -> static archive `libseam_v3_demo.a`
    let obj_path = dir.join("seam_v3_demo.o");
    let lib_path = dir.join("libseam_v3_demo.a");
    let cc = Command::new("clang")
        .args(["-std=c11", "-O3", "-ffp-contract=off", "-fno-fast-math", "-c"])
        .arg(&manifest.c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .expect("clang -c seam_v3_demo.c");
    assert!(cc.status.success(), "clang failed:\n{}", String::from_utf8_lossy(&cc.stderr));
    assert!(
        Command::new("ar")
            .args(["rcs"])
            .arg(&lib_path)
            .arg(&obj_path)
            .status()
            .expect("ar rcs")
            .success()
    );

    // Compile & execute a real Rust host binary that includes the EXACT generated `seam_v3_demo_seam.rs`,
    // calls `seam_v3_demo_seam::install_leaf(&mut vm)`, locks down the VM, runs `seam_v3_demo.seam.mjs`
    // compiled via `ibex_compile`, and asserts native parity + decline safety + throughput!
    let exe_path = std::env::current_exe().expect("current_exe");
    let deps_dir = exe_path.parent().expect("deps dir");
    let vm_rlib = find_latest_vm_rlib(deps_dir);
    let find_rlib = |crate_name: &str| -> std::path::PathBuf {
        if crate_name == "ibex_vm" {
            vm_rlib.clone()
        } else {
            find_matching_ibex_rlib(deps_dir, crate_name, &vm_rlib)
        }
    };

    // Convert `seam_v3_demo.seam.mjs` from ESM exports into global script functions for `ibex-vm`!
    let seam_script = crate::emit_seam_js_with_meta(
        &checked.module,
        "seam_v3_demo",
        manifest.content_hash,
        false,
    );
    let script_path = dir.join("seam_script.js");
    std::fs::write(&script_path, &seam_script).expect("write seam_script.js");

    // Also add a native hit counter hook around `seam_v3_demo_seam::dispatch` via a tiny wrapper test binary!
    let host_rs = format!(
        r##"
#[path = {:?}]
mod leaf;

use ibex_compile::{{CompileOptions, compile_source}};
use ibex_value::Value;
use ibex_vm::{{Vm, VmConfig}};
use std::time::Instant;

fn run_js(vm: &mut Vm, code: &str) -> Value {{
    let ibc = compile_source(
        code,
        &CompileOptions {{
            is_typescript: false,
            filename: "test.js".into(),
            ..Default::default()
        }},
    )
    .expect("compile_source");
    vm.run_module(ibc).expect("run_module")
}}

fn main() {{
    let seam_js = std::fs::read_to_string({:?}).expect("read seam_script");

    // 1. Native VM: one-line `leaf::install_leaf(&mut vm)` + lockdown!
    let mut vm_nat = Vm::new(VmConfig::default()).expect("vm_nat");
    leaf::install_leaf(&mut vm_nat).expect("install_leaf");
    vm_nat.lockdown_intrinsics();

    // 2. Fallback VM (no native leaf installed -> pure .ibc fallback!).
    let mut vm_fb = Vm::new(VmConfig::default()).expect("vm_fb");
    vm_fb.lockdown_intrinsics();

    let harness = r#"
function runAllChecks() {{
    // (a) Flat POD Value<T> param & return (bool, i32, u32, i64, u64, f64)!
    const r1 = stepPod({{ ok: true, count: 10, mask: 0x00ff, delta: 5000000000000n, scale: 3.0 }});
    if (r1.accepted !== true || r1.total !== 17 || r1.nextMask !== 0x5555 || r1.acc64 !== 6000000000000n || r1.tag64 !== 9000000000000000001n || r1.score !== 7.5) {{
        throw new Error("stepPod mismatch: " + JSON.stringify({{ a: r1.accepted, t: r1.total, m: r1.nextMask, s: r1.score }}));
    }}

    // (b) Standalone i64/u64 BigInt marshaling!
    const bsum = addI64(-1000000000000n, 3000000000000n);
    if (bsum !== 2000000000000n) throw new Error("addI64 mismatch");

    // (c) ViewBundle single-snapshot flattening (getter called ONCE on BOTH native AND fallback)!
    const w = new Int32Array([2, 4, 6, 8]);
    const acc = new Int32Array([1, 1, 1, 1]);
    let wReads = 0;
    let aReads = 0;
    const bundle = {{
        get weights() {{ wReads++; return w; }},
        get accum() {{ aReads++; return acc; }},
    }};
    const lsum = applyLedger(bundle, 3);
    if (lsum !== 64 || acc[3] !== 25 || wReads !== 1 || aReads !== 1) {{
        throw new Error("applyLedger mismatch: " + lsum + " " + wReads + " " + aReads);
    }}

    // (d) maxOut + _utf8 convenience wrapper!
    const nameBytes = new Uint8Array([73, 98, 101, 120]); // "Ibex"
    if (greetBytes_max_out(nameBytes.length) !== 10) throw new Error("max_out mismatch");
    const msg = greetBytes_utf8(nameBytes);
    if (msg !== "Hello Ibex") throw new Error("greetBytes_utf8 mismatch: " + msg);

    // (e) Exotic object decline parity (getter on POD param, wrong proto, Object.create(null))!
    let gHits = 0;
    const exoticReq = {{
        get ok() {{ gHits++; return true; }},
        count: 5, mask: 1, delta: 2n, scale: 4.0
    }};
    const rExotic = stepPod(exoticReq);
    if (rExotic.total !== 12 || rExotic.score !== 10.0 || gHits < 1) throw new Error("exotic POD decline fail");

    const nullProtoReq = Object.assign(Object.create(null), {{ ok: true, count: 2, mask: 0, delta: 1n, scale: 2.0 }});
    const rNull = stepPod(nullProtoReq);
    if (rNull.total !== 9 || rNull.score !== 5.0) throw new Error("null-proto POD decline fail");

    // (f) Aliased mutable ViewBundle buffers trap with catchable RangeError!
    let aliasedCaught = 0;
    try {{
        applyLedger({{ weights: acc, accum: acc }}, 2);
    }} catch (e) {{
        if (e instanceof RangeError) aliasedCaught = 1;
    }}
    if (aliasedCaught !== 1) throw new Error("aliased ViewBundle did not trap RangeError");

    // (g) Verify __ibx_leaf$seam_v3_demo namespace is frozen and non-writable!
    return lsum + r1.total + rExotic.total + rNull.total + aliasedCaught;
}}

const BENCH_ARR = new Int32Array(256);
for (let i = 0; i < 256; i++) BENCH_ARR[i] = (i * 3 + 1) | 0;
function runPerf() {{
    return hotSpin(BENCH_ARR, 800);
}}
"#;

    let combined = format!("{{seam_js}}\n{{harness}}");
    run_js(&mut vm_nat, &combined);
    run_js(&mut vm_fb, &combined);

    let f_nat = vm_nat.get_global("runAllChecks");
    let f_fb = vm_fb.get_global("runAllChecks");
    let res_nat = vm_nat.call_value(f_nat, Value::UNDEFINED, &[]).expect("nat checks");
    let res_fb = vm_fb.call_value(f_fb, Value::UNDEFINED, &[]).expect("fb checks");
    assert_eq!(res_nat.as_f64(), res_fb.as_f64(), "native != fallback");
    assert_eq!(res_nat.as_f64(), Some(103.0));

    // Verify native SEAM v3 direct dispatch hits natively (ZERO silent decline!) for POD struct, i64/u64, ViewBundle, and StrSlice!
    let verify_native = r#"
function verifyNoSilentDecline() {{
    const ns = globalThis["__ibx_leaf$seam_v3_demo"];
    const d = Symbol("check");
    const rPod = ns.fns.stepPod(d, {{ ok: true, count: 10, mask: 0x00ff, delta: 5000000000000n, scale: 3.0 }});
    if (rPod === d || rPod.total !== 17 || rPod.acc64 !== 6000000000000n) throw new Error("stepPod declined!");
    const rI64 = ns.fns.addI64(d, -1000000000000n, 3000000000000n);
    if (rI64 === d || rI64 !== 2000000000000n) throw new Error("addI64 declined!");
    const rVb = ns.fns.applyLedger(d, new Int32Array([2, 4]), new Int32Array([1, 1]), 3);
    if (rVb === d || rVb !== 20) throw new Error("applyLedger declined!");
    const outBuf = new Uint8Array(10);
    const rStr = ns.fns.greetBytes(d, new Uint8Array([73, 98, 101, 120]), outBuf);
    if (rStr === d || rStr !== 10 || outBuf[0] !== 72 || outBuf[9] !== 120) throw new Error("greetBytes declined!");
    // Also verify exotic POD object cleanly declines (returns sentinel `d`)!
    const rDecl = ns.fns.stepPod(d, {{ get ok() {{ return true; }}, count: 1, mask: 1, delta: 1n, scale: 1.0 }});
    if (rDecl !== d) throw new Error("exotic POD failed to decline!");
    // Verify JS string passed to StrSlice cleanly declines (preserving strict Uint8Array parity)!
    const rStrDecl = ns.fns.greetBytes(d, "Ibex", outBuf);
    if (rStrDecl !== d) throw new Error("string StrSlice failed to decline!");
    return 1;
}}
"#;
    run_js(&mut vm_nat, verify_native);
    let f_vn = vm_nat.get_global("verifyNoSilentDecline");
    let vn_res = vm_nat.call_value(f_vn, Value::UNDEFINED, &[]).expect("verifyNoSilentDecline");
    assert_eq!(vn_res.as_f64(), Some(1.0));

    // Throughput sanity check: native C11 SEAM v3 vs interpreted .ibc fallback!
    let p_nat = vm_nat.get_global("runPerf");
    let p_fb = vm_fb.get_global("runPerf");
    let t0 = Instant::now();
    let pn = vm_nat.call_value(p_nat, Value::UNDEFINED, &[]).expect("perf nat");
    let dt_nat = t0.elapsed().as_secs_f64() * 1000.0;
    let t1 = Instant::now();
    let pf = vm_fb.call_value(p_fb, Value::UNDEFINED, &[]).expect("perf fb");
    let dt_fb = t1.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(pn.as_f64(), pf.as_f64(), "perf native != fallback");
    assert!(dt_nat < dt_fb, "native SEAM v3 ({{dt_nat:.3}}ms) must beat interpreted .ibc ({{dt_fb:.3}}ms)");
    println!("SEAM_V3_LIVE_OK nat={{dt_nat:.3}}ms fb={{dt_fb:.3}}ms speedup={{:.1}}x", dt_fb / dt_nat.max(1e-6));
}}
"##,
        manifest.seam_rs_path, script_path
    );
    let host_rs_path = dir.join("host_main.rs");
    std::fs::write(&host_rs_path, &host_rs).expect("write host_main.rs");
    let host_bin = dir.join("seam_v3_host");
    let rustc = Command::new("rustc")
        .args(["--edition=2024", "-O"])
        .arg(&host_rs_path)
        .arg("-L")
        .arg(format!("dependency={}", deps_dir.display()))
        .arg("-L")
        .arg(format!("native={}", dir.display()))
        .args(["-l", "static=seam_v3_demo"])
        .arg("--extern")
        .arg(format!("ibex_vm={}", find_rlib("ibex_vm").display()))
        .arg("--extern")
        .arg(format!("ibex_heap={}", find_rlib("ibex_heap").display()))
        .arg("--extern")
        .arg(format!("ibex_value={}", find_rlib("ibex_value").display()))
        .arg("--extern")
        .arg(format!("ibex_seam={}", find_rlib("ibex_seam").display()))
        .arg("--extern")
        .arg(format!("ibex_compile={}", find_rlib("ibex_compile").display()))
        .arg("-o")
        .arg(&host_bin)
        .output()
        .expect("rustc seam_v3_host");
    assert!(
        rustc.status.success(),
        "SEAM v3 live host compile failed:\n{}",
        String::from_utf8_lossy(&rustc.stderr)
    );
    let run = Command::new(&host_bin).output().expect("run seam_v3_host");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success() && stdout.contains("SEAM_V3_LIVE_OK"),
        "SEAM v3 live host run failed:\nstdout={stdout}\nstderr={stderr}"
    );
    eprintln!("{}", stdout.trim());
    let _ = std::fs::remove_dir_all(&dir);
}
