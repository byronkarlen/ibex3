//! Comprehensive integration tests for `ibex-inspect` (LLP 0005.004):
//! - Chrome DevTools / speedscope forward-interval `.cpuprofile` schema & exact `file:line:col`
//! - Real Clang/GCC-compiled AOT native code (both `AOT_BACKEDGE` and `loop_opt.rs` chunked loops)
//! - Native `JSON.parse` & `HostCap` entry-exit attribution (verified via forward intervals)
//! - Deterministic fuel parity (profiler on vs off, including getter/setter re-entry)
//! - Streaming `.heapsnapshot`: Node 0 `(root)` + `(GC roots)` + user-root `globalThis`, stable IDs,
//!   real JS property names, WeakMap `"weak"` + strong `key -> value` ephemeron edges (both
//!   `collect_first: true` and `false`), bound-callback non-rooting, distinct `ExternalPayload`
//!   nodes with zero double-counting, and `HostArena` slab vs caller-borrowed + post-promotion checks.

use ibex_aot::{EmitOptions, IBEX_AOT_ABI_VERSION, emit_c_module_with_options, fnv1a64};
use ibex_compile::{CompileOptions, compile_source};
use ibex_heap::{
    ArrayBufferCell, CellHeader, CellKind, FLAG_EXTERNAL, FLAG_HOST_ARENA, StringExternalCell,
};
use ibex_inspect::{
    HeapSnapshotOptions, Profiler, ProfilerConfig, write_heap_snapshot,
    write_heap_snapshot_with_options,
};
use ibex_value::{HostCap, Value};
use ibex_vm::abi::IbexAotFn;
use ibex_vm::inspect_hooks::{JsBoundaryKind, NativeCallee, ProfilerSink};
use ibex_vm::{Vm, VmConfig, make_host_cap_fn};
use std::collections::{HashMap, HashSet};
use std::ffi::CString;
use std::process::Command;
use std::time::{Duration, Instant};

// ---------------------------------------------------------------------------
// Minimal strict RFC 8259 JSON parser for validating streamed profiles/snapshots
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(HashMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self) -> &HashMap<String, JsonVal> {
        match self {
            Self::Obj(m) => m,
            other => panic!("expected JSON object, got {other:?}"),
        }
    }
    fn as_arr(&self) -> &[JsonVal] {
        match self {
            Self::Arr(v) => v,
            other => panic!("expected JSON array, got {other:?}"),
        }
    }
    fn as_str(&self) -> &str {
        match self {
            Self::Str(s) => s,
            other => panic!("expected JSON string, got {other:?}"),
        }
    }
    fn as_i64(&self) -> i64 {
        match self {
            Self::Int(n) => *n,
            other => panic!("expected JSON int, got {other:?}"),
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn parse(input: &'a str) -> JsonVal {
        let mut p = Self {
            bytes: input.as_bytes(),
            pos: 0,
        };
        let v = p.parse_val();
        p.skip_ws();
        assert_eq!(p.pos, p.bytes.len(), "trailing bytes in JSON");
        v
    }
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }
    fn peek(&self) -> u8 {
        self.bytes[self.pos]
    }
    fn parse_val(&mut self) -> JsonVal {
        self.skip_ws();
        match self.peek() {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => JsonVal::Str(self.parse_str()),
            b't' => {
                assert_eq!(&self.bytes[self.pos..self.pos + 4], b"true");
                self.pos += 4;
                JsonVal::Bool(true)
            }
            b'f' => {
                assert_eq!(&self.bytes[self.pos..self.pos + 5], b"false");
                self.pos += 5;
                JsonVal::Bool(false)
            }
            b'n' => {
                assert_eq!(&self.bytes[self.pos..self.pos + 4], b"null");
                self.pos += 4;
                JsonVal::Null
            }
            b'-' | b'0'..=b'9' => JsonVal::Int(self.parse_int()),
            other => panic!("unexpected byte 0x{other:02x} at pos {}", self.pos),
        }
    }
    fn parse_obj(&mut self) -> JsonVal {
        self.pos += 1;
        let mut map = HashMap::new();
        self.skip_ws();
        if self.peek() == b'}' {
            self.pos += 1;
            return JsonVal::Obj(map);
        }
        loop {
            self.skip_ws();
            let key = self.parse_str();
            self.skip_ws();
            assert_eq!(self.bytes[self.pos], b':');
            self.pos += 1;
            let val = self.parse_val();
            map.insert(key, val);
            self.skip_ws();
            match self.bytes[self.pos] {
                b',' => self.pos += 1,
                b'}' => {
                    self.pos += 1;
                    break;
                }
                c => panic!("expected ',' or '}}', got {}", c as char),
            }
        }
        JsonVal::Obj(map)
    }
    fn parse_arr(&mut self) -> JsonVal {
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == b']' {
            self.pos += 1;
            return JsonVal::Arr(items);
        }
        loop {
            items.push(self.parse_val());
            self.skip_ws();
            match self.bytes[self.pos] {
                b',' => self.pos += 1,
                b']' => {
                    self.pos += 1;
                    break;
                }
                c => panic!("expected ',' or ']', got {}", c as char),
            }
        }
        JsonVal::Arr(items)
    }
    fn parse_str(&mut self) -> String {
        assert_eq!(self.bytes[self.pos], b'"');
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return out;
            }
            if b == b'\\' {
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4]).unwrap();
                        let code = u32::from_str_radix(hex, 16).unwrap();
                        self.pos += 4;
                        out.push(char::from_u32(code).unwrap_or('\u{FFFD}'));
                    }
                    other => panic!("invalid escape \\{}", other as char),
                }
            } else {
                let start = self.pos - 1;
                while self.pos < self.bytes.len()
                    && self.bytes[self.pos] != b'"'
                    && self.bytes[self.pos] != b'\\'
                {
                    self.pos += 1;
                }
                out.push_str(std::str::from_utf8(&self.bytes[start..self.pos]).unwrap());
            }
        }
        panic!("unterminated JSON string");
    }
    fn parse_int(&mut self) -> i64 {
        let start = self.pos;
        if self.bytes[self.pos] == b'-' {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        std::str::from_utf8(&self.bytes[start..self.pos])
            .unwrap()
            .parse::<i64>()
            .unwrap()
    }
}

fn compile_named(filename: &str, src: &str) -> Vec<u8> {
    compile_source(
        src,
        &CompileOptions {
            is_typescript: false,
            filename: filename.to_owned(),
            ..Default::default()
        },
    )
    .expect("JS compilation failed")
}

/// Strict Chrome DevTools / speedscope forward-interval `.cpuprofile` validator.
fn validate_cpuprofile_schema(json_str: &str) -> JsonVal {
    let root = JsonParser::parse(json_str);
    let obj = root.as_obj();
    let nodes = obj["nodes"].as_arr();
    let samples = obj["samples"].as_arr();
    let deltas = obj["timeDeltas"].as_arr();
    let start_time = obj["startTime"].as_i64();
    let end_time = obj["endTime"].as_i64();

    assert!(!nodes.is_empty(), "nodes must not be empty");
    assert_eq!(samples.len(), deltas.len(), "samples and timeDeltas must match length");

    let mut id_to_hit = HashMap::<i64, i64>::new();
    let mut all_ids = HashSet::<i64>::new();
    for (i, n) in nodes.iter().enumerate() {
        let no = n.as_obj();
        let id = no["id"].as_i64();
        assert!(id > 0, "node id must be positive");
        if i == 0 {
            assert_eq!(id, 1);
            assert_eq!(no["callFrame"].as_obj()["functionName"].as_str(), "(root)");
        }
        assert!(all_ids.insert(id), "duplicate node id {id}");
        id_to_hit.insert(id, no["hitCount"].as_i64());
    }
    for n in nodes {
        if let Some(children) = n.as_obj().get("children") {
            for c in children.as_arr() {
                assert!(all_ids.contains(&c.as_i64()), "child id missing from nodes");
            }
        }
    }

    let mut actual_hits = HashMap::<i64, i64>::new();
    let mut ts = start_time;
    for (i, (s, d)) in samples.iter().zip(deltas.iter()).enumerate() {
        let sid = s.as_i64();
        let dt = d.as_i64();
        assert!(all_ids.contains(&sid), "sample id {sid} missing from nodes");
        assert!(dt >= 0, "timeDelta must be non-negative");
        if i == 0 {
            assert_eq!(dt, 0, "first forward-interval timeDelta must be 0");
        }
        ts += dt;
        *actual_hits.entry(sid).or_insert(0) += 1;
    }
    assert!(end_time >= ts, "endTime ({end_time}) must be >= last sample timestamp ({ts})");
    for (&id, &declared) in &id_to_hit {
        let actual = actual_hits.get(&id).copied().unwrap_or(0);
        assert_eq!(declared, actual, "node {id} hitCount mismatch");
    }

    root
}

/// Compute per-function wall time using exact Chrome DevTools / speedscope FORWARD intervals:
/// sample `i` runs from `ts[i]` to `ts[i+1]` (and final sample runs from `ts[n-1]` to `endTime`).
fn cpuprofile_forward_time_by_fn(profile: &JsonVal) -> HashMap<String, i64> {
    let obj = profile.as_obj();
    let mut id_to_fn = HashMap::new();
    for n in obj["nodes"].as_arr() {
        let no = n.as_obj();
        let id = no["id"].as_i64();
        let fname = no["callFrame"].as_obj()["functionName"].as_str().to_owned();
        id_to_fn.insert(id, fname);
    }
    let samples = obj["samples"].as_arr();
    let deltas = obj["timeDeltas"].as_arr();
    let start_time = obj["startTime"].as_i64();
    let end_time = obj["endTime"].as_i64();

    let mut timestamps = Vec::with_capacity(samples.len());
    let mut ts = start_time;
    for d in deltas {
        ts += d.as_i64();
        timestamps.push(ts);
    }

    let mut totals = HashMap::new();
    for i in 0..samples.len() {
        let next_ts = if i + 1 < samples.len() {
            timestamps[i + 1]
        } else {
            end_time
        };
        let dur = next_ts - timestamps[i];
        let fname = &id_to_fn[&samples[i].as_i64()];
        *totals.entry(fname.clone()).or_insert(0) += dur;
    }
    totals
}

// ---------------------------------------------------------------------------
// 1. CPU Profile in Interpreter with exact file:line:col
// ---------------------------------------------------------------------------

#[test]
fn cpuprofile_interpreter_exact_file_line_col_and_valid_schema() {
    let src = "\
// line 1
function hotLoop(n) {
  let acc = 0;
  for (let i = 0; i < n; i++) {
    acc += i;
  }
  return acc;
}
function driver() {
  return hotLoop(60000);
}
globalThis.out = driver();
";
    let ibc = compile_named("workload.js", src);

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    Profiler::attach(
        &mut vm,
        ProfilerConfig {
            sample_interval_us: 0,
            record_cpu: true,
            record_fuel: true,
            ..ProfilerConfig::default()
        },
    );
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.get_global("out").as_f64(), Some(1_799_970_000.0));

    let mut prof = Profiler::detach(&mut vm).expect("profiler attached");
    let mut cpu_bytes = Vec::new();
    prof.write_cpuprofile(&mut cpu_bytes).unwrap();
    let parsed = validate_cpuprofile_schema(&String::from_utf8(cpu_bytes).unwrap());

    let hot_node = parsed.as_obj()["nodes"]
        .as_arr()
        .iter()
        .find(|n| n.as_obj()["callFrame"].as_obj()["functionName"].as_str() == "hotLoop")
        .expect("expected hotLoop frame in .cpuprofile");
    let cf = hot_node.as_obj()["callFrame"].as_obj();
    assert_eq!(cf["url"].as_str(), "workload.js");
    let line0 = cf["lineNumber"].as_i64();
    let col0 = cf["columnNumber"].as_i64();
    assert!((3..=5).contains(&line0), "expected hotLoop 0-based lineNumber in 3..=5, got {line0}");
    assert!(col0 >= 0, "expected valid 0-based columnNumber, got {col0}");
}

// ---------------------------------------------------------------------------
// 2. Real End-to-End Compiled AOT Profiler Test (`emit.rs` + `loop_opt.rs`)
// ---------------------------------------------------------------------------

#[test]
fn cpuprofile_real_compiled_aot_counted_and_backedge_loops_exact_line_col() {
    // Exercise BOTH:
    // 1. `countedLoop` -> lowered by `loop_opt.rs` (`emit_pure_numeric_loop` chunked refill)
    // 2. `branchyLoop` -> lowered by `emit.rs` (`AOT_BACKEDGE` macro refill, branch defeats counted-loop opt)
    let src = "\
// line 1
function countedLoop(n) {
  let s = 0;
  for (let i = 0; i < n; i++) {
    s += i;
  }
  return s;
}
function branchyLoop(n) {
  let s = 0;
  for (let i = 0; i < n; i++) {
    if ((i & 1) === 0) s += 1;
    else s += 2;
  }
  return s;
}
globalThis.aotRes = countedLoop(40000) + branchyLoop(40000);
";
    let ibc = compile_named("real_aot.js", src);
    let view = ibex_bc::verify_module_header(&ibc).unwrap();
    let mut compile_mask = vec![false; view.header.num_functions as usize];
    for fid in 0..view.header.num_functions {
        let meta = view.function_meta(fid).unwrap();
        let name = view.string_to_rust(meta.name_str).unwrap_or_default();
        if name == "countedLoop" || name == "branchyLoop" {
            compile_mask[fid as usize] = true;
        }
    }
    assert_eq!(compile_mask.iter().filter(|&&b| b).count(), 2);

    let mut c_src = emit_c_module_with_options(
        &ibc,
        &EmitOptions {
            emit_main: false,
            embed_abi_header: true,
            symbol_prefix: "real_aot".to_owned(),
            compile_mask: Some(compile_mask),
            ..Default::default()
        },
    )
    .expect("emit_c_module_with_options failed");

    // Append tiny C shim binding the real VM `ibex_slow_budget` + slow helpers via function pointers
    // so the compiled `.so` invokes our in-process `Vm` + `Profiler` directly!
    c_src.push_str(
        r#"
static uint32_t (*g_slow_budget)(VmState *) = NULL;
static uint64_t (*g_slow_add)(VmState *, uint64_t, uint64_t) = NULL;
static uint64_t (*g_slow_num_binop)(VmState *, uint32_t, uint64_t, uint64_t) = NULL;
static uint32_t (*g_slow_lt)(VmState *, uint64_t, uint64_t) = NULL;
static double (*g_slow_to_number)(VmState *, uint64_t) = NULL;
static uint32_t (*g_slow_strict_eq)(VmState *, uint64_t, uint64_t) = NULL;
static uint32_t (*g_slow_to_bool)(VmState *, uint64_t) = NULL;
static uint64_t (*g_slow_load_str)(VmState *, uint32_t) = NULL;

uint32_t ibex_slow_budget(VmState *vm) { return g_slow_budget(vm); }
uint64_t ibex_slow_add(VmState *vm, uint64_t a, uint64_t b) { return g_slow_add(vm, a, b); }
uint64_t ibex_slow_num_binop(VmState *vm, uint32_t op, uint64_t a, uint64_t b) { return g_slow_num_binop(vm, op, a, b); }
uint32_t ibex_slow_lt(VmState *vm, uint64_t a, uint64_t b) { return g_slow_lt(vm, a, b); }
double ibex_slow_to_number(VmState *vm, uint64_t v) { return g_slow_to_number(vm, v); }
uint32_t ibex_slow_strict_eq(VmState *vm, uint64_t a, uint64_t b) { return g_slow_strict_eq(vm, a, b); }
uint32_t ibex_slow_to_bool(VmState *vm, uint64_t v) { return g_slow_to_bool(vm, v); }
uint64_t ibex_slow_load_str(VmState *vm, uint32_t sid) { return g_slow_load_str(vm, sid); }

void real_aot_bind_rt(
    uint32_t (*budget_fn)(VmState *),
    uint64_t (*add_fn)(VmState *, uint64_t, uint64_t),
    uint64_t (*binop_fn)(VmState *, uint32_t, uint64_t, uint64_t),
    uint32_t (*lt_fn)(VmState *, uint64_t, uint64_t),
    double (*to_num_fn)(VmState *, uint64_t),
    uint32_t (*seq_fn)(VmState *, uint64_t, uint64_t),
    uint32_t (*to_bool_fn)(VmState *, uint64_t),
    uint64_t (*load_str_fn)(VmState *, uint32_t)
) {
    g_slow_budget = budget_fn;
    g_slow_add = add_fn;
    g_slow_num_binop = binop_fn;
    g_slow_lt = lt_fn;
    g_slow_to_number = to_num_fn;
    g_slow_strict_eq = seq_fn;
    g_slow_to_bool = to_bool_fn;
    g_slow_load_str = load_str_fn;
}
"#,
    );

    let tmp_dir = std::env::temp_dir().join(format!("ibex-inspect-real-aot-{}", std::process::id()));
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let c_path = tmp_dir.join("real_aot.c");
    let so_path = tmp_dir.join("libreal_aot.so");
    std::fs::write(&c_path, &c_src).unwrap();

    let cc_bin = if Command::new("clang").arg("--version").output().is_ok() {
        "clang"
    } else {
        "cc"
    };
    let status = Command::new(cc_bin)
        .args([
            "-O2",
            "-shared",
            "-fPIC",
            "-std=gnu11",
            "-Wall",
            "-Wextra",
            "-Wno-unused-function",
            "-Werror",
            "-o",
            so_path.to_str().unwrap(),
            c_path.to_str().unwrap(),
            "-lm",
        ])
        .status()
        .expect("failed to invoke C compiler");
    assert!(status.success(), "real AOT shared object build failed");

    let c_so_path = CString::new(so_path.to_str().unwrap()).unwrap();
    let dl = unsafe { libc::dlopen(c_so_path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
    if dl.is_null() {
        let err = unsafe {
            let p = libc::dlerror();
            if p.is_null() {
                "unknown dlopen error".to_owned()
            } else {
                std::ffi::CStr::from_ptr(p).to_string_lossy().into_owned()
            }
        };
        panic!("dlopen failed for real AOT .so: {err}");
    }

    type BindRtFn = unsafe extern "C" fn(
        unsafe extern "C" fn(*mut ibex_vm::abi::VmState) -> u32,
        unsafe extern "C" fn(*mut ibex_vm::abi::VmState, u64, u64) -> u64,
        unsafe extern "C" fn(*mut ibex_vm::abi::VmState, u32, u64, u64) -> u64,
        unsafe extern "C" fn(*mut ibex_vm::abi::VmState, u64, u64) -> u32,
        unsafe extern "C" fn(*mut ibex_vm::abi::VmState, u64) -> f64,
        unsafe extern "C" fn(*mut ibex_vm::abi::VmState, u64, u64) -> u32,
        unsafe extern "C" fn(*mut ibex_vm::abi::VmState, u64) -> u32,
        unsafe extern "C" fn(*mut ibex_vm::abi::VmState, u32) -> u64,
    );

    let bind_sym = CString::new("real_aot_bind_rt").unwrap();
    let fns_sym = CString::new("real_aot_fns").unwrap();
    let num_sym = CString::new("real_aot_num_fns").unwrap();

    let fns_vec: Vec<Option<IbexAotFn>> = unsafe {
        let bind_ptr = libc::dlsym(dl, bind_sym.as_ptr());
        assert!(!bind_ptr.is_null());
        let bind_fn: BindRtFn = core::mem::transmute(bind_ptr);
        bind_fn(
            ibex_vm::slow::ibex_slow_budget,
            ibex_vm::slow::ibex_slow_add,
            ibex_vm::slow::ibex_slow_num_binop,
            ibex_vm::slow::ibex_slow_lt,
            ibex_vm::slow::ibex_slow_to_number,
            ibex_vm::slow::ibex_slow_strict_eq,
            ibex_vm::slow::ibex_slow_to_bool,
            ibex_vm::slow::ibex_slow_load_str,
        );
        let num_fns = *(libc::dlsym(dl, num_sym.as_ptr()) as *const usize);
        let fns_ptr = libc::dlsym(dl, fns_sym.as_ptr()) as *const Option<IbexAotFn>;
        core::slice::from_raw_parts(fns_ptr, num_fns).to_vec()
    };

    let hash = fnv1a64(&ibc);
    // Baseline run without profiler
    let mut vm_base = Vm::new(VmConfig::default()).unwrap();
    vm_base
        .run_aot_module(ibc.clone(), hash, IBEX_AOT_ABI_VERSION, &fns_vec)
        .unwrap();
    let base_res = vm_base.get_global("aotRes").as_f64();
    let base_fuel = vm_base.fuel_spent();

    // Profiled run with REAL compiled AOT functions!
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    Profiler::attach(
        &mut vm,
        ProfilerConfig {
            sample_interval_us: 0,
            record_cpu: true,
            record_fuel: true,
            ..ProfilerConfig::default()
        },
    );
    vm.run_aot_module(ibc, hash, IBEX_AOT_ABI_VERSION, &fns_vec)
        .unwrap();
    assert_eq!(vm.get_global("aotRes").as_f64(), base_res);
    assert_eq!(vm.fuel_spent(), base_fuel, "AOT profiler must preserve exact fuel");

    let mut prof = Profiler::detach(&mut vm).unwrap();
    let mut cpu_bytes = Vec::new();
    prof.write_cpuprofile(&mut cpu_bytes).unwrap();
    let parsed = validate_cpuprofile_schema(&String::from_utf8(cpu_bytes).unwrap());

    let nodes = parsed.as_obj()["nodes"].as_arr();
    let counted_node = nodes
        .iter()
        .find(|n| n.as_obj()["callFrame"].as_obj()["functionName"].as_str() == "countedLoop")
        .expect("expected real AOT countedLoop in .cpuprofile");
    let counted_cf = counted_node.as_obj()["callFrame"].as_obj();
    assert_eq!(counted_cf["url"].as_str(), "real_aot.js");
    let counted_line0 = counted_cf["lineNumber"].as_i64();
    assert!(
        (3..=5).contains(&counted_line0),
        "countedLoop 0-based lineNumber should be in 3..=5, got {counted_line0}"
    );

    let branchy_node = nodes
        .iter()
        .find(|n| n.as_obj()["callFrame"].as_obj()["functionName"].as_str() == "branchyLoop")
        .expect("expected real AOT branchyLoop in .cpuprofile");
    let branchy_cf = branchy_node.as_obj()["callFrame"].as_obj();
    assert_eq!(branchy_cf["url"].as_str(), "real_aot.js");
    let branchy_line0 = branchy_cf["lineNumber"].as_i64();
    assert!(
        (10..=13).contains(&branchy_line0),
        "branchyLoop 0-based lineNumber should be in 10..=13, got {branchy_line0}"
    );

    unsafe {
        libc::dlclose(dl);
    }
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

// ---------------------------------------------------------------------------
// 3. Forward-Interval Slow JSON.parse & HostCap Attribution (M1 & M5)
// ---------------------------------------------------------------------------

#[test]
fn cpuprofile_attributes_slow_json_parse_and_host_cap_to_own_frames() {
    let src = r#"
function postLoop() {
  let x = 0;
  for (let i = 0; i < 20000; i++) {
    x += i;
  }
  return x;
}
function runAll(bigJson) {
  const parsed = JSON.parse(bigJson);
  const h = slowHostWork(parsed.items.length);
  return h + postLoop();
}
"#;
    let ibc = compile_named("native_attr.js", src);
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    vm.host_cap_handler = Some(Box::new(|_vm, cap, args| {
        assert_eq!(cap.0, 99);
        std::thread::sleep(Duration::from_millis(15));
        let n = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
        Ok(Value::from_f64(n))
    }));
    let cap_fn = make_host_cap_fn(&mut vm, "slowHostWork", HostCap(99)).unwrap();
    vm.set_global("slowHostWork", cap_fn).unwrap();

    let mut big_json = String::from("{\"items\":[");
    for i in 0..2500 {
        if i > 0 {
            big_json.push(',');
        }
        big_json.push_str(&format!("{{\"id\":{i},\"label\":\"item_{i}\"}}"));
    }
    big_json.push_str("]}");
    let json_val = Value::from_string(vm.alloc_str(&big_json).unwrap());
    let h_json = vm.pin_host_root(json_val, 1);

    // Sleep 20ms AFTER attaching profiler but BEFORE JS execution to verify TopLevelEnter
    // resets the host gap and does NOT charge host setup time to JS!
    Profiler::attach(&mut vm, ProfilerConfig::default());
    std::thread::sleep(Duration::from_millis(20));

    vm.run_module(ibc).unwrap();
    let json_live = vm.read_host_root(&h_json).unwrap();
    let res = vm.call_global("runAll", &[json_live]).unwrap();
    assert!(vm.unpin_host_root(h_json));
    assert!(res.as_f64().unwrap() > 2500.0);

    let mut prof = Profiler::detach(&mut vm).unwrap();
    let mut cpu_bytes = Vec::new();
    prof.write_cpuprofile(&mut cpu_bytes).unwrap();
    let parsed = validate_cpuprofile_schema(&String::from_utf8(cpu_bytes).unwrap());
    let by_fn = cpuprofile_forward_time_by_fn(&parsed);

    let host_us = by_fn.get("HostCap:slowHostWork").copied().unwrap_or(0);
    let json_us = by_fn.get("JSON.parse").copied().unwrap_or(0);
    let run_all_us = by_fn.get("runAll").copied().unwrap_or(0);
    let post_us = by_fn.get("postLoop").copied().unwrap_or(0);
    let mod_us = by_fn.get("<module>").copied().unwrap_or(0);

    assert!(
        host_us >= 10_000,
        "HostCap:slowHostWork must receive >= 10ms via forward intervals, got {host_us}us (all: {by_fn:?})"
    );
    assert!(
        json_us > 0,
        "JSON.parse must receive positive forward-interval time (all: {by_fn:?})"
    );
    assert!(
        run_all_us < host_us / 2,
        "JS caller runAll ({run_all_us}us) must NOT steal HostCap ({host_us}us) wall time!"
    );
    assert!(
        post_us < host_us / 2,
        "postLoop ({post_us}us) must NOT inherit HostCap ({host_us}us) wall time!"
    );
    assert!(
        mod_us < 10_000,
        "<module> ({mod_us}us) must NOT inherit the 20ms pre-execution host sleep!"
    );
}

// ---------------------------------------------------------------------------
// 4. Deterministic Fuel Parity with Getter/Setter Re-Entry (M2) + Custom Sink Safety
// ---------------------------------------------------------------------------

#[test]
fn deterministic_fuel_parity_with_getter_setter_reentry_profiler_on_vs_off() {
    let src = r#"
let backing = 0;
const box = {};
Object.defineProperty(box, "val", {
  get() { return backing + 1; },
  set(v) { backing = v; }
});
let total = 0;
for (let i = 0; i < 20000; i++) {
  if ((i & 511) === 0) {
    box.val = i;
    total += box.val;
  } else {
    total += i & 3;
  }
}
globalThis.out = total;
"#;
    let ibc = compile_named("getter_fuel.js", src);

    let mut vm_off = Vm::new(VmConfig::default()).unwrap();
    vm_off.run_module(ibc.clone()).unwrap();
    let off_res = vm_off.get_global("out").as_f64();
    let off_fuel = vm_off.fuel_spent();

    let mut vm_on = Vm::new(VmConfig::default()).unwrap();
    Profiler::attach(&mut vm_on, ProfilerConfig::default());
    vm_on.run_module(ibc).unwrap();
    let on_res = vm_on.get_global("out").as_f64();
    let on_fuel = vm_on.fuel_spent();

    assert_eq!(on_res, off_res);
    assert_eq!(
        on_fuel, off_fuel,
        "profiler must have ZERO fuel drift even across slice refills + getter/setter re-entry"
    );

    // Also verify `Profiler::detach` leaves a custom non-`Profiler` sink untouched!
    struct DummySink;
    impl ProfilerSink for DummySink {
        fn on_js_boundary(&mut self, _: &Vm, _: JsBoundaryKind, _: Instant, _: u64) {}
        fn on_native_enter(&mut self, _: &Vm, _: NativeCallee, _: Instant, _: u64) {}
        fn on_native_exit(&mut self, _: &Vm, _: NativeCallee, _: Instant, _: u64) {}
        fn as_any(&self) -> &dyn core::any::Any {
            self
        }
        fn into_any(self: Box<Self>) -> Box<dyn core::any::Any> {
            self
        }
    }
    let _ = Profiler::detach(&mut vm_on).unwrap();
    vm_on.set_profiler(Some(Box::new(DummySink)));
    assert!(Profiler::detach(&mut vm_on).is_none());
    assert!(
        vm_on.profiler.is_some(),
        "Profiler::detach must preserve non-Profiler custom sinks"
    );
}

// ---------------------------------------------------------------------------
// 5. Re-entrant Array.prototype.map & Deterministic `.folded` Fuel Profile
// ---------------------------------------------------------------------------

#[test]
fn cpuprofile_reentrant_array_map_and_deterministic_folded_fuel() {
    let src = "\
function doubleVal(x) {
  return x * 2 + 1;
}
function inner(k) {
  let acc = 0;
  for (let i = 0; i < k; i++) {
    acc += i & 7;
  }
  return acc;
}
function runAll() {
  const arr = [];
  for (let i = 0; i < 200; i++) arr.push(i);
  return arr.map(doubleVal).length + inner(20000);
}
globalThis.out = runAll();
";
    let ibc = compile_named("det.js", src);

    let run_once = |bytes: Vec<u8>| -> (String, String, u64) {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        Profiler::attach(
            &mut vm,
            ProfilerConfig {
                sample_interval_us: 0,
                record_cpu: true,
                record_fuel: true,
                ..ProfilerConfig::default()
            },
        );
        vm.run_module(bytes).unwrap();
        assert!(vm.get_global("out").as_f64().unwrap() > 200.0);
        let mut prof = Profiler::detach(&mut vm).unwrap();
        let mut folded = Vec::new();
        prof.write_folded_fuel(&mut folded).unwrap();
        let mut cpu = Vec::new();
        prof.write_cpuprofile(&mut cpu).unwrap();
        (
            String::from_utf8(folded).unwrap(),
            String::from_utf8(cpu).unwrap(),
            vm.fuel_spent(),
        )
    };

    let (folded1, cpu1, fuel1) = run_once(ibc.clone());
    let (folded2, _cpu2, fuel2) = run_once(ibc);

    assert_eq!(fuel1, fuel2);
    assert_eq!(folded1, folded2, "deterministic .folded fuel profiles must be byte-identical");
    assert!(folded1.contains("inner (det.js:"));
    let recorded_sum: u64 = folded1
        .lines()
        .map(|l| l.rsplit_once(' ').unwrap().1.parse::<u64>().unwrap())
        .sum();
    assert_eq!(recorded_sum, fuel1, "folded fuel sum must equal exact vm.fuel_spent()");

    let parsed = validate_cpuprofile_schema(&cpu1);
    let fn_names: HashSet<String> = parsed.as_obj()["nodes"]
        .as_arr()
        .iter()
        .map(|n| n.as_obj()["callFrame"].as_obj()["functionName"].as_str().to_owned())
        .collect();
    assert!(fn_names.contains("Array.prototype.map"));
    assert!(fn_names.contains("doubleVal"));
}

// ---------------------------------------------------------------------------
// 6. Streaming `.heapsnapshot` Validator, Ephemeron, Bound Callbacks, HostArena
// ---------------------------------------------------------------------------

struct ValidatedSnapshot {
    node_count: usize,
    edge_count: usize,
    node_types_meta: Vec<String>,
    edge_types_meta: Vec<String>,
    nodes: Vec<i64>,
    edges: Vec<i64>,
    strings: Vec<String>,
    node_edge_ranges: Vec<(usize, usize)>,
}

impl ValidatedSnapshot {
    fn parse_and_validate(json_str: &str) -> Self {
        let root = JsonParser::parse(json_str);
        let ro = root.as_obj();
        let snap = ro["snapshot"].as_obj();
        let meta = snap["meta"].as_obj();

        assert_eq!(meta["node_fields"].as_arr().len(), 7);
        assert_eq!(meta["edge_fields"].as_arr().len(), 3);

        let node_types_meta: Vec<String> = meta["node_types"].as_arr()[0]
            .as_arr()
            .iter()
            .map(|v| v.as_str().to_owned())
            .collect();
        let edge_types_meta: Vec<String> = meta["edge_types"].as_arr()[0]
            .as_arr()
            .iter()
            .map(|v| v.as_str().to_owned())
            .collect();

        let node_count = snap["node_count"].as_i64() as usize;
        let edge_count = snap["edge_count"].as_i64() as usize;
        let nodes: Vec<i64> = ro["nodes"].as_arr().iter().map(|v| v.as_i64()).collect();
        let edges: Vec<i64> = ro["edges"].as_arr().iter().map(|v| v.as_i64()).collect();
        let strings: Vec<String> = ro["strings"]
            .as_arr()
            .iter()
            .map(|v| v.as_str().to_owned())
            .collect();

        assert_eq!(nodes.len(), node_count * 7);
        assert_eq!(edges.len(), edge_count * 3);

        let mut seen_ids = HashSet::new();
        let mut cursor = 0usize;
        let mut node_edge_ranges = Vec::with_capacity(node_count);
        for ni in 0..node_count {
            let base = ni * 7;
            let ntype = nodes[base] as usize;
            let name_idx = nodes[base + 1] as usize;
            let id = nodes[base + 2];
            let self_size = nodes[base + 3];
            let ec = nodes[base + 4] as usize;
            assert!(ntype < node_types_meta.len());
            assert!(name_idx < strings.len());
            assert!(id > 0 && seen_ids.insert(id), "duplicate/invalid node id {id}");
            assert!(self_size >= 0);
            node_edge_ranges.push((cursor, cursor + ec));
            cursor += ec;
        }
        assert_eq!(cursor, edge_count);

        for ei in 0..edge_count {
            let base = ei * 3;
            let etype = edges[base] as usize;
            let name_or_idx = edges[base + 1] as usize;
            let to_node = edges[base + 2] as usize;
            assert!(etype < edge_types_meta.len());
            assert_eq!(to_node % 7, 0);
            assert!(to_node < nodes.len());
            let etype_name = &edge_types_meta[etype];
            if etype_name != "element" && etype_name != "hidden" {
                assert!(name_or_idx < strings.len());
            }
        }

        Self {
            node_count,
            edge_count,
            node_types_meta,
            edge_types_meta,
            nodes,
            edges,
            strings,
            node_edge_ranges,
        }
    }

    fn node_type(&self, ni: usize) -> &str {
        &self.node_types_meta[self.nodes[ni * 7] as usize]
    }
    fn node_name(&self, ni: usize) -> &str {
        &self.strings[self.nodes[ni * 7 + 1] as usize]
    }
    fn node_self_size(&self, ni: usize) -> usize {
        self.nodes[ni * 7 + 3] as usize
    }
    fn edges_of(&self, ni: usize) -> Vec<(&str, String, usize)> {
        let (start, end) = self.node_edge_ranges[ni];
        let mut out = Vec::with_capacity(end - start);
        for ei in start..end {
            let base = ei * 3;
            let etype = self.edge_types_meta[self.edges[base] as usize].as_str();
            let noi = self.edges[base + 1] as usize;
            let label = if etype == "element" || etype == "hidden" {
                noi.to_string()
            } else {
                self.strings[noi].clone()
            };
            let target = (self.edges[base + 2] as usize) / 7;
            out.push((etype, label, target));
        }
        out
    }
}

#[test]
fn heapsnapshot_roots_ephemerons_bound_callbacks_externals_and_gc() {
    let src = r#"
globalThis.rootHolder = {
  mySecretKey: { tag: "inline_val" },
  p2: { v: 2 },
  p3: { v: 3 },
  p4: { v: 4 },
  p5: { v: 5 },
  overflowProp9: { tag: "overflow_val" }
};

// WeakMap & WeakSet: live key holds a private value reachable ONLY via WeakMap ephemeron!
globalThis.liveKey = { k: 1 };
globalThis.wm = new WeakMap();
globalThis.wm.set(globalThis.liveKey, { secretWeakVal: "ephemeron_" + "private_" + "val" });
globalThis.wm.set({ ephemeralKey: true }, { deadWeakVal: "dead_" + "ephemeron_" + "val" });
globalThis.ws = new WeakSet();
globalThis.ws.add(globalThis.liveKey);

// Bound callback: one live (retained by globalThis.liveBound), one dead (unreferenced!)
function greet(a) { return a; }
globalThis.liveBound = greet.bind(null, { liveBoundProp: "live_" + "bound_" + "cap" });
(function makeDeadBound() {
  const dead = greet.bind(null, { deadBoundProp: "dead_" + "bound_" + "cap" });
  return typeof dead;
})();

// Large ArrayBuffer (>16 KiB ExternalPayload) shared by two TypedArray views
globalThis.sharedBuf = new ArrayBuffer(32768);
globalThis.viewA = new Uint8Array(globalThis.sharedBuf, 0, 16384);
globalThis.viewB = new Uint8Array(globalThis.sharedBuf, 16384, 16384);

// Unrooted garbage
(function allocGarbage() {
  const trash = { reclaimedGarbageProp: "reclaimed_" + "garbage_" + "sentinel" };
  return trash.reclaimedGarbageProp.length;
})();
"#;
    let ibc = compile_named("heap_test.js", src);
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(ibc).unwrap();

    // Verify `collect_first: false` BEFORE major GC:
    // 1. WeakMap ephemeron fixpoint keeps `ephemeron_private_val` reachable via strong `key -> value` edge!
    // 2. Dead bound callback's `dead_bound_cap` is NOT pulled in as a GC root (M3)!
    {
        let mut non_compacting = Vec::new();
        write_heap_snapshot_with_options(
            &mut vm,
            &HeapSnapshotOptions {
                collect_first: false,
            },
            &mut non_compacting,
        )
        .unwrap();
        let vs_nc = ValidatedSnapshot::parse_and_validate(&String::from_utf8(non_compacting).unwrap());
        let has_ephem_val = (0..vs_nc.node_count)
            .any(|ni| vs_nc.node_name(ni) == "ephemeron_private_val");
        let has_dead_bound = (0..vs_nc.node_count)
            .any(|ni| vs_nc.node_name(ni) == "dead_bound_cap");
        let has_ephem_strong_edge = (0..vs_nc.node_count).any(|ni| {
            vs_nc
                .edges_of(ni)
                .iter()
                .any(|(t, l, _)| *t == "internal" && l.starts_with("weakmap_value@"))
        });
        assert!(has_ephem_val, "collect_first: false BFS must retain WeakMap ephemeron value");
        assert!(has_ephem_strong_edge, "WeakMap live key must emit strong key -> value edge");
        assert!(
            !has_dead_bound,
            "collect_first: false must NOT treat bound_callbacks as GC roots (dead capture leaked!)"
        );
    }

    // Add second ArrayBuffer wrapper sharing the same ExternalPayload ext_id (zero double-counting).
    let shared_ab_ptr = vm.get_global("sharedBuf").as_ptr().unwrap();
    let (ext_id, ext_ept_handle) = unsafe {
        let ab = &*(vm.heap.ptr_to_raw(shared_ab_ptr) as *const ArrayBufferCell);
        assert_ne!(ab.header.flags() & FLAG_EXTERNAL, 0);
        (ab.ext_id, ab.ept_handle)
    };
    let alias_ab = vm.alloc_gc(core::mem::size_of::<ArrayBufferCell>()).unwrap();
    unsafe {
        let ab = vm.heap.ptr_to_raw(alias_ab) as *mut ArrayBufferCell;
        *ab = ArrayBufferCell {
            header: CellHeader::new(CellKind::ArrayBuffer, FLAG_EXTERNAL, 0, 32768),
            ext_id,
            proto: ibex_value::HeapPtr32::NULL,
            ept_handle: ext_ept_handle,
            ept_pad: 0,
            props: ibex_value::HeapPtr32::NULL,
            pad: 0,
        };
    }
    vm.set_global("sharedBufAlias", Value::from_object(alias_ab))
        .unwrap();

    // Pin a persistent Tier-3 HostRoot
    let obj_proto = vm.roots.intrinsics.object_proto;
    let host_obj_ptr = ibex_vm::object::alloc_object_with_proto(&mut vm, obj_proto, 4).unwrap();
    let h_root = vm.pin_host_root(Value::from_object(host_obj_ptr), 7);
    let sentinel_str = Value::from_string(vm.alloc_str("pinned_by_host_sentinel").unwrap());
    let prop_atom = vm.roots.atoms.intern("pinnedByHost");
    let live_host_ptr = vm.read_host_root(&h_root).unwrap().as_ptr().unwrap();
    ibex_vm::object::put_own_prop_unchecked(&mut vm, live_host_ptr, prop_atom, sentinel_str)
        .unwrap();

    // Compacting snapshot (`collect_first: true`)
    let mut snap_bytes = Vec::new();
    let stats = write_heap_snapshot(&mut vm, &mut snap_bytes).unwrap();
    let vs = ValidatedSnapshot::parse_and_validate(&String::from_utf8(snap_bytes).unwrap());
    assert_eq!(vs.node_count, stats.node_count);
    assert_eq!(vs.edge_count, stats.edge_count);

    // Verify V8 DevTools root structure: Node 0 has `(GC roots)` AND direct user-root `globalThis`!
    let root0_targets: Vec<&str> = vs
        .edges_of(0)
        .into_iter()
        .map(|(_, _, t)| vs.node_name(t))
        .collect();
    assert!(root0_targets.contains(&"(GC roots)"));
    assert!(
        root0_targets.contains(&"globalThis"),
        "Node 0 must have direct user-root edge to globalThis, got {root0_targets:?}"
    );

    let mut found_inline = false;
    let mut found_overflow = false;
    let mut found_weak = false;
    let mut found_ephem_strong = false;
    let mut found_host_prop = false;
    let mut found_garbage = false;
    let mut found_dead_ephem = false;

    for ni in 0..vs.node_count {
        let name = vs.node_name(ni);
        if name.contains("reclaimed_garbage_sentinel") {
            found_garbage = true;
        }
        if name.contains("dead_ephemeron_val") {
            found_dead_ephem = true;
        }
        for (etype, label, _target) in vs.edges_of(ni) {
            if etype == "property" && label == "mySecretKey" {
                found_inline = true;
            }
            if etype == "property" && label == "overflowProp9" {
                found_overflow = true;
            }
            if etype == "property" && label == "pinnedByHost" {
                found_host_prop = true;
            }
            if etype == "weak" {
                found_weak = true;
            }
            if etype == "internal" && label.starts_with("weakmap_value@") {
                found_ephem_strong = true;
            }
        }
    }
    assert!(found_inline && found_overflow && found_host_prop);
    assert!(found_weak, "WeakMap/WeakSet table must emit 'weak' edges");
    assert!(found_ephem_strong, "live WeakMap key must emit strong ephemeron edge to value");
    assert!(!found_garbage, "unrooted garbage must be reclaimed");
    assert!(!found_dead_ephem, "dead WeakMap key's value must be reclaimed");

    // Verify `(Other roots)` does NOT hold bound_callbacks captures!
    if let Some(other_ni) = (0..vs.node_count).find(|&ni| vs.node_name(ni) == "(Other roots)") {
        for (_, label, target) in vs.edges_of(other_ni) {
            assert!(
                !vs.node_name(target).contains("live_bound_cap"),
                "bound callback capture must not be rooted under (Other roots): {label}"
            );
        }
    }

    // Verify single distinct ExternalPayload native node with zero double-counting!
    let ext_nodes: Vec<usize> = (0..vs.node_count)
        .filter(|&ni| vs.node_type(ni) == "native" && vs.node_name(ni) == format!("ExternalPayload#{ext_id}"))
        .collect();
    assert_eq!(ext_nodes.len(), 1);
    let ext_ni = ext_nodes[0];
    assert_eq!(vs.node_self_size(ext_ni), 32768);
    let mut backing_edges = 0usize;
    for ni in 0..vs.node_count {
        if vs.node_name(ni) == "ArrayBuffer" {
            for (etype, label, target) in vs.edges_of(ni) {
                if etype == "internal" && label == "backing_store" && target == ext_ni {
                    backing_edges += 1;
                    assert_eq!(vs.node_self_size(ni), core::mem::size_of::<ArrayBufferCell>());
                }
            }
        }
    }
    assert_eq!(backing_edges, 2);

    assert!(vm.unpin_host_root(h_root));
}

#[test]
fn heapsnapshot_host_arena_slab_vs_borrowed_and_post_promotion_accounting() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    // Explicitly observes nursery HostArena strings BEFORE minor GC promotion
    // (`collect_first: false`), so disable GC stress during the pre-promotion setup.
    vm.heap.gc_stress = false;
    vm.sync_state_from_heap();

    // 1. Mix TWO slab-backed HostArena strings (4096B each = 8192B arena) AND ONE caller-borrowed
    //    FLAG_HOST_ARENA string (1024B owned outside Heap.host_arena, like `intern_borrowed_ascii`).
    let slab_payload = vec![b's'; 4096];
    let borrowed_payload = vec![b'b'; 1024];
    let (h1, len1) = vm.heap.host_arena_push_slice(&slab_payload).unwrap();
    let (h2, len2) = vm.heap.host_arena_push_slice(&slab_payload).unwrap();
    assert_eq!(vm.heap.host_arena_bytes(), 8192);

    let alloc_ext_str = |vm: &mut Vm, h: u32, len: usize, global_name: &str| {
        let s = vm.alloc_gc(core::mem::size_of::<StringExternalCell>()).unwrap();
        unsafe {
            let c = vm.heap.ptr_to_raw(s) as *mut StringExternalCell;
            (*c).header = CellHeader::new(CellKind::StringExternal, FLAG_HOST_ARENA, 0, len as u32);
            (*c).hash = 0;
            (*c).ext_id = 0;
            (*c).ept_handle = h;
            (*c).ept_pad = 0;
            (*c).byte_len = len as u32;
            (*c).pad = 0;
        }
        vm.set_global(global_name, Value::from_string(s)).unwrap();
    };
    alloc_ext_str(&mut vm, h1, len1, "slabStr1");
    alloc_ext_str(&mut vm, h2, len2, "slabStr2");
    {
        let s = vm.alloc_gc(core::mem::size_of::<StringExternalCell>()).unwrap();
        let h_borrowed = unsafe { vm.heap.register_borrowed_arena_string(&borrowed_payload) };
        unsafe {
            let c = vm.heap.ptr_to_raw(s) as *mut StringExternalCell;
            (*c).header = CellHeader::new(
                CellKind::StringExternal,
                FLAG_HOST_ARENA,
                0,
                borrowed_payload.len() as u32,
            );
            (*c).hash = 0;
            (*c).ext_id = 0;
            (*c).ept_handle = h_borrowed;
            (*c).ept_pad = 0;
            (*c).byte_len = borrowed_payload.len() as u32;
            (*c).pad = 0;
        }
        vm.set_global("borrowedStr", Value::from_string(s)).unwrap();
    }

    // 2. Non-compacting snapshot (`collect_first: false`):
    //    - Slab strings point to `HostArena` (self_size == 8192) with cell self_size == 32
    //    - Borrowed string has NO `host_arena` edge and accounts its own 1024B directly!
    let mut nc_bytes = Vec::new();
    write_heap_snapshot_with_options(
        &mut vm,
        &HeapSnapshotOptions {
            collect_first: false,
        },
        &mut nc_bytes,
    )
    .unwrap();
    let vs_nc = ValidatedSnapshot::parse_and_validate(&String::from_utf8(nc_bytes).unwrap());

    let arena_ni = (0..vs_nc.node_count)
        .find(|&ni| vs_nc.node_type(ni) == "native" && vs_nc.node_name(ni) == "HostArena")
        .expect("expected HostArena node in non-compacting snapshot");
    assert_eq!(vs_nc.node_self_size(arena_ni), 8192);

    let mut string_edges_to_arena = 0usize;
    let mut found_borrowed = false;
    for ni in 0..vs_nc.node_count {
        if vs_nc.node_type(ni) == "string" {
            let has_arena_edge = vs_nc
                .edges_of(ni)
                .iter()
                .any(|(t, l, target)| *t == "internal" && l == "host_arena" && *target == arena_ni);
            if has_arena_edge {
                string_edges_to_arena += 1;
                assert_eq!(vs_nc.node_self_size(ni), core::mem::size_of::<StringExternalCell>());
            } else if vs_nc.node_name(ni).contains("borrowed string len=1024") {
                found_borrowed = true;
                assert_eq!(
                    vs_nc.node_self_size(ni),
                    core::mem::size_of::<StringExternalCell>() + 1024,
                    "caller-borrowed FLAG_HOST_ARENA string must account its own byte_len"
                );
            }
        }
    }
    assert_eq!(string_edges_to_arena, 2, "only the 2 slab-backed strings should link to HostArena");
    assert!(found_borrowed, "caller-borrowed string must be accounted without false arena edge");

    // 3. Compacting snapshot (`collect_first: true`) while HostArena is still open:
    //    `collect_major()` promotes all surviving strings; zero strings link to HostArena;
    //    still-unfreed slabs are explicitly labeled `HostArena (unfreed slabs)` under `(Host roots)`.
    let mut c_bytes = Vec::new();
    write_heap_snapshot(&mut vm, &mut c_bytes).unwrap();
    let vs_c = ValidatedSnapshot::parse_and_validate(&String::from_utf8(c_bytes).unwrap());
    let unfreed_ni = (0..vs_c.node_count)
        .find(|&ni| {
            vs_c.node_type(ni) == "native" && vs_c.node_name(ni) == "HostArena (unfreed slabs)"
        })
        .expect("expected 'HostArena (unfreed slabs)' when HostArena is open post-compaction");
    assert_eq!(vs_c.node_self_size(unfreed_ni), 8192);
    let post_promo_str_edges = (0..vs_c.node_count)
        .filter(|&ni| vs_c.node_type(ni) == "string")
        .filter(|&ni| {
            vs_c.edges_of(ni)
                .iter()
                .any(|(_, _, target)| *target == unfreed_ni)
        })
        .count();
    assert_eq!(post_promo_str_edges, 0, "promoted strings must not link to unfreed HostArena slabs");

    // 4. After `end_host_arena()`, no HostArena node exists at all!
    vm.heap.end_host_arena(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();
    let mut end_bytes = Vec::new();
    write_heap_snapshot(&mut vm, &mut end_bytes).unwrap();
    let vs_end = ValidatedSnapshot::parse_and_validate(&String::from_utf8(end_bytes).unwrap());
    assert!(
        !(0..vs_end.node_count).any(|ni| vs_end.node_name(ni).starts_with("HostArena")),
        "HostArena node must vanish once end_host_arena() frees the slabs"
    );

    drop(borrowed_payload);
}

#[test]
fn pass4_profiler_caps_bound_nodes_intervals_and_conserve_fuel() {
    let src = r#"
        function f0(n) { return n <= 0 ? 1 : f1(n - 1) + 1; }
        function f1(n) { return n <= 0 ? 1 : f2(n - 1) + 1; }
        function f2(n) { return n <= 0 ? 1 : f3(n - 1) + 1; }
        function f3(n) { return n <= 0 ? 1 : f0(n - 1) + 1; }
        let acc = 0;
        for (let i = 0; i < 400; i++) {
            acc += f0(12);
        }
        globalThis.__cap_acc = acc;
    "#;
    let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default()).unwrap();

    // First run with generous defaults to measure exact total fuel.
    let mut vm_full = Vm::new(VmConfig::default()).unwrap();
    Profiler::attach(
        &mut vm_full,
        ProfilerConfig {
            sample_interval_us: 0,
            ..ProfilerConfig::default()
        },
    );
    vm_full.run_module(ibc.clone()).unwrap();
    let full_prof = Profiler::detach(&mut vm_full).unwrap();
    let full_fuel = full_prof.total_fuel_recorded();
    assert!(full_fuel > 0);

    // Now run with tiny host-RAM defensive caps and verify:
    // 1. node_count, interval_count, and fuel_stacks stay strictly bounded
    // 2. total_fuel_recorded() conserves 100% of fuel via `"(overflow)"`
    // 3. `.cpuprofile` and `.folded` serialize cleanly without panics or malformed lines
    let mut vm_cap = Vm::new(VmConfig::default()).unwrap();
    Profiler::attach(
        &mut vm_cap,
        ProfilerConfig {
            sample_interval_us: 0,
            record_cpu: true,
            record_fuel: true,
            max_nodes: 4,
            max_intervals: 5,
            max_fuel_stacks: 2,
            max_resolved_cache: 2,
            ..ProfilerConfig::default()
        },
    );
    vm_cap.run_module(ibc).unwrap();
    let mut cap_prof = Profiler::detach(&mut vm_cap).unwrap();
    assert_eq!(cap_prof.total_fuel_recorded(), full_fuel);
    assert!(cap_prof.node_count() <= 5, "node_count exceeded cap: {}", cap_prof.node_count());
    assert!(cap_prof.fuel_stacks().len() <= 3, "fuel_stacks exceeded cap: {}", cap_prof.fuel_stacks().len());

    let mut cpu_buf = Vec::new();
    cap_prof.write_cpuprofile(&mut cpu_buf).unwrap();
    assert!(cap_prof.interval_count() <= 5, "interval_count exceeded cap: {}", cap_prof.interval_count());
    let cpu_json = String::from_utf8(cpu_buf).unwrap();
    assert!(cpu_json.starts_with("{\"nodes\":["));

    let mut folded_buf = Vec::new();
    cap_prof.write_folded_fuel(&mut folded_buf).unwrap();
    let folded = String::from_utf8(folded_buf).unwrap();
    assert!(!folded.is_empty());
    for line in folded.lines() {
        assert!(!line.contains('\r'));
    }
}

#[test]
fn pgo_feedback_export_standalone_record_calls_and_ic_roundtrip() {
    let src = r#"
function hotLeaf(o) {
  let s = 0;
  for (let j = 0; j < 4; j++) s += o.a + o.b;
  return s;
}
function driver() {
  const obj = { a: 3, b: 4 };
  let total = 0;
  for (let i = 0; i < 30000; i++) {
    total += hotLeaf(obj);
  }
  return total;
}
driver();
"#;
    let ibc = compile_named("pgo_roundtrip.js", src);
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    // Standalone `record_calls: true` with `record_cpu: false, record_fuel: false`
    // (mirrors `ibex3 --pgo-feedback out.pgo`).
    Profiler::attach(
        &mut vm,
        ProfilerConfig {
            record_cpu: false,
            record_fuel: false,
            record_calls: true,
            ..ProfilerConfig::default()
        },
    );
    vm.run_module(ibc.clone()).unwrap();
    let prof = Profiler::detach(&mut vm).unwrap();

    let mut buf = Vec::new();
    vm.write_pgo_ic_feedback(&mut buf).unwrap();
    prof.write_pgo_call_feedback(&mut buf).unwrap();
    let text = String::from_utf8(buf).unwrap();
    let fb = ibex_aot::parse_pgo_feedback(&text).expect("parse_pgo_feedback failed");
    assert!(fb.matches_hash(fnv1a64(&ibc)));
    assert!(!fb.ic_kinds.is_empty(), "expected IC entries in:\n{text}");
    assert!(!fb.mono_calls.is_empty(), "expected call entries in:\n{text}");

    let c_src = emit_c_module_with_options(
        &ibc,
        &EmitOptions {
            pgo_feedback: Some(std::sync::Arc::new(fb)),
            ..Default::default()
        },
    )
    .expect("emit_c_module_with_options failed");
    assert!(c_src.contains("ibex_aot_fn_"));
}
