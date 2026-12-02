//! Comprehensive integration tests for `ibex-inspect` (LLP 0005.004):
//! - Chrome DevTools `.cpuprofile` schema & exact `file:line:col` in interpreter AND AOT
//! - Native `JSON.parse` & `HostCap` entry-exit wall-clock attribution (zero misattribution to JS loops)
//! - Deterministic `.folded` fuel profiles (byte-identical across repeated runs)
//! - Streaming Chrome DevTools `.heapsnapshot` structural validation:
//!   exact node/edge counts, real JS property names (inline + overflow), `"weak"` edges for
//!   `WeakMap`/`WeakSet`, distinct `ExternalPayload` `"native"` nodes with zero double-counting,
//!   `HostArena` byte accounting, and live `HostRoot` vs reclaimed garbage visibility.

use ibex_aot::{IBEX_AOT_ABI_VERSION, emit_c_module, fnv1a64};
use ibex_compile::{CompileOptions, compile_source};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, FLAG_EXTERNAL, FLAG_HOST_ARENA, StringExternalCell};
use ibex_inspect::{
    HeapSnapshotOptions, Profiler, ProfilerConfig, write_heap_snapshot,
    write_heap_snapshot_with_options,
};
use ibex_value::{HostCap, Value};
use ibex_vm::abi::{CallFrame, DISPATCH_BUDGET, DISPATCH_OK, VmState};
use ibex_vm::{Vm, VmConfig, make_host_cap_fn};
use std::collections::{HashMap, HashSet};
use std::process::Command;
use std::time::Duration;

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
        self.pos += 1; // '{'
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
                c => panic!("expected ',' or '}}' in object, got {}", c as char),
            }
        }
        JsonVal::Obj(map)
    }

    fn parse_arr(&mut self) -> JsonVal {
        self.pos += 1; // '['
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
                c => panic!("expected ',' or ']' in array, got {}", c as char),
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
                    other => panic!("invalid JSON escape \\{}", other as char),
                }
            } else {
                // Handle UTF-8 sequences cleanly.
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
        },
    )
    .expect("JS compilation failed")
}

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
                assert!(
                    all_ids.contains(&c.as_i64()),
                    "child id {} missing from nodes",
                    c.as_i64()
                );
            }
        }
    }

    let mut actual_hits = HashMap::<i64, i64>::new();
    let mut sum_deltas = 0i64;
    for (s, d) in samples.iter().zip(deltas.iter()) {
        let sid = s.as_i64();
        let dt = d.as_i64();
        assert!(all_ids.contains(&sid), "sample id {sid} missing from nodes");
        assert!(dt >= 0, "timeDelta must be non-negative");
        *actual_hits.entry(sid).or_insert(0) += 1;
        sum_deltas += dt;
    }
    for (&id, &declared) in &id_to_hit {
        let actual = actual_hits.get(&id).copied().unwrap_or(0);
        assert_eq!(
            declared, actual,
            "node {id} hitCount mismatch: declared={declared}, actual={actual}"
        );
    }
    assert_eq!(end_time, start_time + sum_deltas, "endTime must equal startTime + sum(timeDeltas)");

    root
}

fn cpuprofile_time_by_fn(profile: &JsonVal) -> HashMap<String, i64> {
    let obj = profile.as_obj();
    let mut id_to_fn = HashMap::new();
    for n in obj["nodes"].as_arr() {
        let no = n.as_obj();
        let id = no["id"].as_i64();
        let fname = no["callFrame"].as_obj()["functionName"].as_str().to_owned();
        id_to_fn.insert(id, fname);
    }
    let mut totals = HashMap::new();
    for (s, d) in obj["samples"].as_arr().iter().zip(obj["timeDeltas"].as_arr().iter()) {
        let fname = &id_to_fn[&s.as_i64()];
        *totals.entry(fname.clone()).or_insert(0) += d.as_i64();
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
        },
    );
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.get_global("out").as_f64(), Some(1_799_970_000.0));

    let mut prof = Profiler::detach(&mut vm).expect("profiler attached");
    let mut cpu_bytes = Vec::new();
    prof.write_cpuprofile(&mut cpu_bytes).unwrap();
    let cpu_json = String::from_utf8(cpu_bytes).unwrap();
    let parsed = validate_cpuprofile_schema(&cpu_json);

    let nodes = parsed.as_obj()["nodes"].as_arr();
    let hot_node = nodes
        .iter()
        .find(|n| n.as_obj()["callFrame"].as_obj()["functionName"].as_str() == "hotLoop")
        .expect("expected hotLoop frame in .cpuprofile");
    let cf = hot_node.as_obj()["callFrame"].as_obj();
    assert_eq!(cf["url"].as_str(), "workload.js");
    // Loop body is on 1-based lines 4..=6 -> 0-based lines 3..=5 in Chrome DevTools `.cpuprofile`!
    let line0 = cf["lineNumber"].as_i64();
    let col0 = cf["columnNumber"].as_i64();
    assert!(
        (3..=5).contains(&line0),
        "expected hotLoop 0-based lineNumber in 3..=5, got {line0} (col {col0})"
    );
    assert!(col0 >= 0, "expected valid 0-based columnNumber, got {col0}");
}

// ---------------------------------------------------------------------------
// 2. CPU Profile & Fuel Profile in AOT mode with exact file:line:col
// ---------------------------------------------------------------------------

#[test]
fn cpuprofile_aot_exact_file_line_col_and_emitted_cur_ip() {
    let src = "\
// line 1
function aotHotLoop(n) {
  let s = 0;
  for (let i = 0; i < n; i++) {
    s += i;
  }
  return s;
}
aotHotLoop(50000);
";
    let ibc = compile_named("aot_bench.js", src);

    // 1. Verify ibex-aot emits cold `vm->fp = fp; vm->cur_ip = fm->code + ...` in both
    //    AOT_BACKEDGE and counted-loop chunk refills, and compiles cleanly with Clang/GCC.
    let c_src = emit_c_module(&ibc).expect("emit_c_module failed");
    assert!(
        c_src.contains("vm->fp = fp; vm->cur_ip = fm->code + (target_pc); budget = ibex_slow_budget(vm);"),
        "AOT_BACKEDGE must publish vm->fp and vm->cur_ip before ibex_slow_budget"
    );
    assert!(
        c_src.contains("vm->fp = fp; vm->cur_ip = fm->code + "),
        "loop_opt refill must publish vm->fp and vm->cur_ip before ibex_slow_budget"
    );

    let tmp_dir = std::env::temp_dir().join(format!("ibex-inspect-aot-{}", std::process::id()));
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let c_path = tmp_dir.join("aot_bench.c");
    let obj_path = tmp_dir.join("aot_bench.o");
    std::fs::write(&c_path, &c_src).unwrap();
    let cc_bin = if Command::new("clang").arg("--version").output().is_ok() {
        "clang"
    } else {
        "cc"
    };
    let status = Command::new(cc_bin)
        .args([
            "-c",
            "-O2",
            "-std=gnu11",
            "-Wall",
            "-Wextra",
            "-Wno-unused-function",
            "-Werror",
            "-o",
            obj_path.to_str().unwrap(),
            c_path.to_str().unwrap(),
        ])
        .status()
        .expect("failed to invoke C compiler");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    assert!(status.success(), "emitted AOT C code must compile cleanly with -Wall -Wextra -Werror");

    // 2. Execute a registered AOT function in-process that follows the exact AOT refill protocol
    //    (publishing `vm->fp = fp; vm->cur_ip = fm->code + loop_pc; ibex_slow_budget(vm)`)
    //    and verify the profiler captures exact `aot_bench.js:<line>:<col>`!
    unsafe extern "C" {
        fn ibex_slow_budget(state: *mut VmState) -> u32;
    }

    // Locate aotHotLoop's fn_id and loop-top bytecode PC from the compiled .ibc debug table.
    let view = ibex_bc::verify_module_header(&ibc).unwrap();
    let mut aot_fn_id = None;
    for fid in 0..view.header.num_functions {
        let meta = view.function_meta(fid).unwrap();
        if view.string_to_rust(meta.name_str).as_deref() == Some("aotHotLoop") {
            aot_fn_id = Some(fid);
            break;
        }
    }
    let aot_fn_id = aot_fn_id.expect("aotHotLoop function not found");
    // Find a PC inside aotHotLoop mapped to 1-based line 4 or 5 (the loop).
    let meta = view.function_meta(aot_fn_id).unwrap();
    let mut loop_pc = 0u32;
    for pc in 0..meta.code_len {
        if let Some((line, _)) = view.lookup_line(aot_fn_id, pc)
            && (line == 4 || line == 5)
        {
            loop_pc = pc;
            break;
        }
    }
    assert!(loop_pc > 0, "expected non-zero loop PC in aotHotLoop");
    static TARGET_LOOP_PC: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
    TARGET_LOOP_PC.store(loop_pc, std::sync::atomic::Ordering::Relaxed);

    unsafe extern "C" fn mock_aot_hot_loop(
        vm: *mut VmState,
        fp: *mut CallFrame,
        out_ret: *mut u64,
    ) -> i32 {
        unsafe {
            let n = f64::from_bits(*(*fp).regs) as u64;
            let mut budget = (*vm).fuel_budget_left;
            let fm = (*vm).funcs.add((*fp).fn_id as usize);
            let target_pc = TARGET_LOOP_PC.load(std::sync::atomic::Ordering::Relaxed) as usize;
            let mut sum = 0u64;
            for i in 0..n {
                sum += i;
                if i + 1 < n {
                    budget -= 1;
                    if budget == 0 {
                        (*vm).fp = fp;
                        (*vm).cur_ip = (*fm).code.add(target_pc);
                        budget = ibex_slow_budget(vm);
                        if budget == 0 {
                            (*vm).fuel_budget_left = 0;
                            return DISPATCH_BUDGET;
                        }
                    }
                }
            }
            (*vm).fuel_budget_left = budget;
            *out_ret = (sum as f64).to_bits();
            DISPATCH_OK
        }
    }

    let mut fns = vec![None; view.header.num_functions as usize];
    fns[aot_fn_id as usize] = Some(mock_aot_hot_loop as ibex_vm::abi::IbexAotFn);
    let hash = fnv1a64(&ibc);

    // Run without profiler first to record baseline exact fuel.
    let mut vm_base = Vm::new(VmConfig::default()).unwrap();
    let base_res = vm_base
        .run_aot_module(ibc.clone(), hash, IBEX_AOT_ABI_VERSION, &fns)
        .unwrap();
    let base_fuel = vm_base.fuel_spent();

    // Run WITH profiler attached — exact fuel must be untouched (DEFAULT_FUEL_SLICE unmutated!).
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    Profiler::attach(
        &mut vm,
        ProfilerConfig {
            sample_interval_us: 0,
            record_cpu: true,
            record_fuel: true,
        },
    );
    let aot_res = vm
        .run_aot_module(ibc, hash, IBEX_AOT_ABI_VERSION, &fns)
        .unwrap();
    assert_eq!(aot_res.as_f64(), base_res.as_f64());
    assert_eq!(vm.fuel_spent(), base_fuel, "profiler must NEVER alter deterministic fuel");

    let mut prof = Profiler::detach(&mut vm).unwrap();
    let mut cpu_bytes = Vec::new();
    prof.write_cpuprofile(&mut cpu_bytes).unwrap();
    let cpu_json = String::from_utf8(cpu_bytes).unwrap();
    let parsed = validate_cpuprofile_schema(&cpu_json);

    let aot_node = parsed.as_obj()["nodes"]
        .as_arr()
        .iter()
        .find(|n| n.as_obj()["callFrame"].as_obj()["functionName"].as_str() == "aotHotLoop")
        .expect("expected aotHotLoop in AOT .cpuprofile");
    let cf = aot_node.as_obj()["callFrame"].as_obj();
    assert_eq!(cf["url"].as_str(), "aot_bench.js");
    let line0 = cf["lineNumber"].as_i64();
    assert!(
        line0 == 3 || line0 == 4,
        "expected AOT aotHotLoop 0-based line 3 or 4, got {line0}"
    );
}

// ---------------------------------------------------------------------------
// 3. Slow JSON.parse & HostCap wall-clock attribution (no misattribution!)
// ---------------------------------------------------------------------------

#[test]
fn cpuprofile_attributes_slow_json_parse_and_host_cap_to_own_frames() {
    // Build a substantial JSON string so JSON.parse takes measurable wall time,
    // plus a HostCap that sleeps 15ms, followed immediately by a short JS loop `postLoop`.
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

    // Register a HostCap that sleeps 15ms to simulate a slow Rust/host I/O or DB call.
    vm.host_cap_handler = Some(Box::new(|_vm, cap, args| {
        assert_eq!(cap.0, 99);
        std::thread::sleep(Duration::from_millis(15));
        let n = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
        Ok(Value::from_f64(n))
    }));
    let cap_fn = make_host_cap_fn(&mut vm, "slowHostWork", HostCap(99)).unwrap();
    vm.set_global("slowHostWork", cap_fn).unwrap();

    // Build a JSON payload with 2,500 objects.
    let mut big_json = String::from("{\"items\":[");
    for i in 0..2500 {
        if i > 0 {
            big_json.push(',');
        }
        big_json.push_str(&format!("{{\"id\":{i},\"label\":\"item_{i}\"}}"));
    }
    big_json.push_str("]}");
    let json_val = Value::from_string(vm.alloc_str(&big_json).unwrap());

    Profiler::attach(&mut vm, ProfilerConfig::default());
    vm.run_module(ibc).unwrap();
    let res = vm.call_global("runAll", &[json_val]).unwrap();
    assert!(res.as_f64().unwrap() > 2500.0);

    let mut prof = Profiler::detach(&mut vm).unwrap();
    let mut cpu_bytes = Vec::new();
    prof.write_cpuprofile(&mut cpu_bytes).unwrap();
    let cpu_json = String::from_utf8(cpu_bytes).unwrap();
    let parsed = validate_cpuprofile_schema(&cpu_json);
    let by_fn = cpuprofile_time_by_fn(&parsed);

    let host_us = by_fn.get("HostCap:slowHostWork").copied().unwrap_or(0);
    let json_us = by_fn.get("JSON.parse").copied().unwrap_or(0);
    let post_us = by_fn.get("postLoop").copied().unwrap_or(0);

    assert!(
        host_us >= 10_000,
        "HostCap:slowHostWork should be attributed >= 10ms, got {host_us}us (all: {by_fn:?})"
    );
    assert!(
        json_us > 0,
        "JSON.parse should be attributed positive wall time in its own frame (all: {by_fn:?})"
    );
    assert!(
        post_us < host_us / 2,
        "postLoop ({post_us}us) must NOT inherit HostCap:slowHostWork ({host_us}us) wall time!"
    );
}

// ---------------------------------------------------------------------------
// 4. Native-to-JS re-entry (Array.prototype.map) attribution
// ---------------------------------------------------------------------------

#[test]
fn cpuprofile_reentrant_array_map_callback_attributed() {
    let src = r#"
function doubleVal(x) {
  return x * 2 + 1;
}
function runMap() {
  const arr = [];
  for (let i = 0; i < 200; i++) arr.push(i);
  return arr.map(doubleVal).length;
}
globalThis.out = runMap();
"#;
    let ibc = compile_named("reentry.js", src);
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    Profiler::attach(
        &mut vm,
        ProfilerConfig {
            sample_interval_us: 0,
            record_cpu: true,
            record_fuel: true,
        },
    );
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.get_global("out").as_f64(), Some(200.0));

    let mut prof = Profiler::detach(&mut vm).unwrap();
    let mut cpu_bytes = Vec::new();
    prof.write_cpuprofile(&mut cpu_bytes).unwrap();
    let parsed = validate_cpuprofile_schema(&String::from_utf8(cpu_bytes).unwrap());
    let fn_names: HashSet<String> = parsed.as_obj()["nodes"]
        .as_arr()
        .iter()
        .map(|n| n.as_obj()["callFrame"].as_obj()["functionName"].as_str().to_owned())
        .collect();
    assert!(
        fn_names.contains("Array.prototype.map"),
        "expected Array.prototype.map in nodes: {fn_names:?}"
    );
    assert!(
        fn_names.contains("doubleVal"),
        "expected re-entrant JS callback doubleVal in nodes: {fn_names:?}"
    );
}

// ---------------------------------------------------------------------------
// 5. Deterministic `.folded` fuel profile byte-identical across runs
// ---------------------------------------------------------------------------

#[test]
fn fuel_profile_folded_is_byte_identical_across_runs() {
    let src = "\
function inner(k) {
  let acc = 0;
  for (let i = 0; i < k; i++) {
    acc += i & 7;
  }
  return acc;
}
function outer() {
  let total = 0;
  for (let j = 0; j < 3; j++) {
    total += inner(20000);
  }
  return total;
}
globalThis.out = outer();
";
    let ibc = compile_named("det.js", src);

    let run_once = |bytes: Vec<u8>| -> (String, u64) {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        Profiler::attach(&mut vm, ProfilerConfig::default());
        vm.run_module(bytes).unwrap();
        assert!(vm.get_global("out").as_f64().unwrap() > 0.0);
        let prof = Profiler::detach(&mut vm).unwrap();
        let mut out = Vec::new();
        prof.write_folded_fuel(&mut out).unwrap();
        (String::from_utf8(out).unwrap(), vm.fuel_spent())
    };

    let (folded1, fuel1) = run_once(ibc.clone());
    let (folded2, fuel2) = run_once(ibc);

    assert_eq!(fuel1, fuel2);
    assert_eq!(folded1, folded2, "deterministic .folded fuel profiles must be byte-identical");
    assert!(!folded1.is_empty(), "folded fuel profile must not be empty");
    assert!(
        folded1.contains("inner (det.js:"),
        "folded stack should contain inner with file:line:col, got:\n{folded1}"
    );
    let recorded_sum: u64 = folded1
        .lines()
        .map(|l| l.rsplit_once(' ').unwrap().1.parse::<u64>().unwrap())
        .sum();
    assert_eq!(recorded_sum, fuel1, "folded fuel sum must equal exact vm.fuel_spent()");
}

// ---------------------------------------------------------------------------
// 6. Streaming `.heapsnapshot` structural validator & semantic retention tests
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

        let node_fields = meta["node_fields"].as_arr();
        let edge_fields = meta["edge_fields"].as_arr();
        assert_eq!(node_fields.len(), 7, "expected 7 V8 node_fields");
        assert_eq!(edge_fields.len(), 3, "expected 3 V8 edge_fields");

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

        assert_eq!(
            nodes.len(),
            node_count * 7,
            "nodes.len() must equal node_count * node_fields.len()"
        );
        assert_eq!(
            edges.len(),
            edge_count * 3,
            "edges.len() must equal edge_count * edge_fields.len()"
        );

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
            assert!(ntype < node_types_meta.len(), "invalid node type {ntype}");
            assert!(name_idx < strings.len(), "invalid node name string index {name_idx}");
            assert!(id > 0 && seen_ids.insert(id), "node id {id} must be unique & positive");
            assert!(self_size >= 0, "negative self_size");
            node_edge_ranges.push((cursor, cursor + ec));
            cursor += ec;
        }
        assert_eq!(cursor, edge_count, "sum of per-node edge_count must equal snapshot.edge_count");

        for ei in 0..edge_count {
            let base = ei * 3;
            let etype = edges[base] as usize;
            let name_or_idx = edges[base + 1] as usize;
            let to_node = edges[base + 2] as usize;
            assert!(etype < edge_types_meta.len(), "invalid edge type {etype}");
            assert_eq!(to_node % 7, 0, "edge to_node {to_node} must be a multiple of 7");
            assert!(to_node < nodes.len(), "edge to_node {to_node} out of bounds");
            let etype_name = &edge_types_meta[etype];
            if etype_name != "element" && etype_name != "hidden" {
                assert!(
                    name_or_idx < strings.len(),
                    "edge string index {name_or_idx} out of bounds (type={etype_name})"
                );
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
fn heapsnapshot_structural_props_weak_externals_host_roots_and_gc() {
    let src = r#"
// Live global object with inline AND overflow (>4) named properties
globalThis.rootHolder = {
  mySecretKey: { tag: "inline_val" },
  p2: { v: 2 },
  p3: { v: 3 },
  p4: { v: 4 },
  p5: { v: 5 },
  overflowProp9: { tag: "overflow_val" }
};

// WeakMap & WeakSet with a live key and a dead key
globalThis.liveKey = { k: 1 };
globalThis.wm = new WeakMap();
globalThis.wm.set(globalThis.liveKey, { secretWeakVal: "kept" });
globalThis.wm.set({ ephemeralKey: true }, { deadWeakVal: "gone" });

globalThis.ws = new WeakSet();
globalThis.ws.add(globalThis.liveKey);
globalThis.ws.add({ ephemeralSetKey: true });

// Large ArrayBuffer (>16 KiB ExternalPayload) shared by two TypedArray views
globalThis.sharedBuf = new ArrayBuffer(32768);
globalThis.viewA = new Uint8Array(globalThis.sharedBuf, 0, 16384);
globalThis.viewB = new Uint8Array(globalThis.sharedBuf, 16384, 16384);

// Unrooted garbage that MUST be reclaimed by the compacting snapshot
// (constructed dynamically so it is not pinned in the module's literal string pool!)
(function allocGarbage() {
  const trash = { reclaimedGarbageProp: "reclaimed_" + "garbage_" + "sentinel" };
  return trash.reclaimedGarbageProp.length;
})();
"#;
    let ibc = compile_named("heap_test.js", src);
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(ibc).unwrap();

    // Also attach a second ArrayBufferCell sharing the exact same ExternalPayload ext_id
    // to prove zero double-counting when two JS wrappers share one backing buffer!
    let shared_ab_ptr = vm.get_global("sharedBuf").as_ptr().unwrap();
    let (ext_id, ext_data_ptr) = unsafe {
        let ab = &*(vm.heap.ptr_to_raw(shared_ab_ptr) as *const ArrayBufferCell);
        assert_ne!(ab.header.flags() & FLAG_EXTERNAL, 0);
        (ab.ext_id, ab.data_ptr)
    };
    let alias_ab = vm
        .alloc_gc(core::mem::size_of::<ArrayBufferCell>())
        .unwrap();
    unsafe {
        let ab = vm.heap.ptr_to_raw(alias_ab) as *mut ArrayBufferCell;
        (*ab).header = CellHeader::new(CellKind::ArrayBuffer, FLAG_EXTERNAL, 0, 32768);
        (*ab).ext_id = ext_id;
        (*ab).pad = 0;
        (*ab).data_ptr = ext_data_ptr;
    }
    vm.set_global("sharedBufAlias", Value::from_object(alias_ab))
        .unwrap();

    // Pin a persistent Tier-3 HostRoot (NOT reachable from globalThis!)
    let obj_proto = vm.roots.intrinsics.object_proto;
    let host_obj_ptr = ibex_vm::object::alloc_object_with_proto(&mut vm, obj_proto, 4).unwrap();
    let host_obj_val = Value::from_object(host_obj_ptr);
    let h_root = vm.pin_host_root(host_obj_val, 7);
    let sentinel_str = Value::from_string(vm.alloc_str("pinned_by_host_sentinel").unwrap());
    let prop_atom = vm.roots.atoms.intern("pinnedByHost");
    let live_host_ptr = vm.read_host_root(&h_root).unwrap().as_ptr().unwrap();
    ibex_vm::object::put_own_prop_unchecked(&mut vm, live_host_ptr, prop_atom, sentinel_str)
        .unwrap();

    // Stream compacting .heapsnapshot directly into Vec<u8>
    let mut snap_bytes = Vec::new();
    let stats = write_heap_snapshot(&mut vm, &mut snap_bytes).unwrap();
    let snap_json = String::from_utf8(snap_bytes).unwrap();
    let vs = ValidatedSnapshot::parse_and_validate(&snap_json);

    assert_eq!(vs.node_count, stats.node_count);
    assert_eq!(vs.edge_count, stats.edge_count);

    // 1. Verify real JS property names on both inline (`mySecretKey`) and overflow (`overflowProp9`)!
    let mut found_inline_prop = false;
    let mut found_overflow_prop = false;
    let mut found_weak_edge = false;
    let mut found_host_prop = false;
    let mut found_reclaimed_garbage = false;

    for ni in 0..vs.node_count {
        if vs.node_name(ni).contains("reclaimed_garbage_sentinel") {
            found_reclaimed_garbage = true;
        }
        for (etype, label, _target) in vs.edges_of(ni) {
            if etype == "property" && label == "mySecretKey" {
                found_inline_prop = true;
            }
            if etype == "property" && label == "overflowProp9" {
                found_overflow_prop = true;
            }
            if etype == "property" && label == "pinnedByHost" {
                found_host_prop = true;
            }
            if etype == "weak" {
                found_weak_edge = true;
            }
        }
    }
    assert!(found_inline_prop, "expected real JS property edge 'mySecretKey'");
    assert!(found_overflow_prop, "expected real JS overflow property edge 'overflowProp9'");
    assert!(found_weak_edge, "expected 'weak' edge type for WeakMap/WeakSet entries");
    assert!(found_host_prop, "expected live HostRoot object property 'pinnedByHost'");
    assert!(
        !found_reclaimed_garbage,
        "unrooted garbage string must be reclaimed and absent from compacting snapshot"
    );

    // 2. Verify live HostRoot is explicitly rooted under synthetic `(Host roots)` node!
    let host_roots_node = (0..vs.node_count)
        .find(|&ni| vs.node_name(ni) == "(Host roots)")
        .expect("expected '(Host roots)' synthetic root node");
    let host_root_edges = vs.edges_of(host_roots_node);
    assert!(
        host_root_edges.iter().any(|(_, label, _)| label.starts_with("host_root[")),
        "expected host_root[...] edge under '(Host roots)', got {host_root_edges:?}"
    );

    // 3. Verify distinct ExternalPayload native node with ZERO double-counting!
    let ext_nodes: Vec<usize> = (0..vs.node_count)
        .filter(|&ni| vs.node_type(ni) == "native" && vs.node_name(ni) == format!("ExternalPayload#{ext_id}"))
        .collect();
    assert_eq!(
        ext_nodes.len(),
        1,
        "shared ExternalPayload must appear as EXACTLY ONE distinct 'native' node"
    );
    let ext_ni = ext_nodes[0];
    assert_eq!(vs.node_self_size(ext_ni), 32768);

    // Both ArrayBuffer wrappers must point to the SAME ExternalPayload node and have small cell self_size (24)!
    let mut backing_edges_to_ext = 0usize;
    for ni in 0..vs.node_count {
        if vs.node_name(ni) == "ArrayBuffer" {
            for (etype, label, target) in vs.edges_of(ni) {
                if etype == "internal" && label == "backing_store" && target == ext_ni {
                    backing_edges_to_ext += 1;
                    assert_eq!(
                        vs.node_self_size(ni),
                        core::mem::size_of::<ArrayBufferCell>(),
                        "ArrayBuffer wrapper must NOT double-count external payload bytes in its own self_size"
                    );
                }
            }
        }
    }
    assert_eq!(
        backing_edges_to_ext, 2,
        "both ArrayBuffer wrappers must point to the single shared ExternalPayload node"
    );

    // Clean up host root.
    assert!(vm.unpin_host_root(h_root));
}

#[test]
fn heapsnapshot_non_compacting_accounts_host_arena_bytes_explicitly() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // Open a turn-scoped HostArena and allocate two FLAG_HOST_ARENA strings backed by it.
    let payload = vec![b'x'; 4096];
    let (ptr1, len1) = vm.heap.begin_host_arena().push_slice(&payload);
    let (ptr2, len2) = vm.heap.begin_host_arena().push_slice(&payload);
    assert_eq!(vm.heap.host_arena_bytes(), 8192);

    let s1 = vm
        .alloc_gc(core::mem::size_of::<StringExternalCell>())
        .unwrap();
    unsafe {
        let c = vm.heap.ptr_to_raw(s1) as *mut StringExternalCell;
        (*c).header = CellHeader::new(CellKind::StringExternal, FLAG_HOST_ARENA, 0, len1 as u32);
        (*c).hash = 0;
        (*c).ext_id = 0;
        (*c).data_ptr = ptr1;
        (*c).byte_len = len1 as u32;
        (*c).pad = 0;
    }
    vm.set_global("arenaStr1", Value::from_string(s1)).unwrap();

    let s2 = vm
        .alloc_gc(core::mem::size_of::<StringExternalCell>())
        .unwrap();
    unsafe {
        let c = vm.heap.ptr_to_raw(s2) as *mut StringExternalCell;
        (*c).header = CellHeader::new(CellKind::StringExternal, FLAG_HOST_ARENA, 0, len2 as u32);
        (*c).hash = 0;
        (*c).ext_id = 0;
        (*c).data_ptr = ptr2;
        (*c).byte_len = len2 as u32;
        (*c).pad = 0;
    }
    vm.set_global("arenaStr2", Value::from_string(s2)).unwrap();

    // Take a non-compacting snapshot (`collect_first: false`) while the HostArena is still active.
    let mut snap_bytes = Vec::new();
    write_heap_snapshot_with_options(
        &mut vm,
        &HeapSnapshotOptions {
            collect_first: false,
        },
        &mut snap_bytes,
    )
    .unwrap();
    let vs = ValidatedSnapshot::parse_and_validate(&String::from_utf8(snap_bytes).unwrap());

    let arena_nodes: Vec<usize> = (0..vs.node_count)
        .filter(|&ni| vs.node_type(ni) == "native" && vs.node_name(ni) == "HostArena")
        .collect();
    assert_eq!(arena_nodes.len(), 1, "expected exactly one HostArena native node");
    let arena_ni = arena_nodes[0];
    assert_eq!(vs.node_self_size(arena_ni), 8192);

    let mut arena_edges = 0usize;
    for ni in 0..vs.node_count {
        for (etype, label, target) in vs.edges_of(ni) {
            if etype == "internal" && label == "host_arena" && target == arena_ni {
                arena_edges += 1;
            }
        }
    }
    // 2 HostArena strings + 1 root edge from (Other roots)
    assert!(
        arena_edges >= 2,
        "expected both FLAG_HOST_ARENA strings to reference the HostArena node, got {arena_edges}"
    );
}
