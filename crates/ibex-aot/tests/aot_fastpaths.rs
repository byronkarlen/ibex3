//! AOT fast-path integration tests: synthetic prototype PICs (`Array`/`String`/`Map`/`Set`),
//! shared zero-safepoint native builtin fast paths (`ibex_try_call_native_fast`), and shared
//! compact IC helpers (`compact_ics`) under UBSan, `IBEX_GC_STRESS=1`, and `--step-fuel`.

use ibex_aot::{CompileAotOptions, compile_aot_binary};
use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, OnceLock};

fn ensure_aot_rt_lib() -> PathBuf {
    static RT_LIB: OnceLock<PathBuf> = OnceLock::new();
    RT_LIB
        .get_or_init(|| {
            if let Ok(p) = std::env::var("IBEX_AOT_RT_LIB") {
                let pb = PathBuf::from(p);
                if pb.is_file() {
                    return pb;
                }
            }
            let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
            let root = manifest_dir.parent().unwrap().parent().unwrap();
            let status = Command::new("cargo")
                .args(["build", "-p", "ibex-aot-rt"])
                .current_dir(root)
                .status()
                .expect("failed to build ibex-aot-rt");
            assert!(status.success(), "cargo build -p ibex-aot-rt failed");
            let dbg = root.join("target/debug/libibex_aot_rt.a");
            assert!(dbg.is_file(), "missing {}", dbg.display());
            dbg
        })
        .clone()
}

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let id = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("ibex-aot-fp-{}-{tag}-{id}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn compile_js(src: &str) -> Vec<u8> {
    compile_source(src, &CompileOptions::default()).expect("JS compilation failed")
}

fn run_interpreted(ibc: &[u8]) -> (String, u64) {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let buf = Arc::new(Mutex::new(String::new()));
    let buf2 = buf.clone();
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = buf2.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.to_vec()).expect("interpreter run failed");
    let out = buf.lock().unwrap().trim().to_owned();
    (out, vm.fuel_spent())
}

#[test]
fn aot_synth_proto_native_fast_and_compact_ic_parity() {
    let (dir, rt) = (TempDir::new("fastpaths"), ensure_aot_rt_lib());
    let src = r##"
const ARR = [1, 2, 3, 4];
function nativeFastAndSynth() {
  const out = [];
  for (let i = 1; i <= 50; i++) out.push(i * 2);
  let sum = 0;
  for (let i = 0; i < ARR.length; i++) sum += ARR[i];
  const s = "Hello_World_Ibex3";
  const sl = s.slice(6, 11).toLowerCase();
  const mp = new Map([["a", 10], ["b", 20]]);
  const st = new Set(["x", "y"]);
  const m = Math.min(Math.max(mp.get("a"), 5), 15) + Math.imul(3, 7);
  const fr = Object.freeze([1, 2]);
  let frThrew = 0;
  try { fr.push(3); } catch (e) { frThrew = 1; }
  return [
    out.length, out[0], out[49], sum, sl,
    s.charCodeAt(0), s.indexOf("Ibex"), s.startsWith("Hello"),
    mp.has("b"), st.has("x"), st.has("z"), m, frThrew, fr.length
  ].join("|");
}

function compactIcDispatch(items) {
  let acc = 0;
  for (let i = 0; i < items.length; i++) {
    const o = items[i];
    const k = o.kind;
    if (k === 0) acc += o.a;
    else if (k === 1) acc += o.b;
    else if (k === 2) acc += o.a + 1;
    else if (k === 3) acc += o.b + 2;
    else if (k === 4) acc += o.a + 3;
    else if (k === 5) acc += o.b + 4;
    else if (k === 6) acc += o.a + 5;
    else if (k === 7) acc += o.b + 6;
    else if (k === 8) acc += o.a + 7;
    else if (k === 9) acc += o.b + 8;
    else if (k === 10) acc += o.a + 9;
    else if (k === 11) acc += o.b + 10;
    else if (k === 12) acc += o.a + 11;
    else if (k === 13) acc += o.b + 12;
    else if (k === 14) acc += o.a + 13;
    else if (k === 15) acc += o.b + 14;
    else if (k === 16) acc += o.a + 15;
    else if (k === 17) acc += o.b + 16;
    else if (k === 18) acc += o.a + 17;
    else acc += o.a + o.b;
    o.seen = (o.seen || 0) + 1;
  }
  return acc;
}

const items = [];
for (let i = 0; i < 120; i++) {
  if (i % 3 === 0) items.push({ kind: i % 20, a: i, b: i + 1 });
  else if (i % 3 === 1) items.push({ p: 1, kind: i % 20, a: i, b: i + 2 });
  else items.push({ p: 1, q: 2, kind: i % 20, a: i, b: i + 3 });
}
const c1 = compactIcDispatch(items);
const c2 = compactIcDispatch(items);
print(nativeFastAndSynth() + "#" + c1 + "#" + c2 + "#" + items[0].seen + "#" + items[119].seen);
"##;
    let ibc = compile_js(src);
    let c_src = ibex_aot::emit_c_module(&ibc).unwrap();
    assert!(c_src.contains("_pic_get_synth_cell"), "expected synth-proto PIC helper");
    assert!(c_src.contains("_compact_get_by_id"), "expected compact IC helper for >32-branch fn");
    assert!(c_src.contains("ibex_try_call_native_fast"), "expected shared native fast path call");

    let (interp_out, _) = run_interpreted(&ibc);
    let bin = dir.path().join("fastpaths_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();

    for (args, gc_stress) in [(&[][..], false), (&[][..], true), (&["--step-fuel", "7"][..], false)] {
        let mut cmd = Command::new(&bin);
        cmd.args(args);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

#[test]
fn aot_auto_select_targets_compute_loops_and_skips_cold_glue() {
    let src = r#"
function coldGlueA(x) { return { a: x + 1, b: "ok", c: x * 2 }; }
function coldGlueB(o) { return o.a + ":" + o.b + ":" + o.c; }
function hotLoop(n) {
  let acc = 0;
  for (let i = 0; i < n; i++) acc += (i & 7) + 1;
  return acc;
}
print(hotLoop(2000) + "|" + coldGlueB(coldGlueA(5)));
"#;
    let ibc = compile_js(src);
    let manifest = ibex_aot::auto_select_manifest(&ibc).expect("auto_select_manifest");
    let opts = CompileAotOptions {
        rt_lib_path: Some(ensure_aot_rt_lib()),
        ..Default::default()
    };
    let report = ibex_aot::plan_selective_aot(
        &ibc,
        Some(&manifest),
        Some(128),
        &opts,
        &ibex_aot::EmitOptions::default(),
    )
    .expect("plan_selective_aot");
    let hot = report.entries.iter().find(|e| e.name == "hotLoop").expect("hotLoop entry");
    let cold_a = report.entries.iter().find(|e| e.name == "coldGlueA").expect("coldGlueA entry");
    assert!(hot.compiled, "auto-select should compile loop-bearing hotLoop");
    assert!(!cold_a.compiled, "auto-select should skip cold non-loop coldGlueA");
    assert!(report.total_text_bytes <= 128 * 1024);
}

#[test]
fn aot_dataview_float32_nan_and_detach_ubsan() {
    let (dir, rt) = (TempDir::new("dv_f32"), ensure_aot_rt_lib());
    let src = r##"
function runDv() {
  const ab = new ArrayBuffer(24 * 64);
  const dv = new DataView(ab);
  for (let i = 0; i < 64; i++) {
    const o = i * 24;
    dv.setUint32(o, i, true);
    dv.setFloat32(o + 4, i * 0.5, true);
    dv.setFloat32(o + 8, -i * 0.25, false);
    dv.setFloat64(o + 12, i * 1.25, true);
  }
  let acc = 0;
  for (let i = 0; i < 64; i++) {
    const o = i * 24;
    acc += dv.getUint32(o, true) + dv.getFloat32(o + 4, true) + dv.getFloat32(o + 8, false) + dv.getFloat64(o + 12, true);
  }
  // NaN-forging canonicalization check (signaling & PTAG_OBJECT bit patterns)
  dv.setUint32(0, 0x7fc00001, true);
  dv.setUint32(8, 0x00010008, true);
  dv.setUint32(12, 0x7ffb0000, true);
  const n1 = dv.getFloat32(0, true);
  const n2 = dv.getFloat64(8, true);
  const nanOk = (typeof n1 === "number") && Number.isNaN(n1) && (typeof n2 === "number") && Number.isNaN(n2);
  // Warm PIC_DATAVIEW_BYTE_LEN, then detach via transfer()
  let blSum = 0;
  for (let i = 0; i < 16; i++) blSum += dv.byteLength;
  ab.transfer();
  let detThrew = 0;
  try { void dv.byteLength; } catch (e) { if (e instanceof TypeError) detThrew = 1; }
  return acc + "|" + nanOk + "|" + blSum + "|" + detThrew;
}
print(runDv());
"##;
    let ibc = compile_js(src);
    let (interp_out, _) = run_interpreted(&ibc);
    let bin = dir.path().join("dv_f32_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    for (args, gc_stress) in [(&[][..], false), (&[][..], true), (&["--step-fuel", "13"][..], false)] {
        let mut cmd = Command::new(&bin);
        cmd.args(args);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

#[test]
fn aot_mutable_fast_leaf_and_guarded_direct_call_ubsan() {
    let (dir, rt) = (TempDir::new("mut_leaf"), ensure_aot_rt_lib());
    let src = r##"
"use strict";
function Node(s) {
  this.state = s;
  this.tag = "init";
}
Node.prototype.setRunning = function () { this.state = 1; };
Node.prototype.markHeld = function () { this.state |= 2; };
Node.prototype.bumpState = function (d) { this.state = this.state + d; };
Node.prototype.setTag = function (v) { this.tag = v; };
Node.prototype.addExtra = function (v) { this.extra = v; };
Node.prototype.setDeep = function (v) { this.p10 = v; };
Node.prototype.computeUnique = function (x) {
  let acc = this.state;
  for (let i = 0; i < 3; i++) acc += x + i;
  return acc;
};

function runAll() {
  const nodes = [];
  for (let i = 0; i < 20; i++) nodes.push(new Node(0));
  // Warm inline PutById + CallBuiltin(550) fast leaves
  for (let i = 0; i < 20; i++) {
    nodes[i].setRunning();
    nodes[i].markHeld();
    nodes[i].bumpState(i);
    nodes[i].setTag("t" + i);
    nodes[i].addExtra(i * 3);
  }
  // Overflow slot (> inline_cap) PutById fast leaf
  const big = { p0: 0, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, p6: 6, p7: 7, p8: 8, p9: 9, p10: 10 };
  Object.setPrototypeOf(big, Node.prototype);
  for (let i = 0; i < 10; i++) big.setDeep(i * 7);

  // Freeze after warming PIC: mutable fast_leaf must bail cleanly and throw TypeError
  const frozen = new Node(42);
  frozen.setRunning();
  Object.freeze(frozen);
  let frozenThrew = 0;
  try { frozen.setRunning(); } catch (e) { if (e instanceof TypeError) frozenThrew = 1; }
  let frozenBumpThrew = 0;
  try { frozen.bumpState(5); } catch (e) { if (e instanceof TypeError) frozenBumpThrew = 1; }

  // Guarded direct static call: override uniquely-named method on one instance
  nodes[7].computeUnique = function (x) { return 9000 + x; };
  let sum = 0;
  for (let i = 0; i < 20; i++) sum += nodes[i].computeUnique(i);

  return [
    nodes[0].state, nodes[19].state, nodes[19].tag, nodes[19].extra,
    big.p10, frozen.state, frozenThrew, frozenBumpThrew, sum
  ].join("|");
}
print(runAll());
"##;
    let ibc = compile_js(src);
    let c_src = ibex_aot::emit_c_module(&ibc).unwrap();
    assert!(c_src.contains("_fast_leaf_"), "expected mutable fast_leaf emission");
    assert!(
        c_src.contains("PIC_OWN_INLINE") && c_src.contains("PIC_ADD_INLINE"),
        "expected PutById PIC support in generated C"
    );
    assert!(
        c_src.contains("_cfm->aot_fn == "),
        "expected guarded direct static AOT call"
    );

    let (interp_out, _) = run_interpreted(&ibc);
    let bin = dir.path().join("mut_leaf_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    for (args, gc_stress) in [
        (&[][..], false),
        (&[][..], true),
        (&["--step-fuel", "1"][..], false),
        (&["--step-fuel", "7"][..], false),
    ] {
        let mut cmd = Command::new(&bin);
        cmd.args(args);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

#[test]
fn aot_dataview_multi_block_hoist_parity_and_bailouts_ubsan() {
    let (dir, rt) = (TempDir::new("dv_hoist"), ensure_aot_rt_lib());
    let src = r##"
function w2_ab(u8, n) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  let val = 0;
  for (let i = 0; i < n; i++) {
    const off = i * 32;
    if (dv.getUint8(off + 24) !== 0) {
      const p = dv.getFloat64(off + 8, true);
      const q = dv.getFloat64(off + 16, true);
      val += p * q;
    }
  }
  return val;
}
function w2_ab_f32(u8, n) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  let val = 0;
  for (let i = 0; i < n; i++) {
    const off = i * 24;
    const id = dv.getUint32(off, true);
    const x = dv.getFloat32(off + 4, true);
    const y = dv.getFloat32(off + 8, true);
    const vx = dv.getFloat32(off + 12, true);
    const vy = dv.getFloat32(off + 16, true);
    const fl = dv.getUint32(off + 20, true);
    if ((fl & 1) !== 0) val += (x + vx) * (y + vy) + (id & 7);
  }
  return val;
}
function fillAndScale(dv, n) {
  for (let i = 0; i < n; i++) {
    const o = i * 8;
    dv.setFloat64(o, dv.getFloat64(o, true) * 2 + 1, true);
  }
}
const n = 128;
const ab1 = new ArrayBuffer(n * 32);
const dv1 = new DataView(ab1);
for (let i = 0; i < n; i++) {
  const o = i * 32;
  dv1.setFloat64(o + 8, i * 1.5, true);
  dv1.setFloat64(o + 16, (i % 7) + 1, true);
  dv1.setUint8(o + 24, i & 1);
}
const r1a = w2_ab(new Uint8Array(ab1), n);
const r1b = w2_ab(new Uint8Array(ab1), n);

const ab2 = new ArrayBuffer(n * 24);
const dv2 = new DataView(ab2);
for (let i = 0; i < n; i++) {
  const o = i * 24;
  dv2.setUint32(o, i, true);
  dv2.setFloat32(o + 4, i * 0.25, true);
  dv2.setFloat32(o + 8, i * 0.5, true);
  dv2.setFloat32(o + 12, 1.0, true);
  dv2.setFloat32(o + 16, 2.0, true);
  dv2.setUint32(o + 20, i & 1, true);
}
const r2 = w2_ab_f32(new Uint8Array(ab2), n);

// Read+write loop + mid-loop OOB bailout preserving earlier writes
const ab3 = new ArrayBuffer(32);
const dv3 = new DataView(ab3);
for (let i = 0; i < 4; i++) dv3.setFloat64(i * 8, i + 1, true);
let oobThrew = 0;
try { fillAndScale(dv3, 6); } catch (e) { if (e instanceof RangeError) oobThrew = 1; }
const r3 = dv3.getFloat64(0, true) + dv3.getFloat64(24, true);

// Resizable buffer bailout works cleanly
const rab = new ArrayBuffer(64, { maxByteLength: 128 });
const rdv = new DataView(rab);
rdv.setFloat64(8, 10, true); rdv.setFloat64(16, 3, true); rdv.setUint8(24, 1);
const r4 = w2_ab(new Uint8Array(rab), 2);

// Own-property method shadow invalidates dataview_shape_id guard cleanly
const dvShadow = new DataView(ab1);
dvShadow.getFloat64 = function() { return 100; };
let r5 = 0;
for (let i = 0; i < 4; i++) r5 += dvShadow.getFloat64(i * 8, true);

print([r1a, r1b, r2, oobThrew, r3, r4, r5].join("|"));
"##;
    let ibc = compile_js(src);
    // Verify multi-block DataView hoisting actually emitted `_dvh_dp_0` for w2_ab & w2_ab_f32!
    let c_src = ibex_aot::emit_c_module(&ibc).expect("emit_c_module failed");
    assert!(
        c_src.contains("_dvh_dp_0") && c_src.contains("_dvh_len_0"),
        "expected DataView loop hoisting in emitted C"
    );

    let (interp_out, _) = run_interpreted(&ibc);
    let bin = dir.path().join("dv_hoist_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    for (args, gc_stress) in [(&[][..], false), (&[][..], true), (&["--step-fuel", "17"][..], false)] {
        let mut cmd = Command::new(&bin);
        cmd.args(args);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

/// @ref LLP 0007.003#11-pre-spill-zero-safepoint-leaf-helper-ibex_try_call_native_or_cap_fast — compact_ics pre-spill & DataView opt
#[test]
fn aot_compact_ics_prespill_native_dataview_and_gc_stress() {
    let (dir, rt) = (TempDir::new("compact_prespill"), ensure_aot_rt_lib());
    let src = r##"
function compactMixedWork(buf, count) {
    const dv = new DataView(buf);
    let acc = 0.0;
    const out = [];
    for (let i = 0; i < count; i++) {
        const off = i * 8;
        const a = dv.getFloat32(off, true);
        const b = dv.getUint32(off + 4, true);
        // >24 jump targets to force compact_ics = true
        const tag = b & 15;
        let mult = 1.0;
        if (tag === 0) mult = 1.1;
        else if (tag === 1) mult = 1.2;
        else if (tag === 2) mult = 1.3;
        else if (tag === 3) mult = 1.4;
        else if (tag === 4) mult = 1.5;
        else if (tag === 5) mult = 1.6;
        else if (tag === 6) mult = 1.7;
        else if (tag === 7) mult = 1.8;
        else if (tag === 8) mult = 1.9;
        else if (tag === 9) mult = 2.0;
        else if (tag === 10) mult = 2.1;
        else if (tag === 11) mult = 2.2;
        else if (tag === 12) mult = 2.3;
        else if (tag === 13) mult = 2.4;
        else mult = 2.5;
        const v = Math.sqrt(a * a + mult * mult);
        acc += v;
        if ((i & 3) === 0) out.push(Math.floor(v * 100));
    }
    let threw = 0;
    try { dv.getUint32(count * 8 + 16, true); } catch (e) { threw = 1; }
    return Math.round(acc * 100) + "|" + out.length + "|" + out[0] + "|" + out[out.length - 1] + "|" + threw;
}

function compactPureDvHoist(buf, count) {
    const dv = new DataView(buf);
    let sum = 0.0;
    // Branch ladder outside loop to force compact_ics = true while keeping loop pure DataView
    let bias = 0.0;
    if (count === 1) bias = 1; else if (count === 2) bias = 2; else if (count === 3) bias = 3;
    else if (count === 4) bias = 4; else if (count === 5) bias = 5; else if (count === 6) bias = 6;
    else if (count === 7) bias = 7; else if (count === 8) bias = 8; else if (count === 9) bias = 9;
    else if (count === 10) bias = 10; else if (count === 11) bias = 11; else if (count === 12) bias = 12;
    else if (count === 13) bias = 13; else if (count === 14) bias = 14; else bias = 0.5;
    for (let i = 0; i < count; i++) {
        sum += dv.getFloat32(i * 8, true) + bias;
    }
    return Math.round(sum * 10);
}

const ab = new ArrayBuffer(64 * 8);
const init = new DataView(ab);
for (let i = 0; i < 64; i++) {
    init.setFloat32(i * 8, i * 0.5 + 1.0, true);
    init.setUint32(i * 8 + 4, i * 3, true);
}
print(compactMixedWork(ab, 64) + "#" + compactPureDvHoist(ab, 64));
"##;
    let ibc = compile_js(src);
    let c_src = ibex_aot::emit_c_module(&ibc).expect("emit_c_module failed");
    assert!(
        c_src.contains("ibex_try_call_native_or_cap_fast"),
        "expected pre-spill native/cap leaf helper in compact_ics callsites"
    );
    assert!(
        c_src.contains("_dvh_dp_0") && c_src.contains("_dvh_len_0"),
        "expected DataView loop hoisting even when compact_ics = true"
    );

    let (interp_out, _) = run_interpreted(&ibc);
    let bin = dir.path().join("compact_prespill_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    for (args, gc_stress) in [(&[][..], false), (&[][..], true), (&["--step-fuel", "13"][..], false)] {
        let mut cmd = Command::new(&bin);
        cmd.args(args);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

/// @ref LLP 0007.004#1-mixed-call-aot-dataview-loop-hoisting-dataview_optrs-emitrs-emit_icrs — mixed-call DataView hoisting + mid-loop JS detach invalidation
#[test]
fn aot_dataview_mixed_call_hoist_and_midloop_detach_ubsan() {
    let (dir, rt) = (TempDir::new("dv_mixed_call"), ensure_aot_rt_lib());
    let src = r##"
function detachBuf(ab) {
    ab.transfer();
}
function mixedLoop(ab, n, detachAt) {
    const dv = new DataView(ab);
    let acc = 0.0;
    let threwAt = -1;
    for (let i = 0; i < n; i++) {
        try {
            const v = dv.getFloat32(i * 4, true);
            acc += Math.sqrt(v * v + 1.0);
            if (i === detachAt) {
                detachBuf(ab);
            }
        } catch (e) {
            threwAt = i;
            break;
        }
    }
    return Math.round(acc * 100) + "|" + threwAt;
}

const ab1 = new ArrayBuffer(64 * 4);
const init1 = new DataView(ab1);
for (let i = 0; i < 64; i++) init1.setFloat32(i * 4, i * 0.5, true);
const r1 = mixedLoop(ab1, 64, -1);

const ab2 = new ArrayBuffer(64 * 4);
const init2 = new DataView(ab2);
for (let i = 0; i < 64; i++) init2.setFloat32(i * 4, i * 0.5, true);
const r2 = mixedLoop(ab2, 64, 10);

print(r1 + "#" + r2);
"##;
    let ibc = compile_js(src);
    let c_src = ibex_aot::emit_c_module(&ibc).expect("emit_c_module failed");
    assert!(
        c_src.contains("_dvh_dp_0") && c_src.contains("_dvh_len_0"),
        "expected mixed-call DataView loop hoisting in emitted C"
    );

    let (interp_out, _) = run_interpreted(&ibc);
    assert!(interp_out.ends_with("|11"), "expected detach at i=10 to throw at i=11, got {interp_out}");

    let bin = dir.path().join("dv_mixed_call_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    for (args, gc_stress) in [(&[][..], false), (&[][..], true), (&["--step-fuel", "11"][..], false)] {
        let mut cmd = Command::new(&bin);
        cmd.args(args);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

/// @ref LLP 0007.007#1-aot-known-number-propagation--loop-invariant-getglobalbyid-hoisting — known-number & global LICM soundness
#[test]
fn aot_known_num_and_global_licm_soundness_ubsan() {
    let (dir, rt) = (TempDir::new("num_glicm"), ensure_aot_rt_lib());
    let src = r##"
globalThis.gScale = 2.0;
globalThis.gMutate = function() { globalThis.gScale = 5.0; };
let getterCalls = 0;
Object.defineProperty(globalThis, "gGetter", {
    enumerable: true,
    configurable: true,
    get() { getterCalls += 1; return getterCalls; },
});

function computeWithLicm(n, mutateAt) {
    let acc = 0.0;
    let gsum = 0;
    for (let i = 0; i < n; i++) {
        // Known-number chain + hoisted GetGlobalById (`gScale`, `Math`)
        const dx = 100.0 - i;
        const dy = i * 0.5;
        const d2 = dx * dx + dy * dy + 1.0;
        acc += Math.sqrt(d2) * gScale;
        gsum += gGetter; // getter on globalThis must NEVER be cached!
        if (i === mutateAt) {
            // Mutating globalThis via helper call must invalidate `_glicm_ok` immediately.
            gMutate();
        }
        if (i === mutateAt + 3) {
            // Direct dynamic write to globalThis must also invalidate `_glicm_ok`.
            globalThis["gScale"] = 3.0;
        }
    }
    return Math.round(acc * 100) + "|" + gsum;
}

function testKnownNumEdgeCases(x) {
    // String `+` with a known number MUST still concatenate, not add numerically.
    let s1 = 0 + x;
    let s2 = x + 1;
    // Mixed Number - BigInt MUST still throw TypeError.
    let bigintThrew = 0;
    try {
        let a = 10;
        let _r = a - 2n;
    } catch (e) {
        if (e instanceof TypeError) bigintThrew = 1;
    }
    // Catch block must reset known_num cleanly when exception is a string.
    let caught = "";
    try {
        let k = 42;
        if (k > 0) throw "err_str";
    } catch (e) {
        caught = e + "_ok";
    }
    return s1 + "|" + s2 + "|" + bigintThrew + "|" + caught;
}

print(computeWithLicm(16, 4) + "#" + testKnownNumEdgeCases("hi"));
"##;
    let ibc = compile_js(src);
    let c_src = ibex_aot::emit_c_module(&ibc).expect("emit_c_module failed");
    assert!(
        c_src.contains("_glicm_ok_0"),
        "expected loop-invariant GetGlobalById hoisting (`_glicm_ok_0`) in emitted C"
    );

    let (interp_out, _) = run_interpreted(&ibc);
    let bin = dir.path().join("num_glicm_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    for (args, gc_stress) in [(&[][..], false), (&[][..], true), (&["--step-fuel", "13"][..], false)] {
        let mut cmd = Command::new(&bin);
        cmd.args(args);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

/// Wave 6 (`LLP 0007.008`): AOT inline `CELL_ARRAY` `GetByVal` probe under `compact_ics`
/// (packed SmallValue, packed doubles, holes, negative/OOB/float indices, TypedArray fallback)
/// and top-level 1-arg `String.prototype.indexOf`/`includes` (ASCII, old-space/marked strings,
/// empty needle, UTF-16 fallback, 2-arg fallback) under UBSan + GC stress + step-fuel.
#[test]
fn aot_compact_getbyval_array_and_string_indexof_includes_ubsan() {
    let (dir, rt) = (TempDir::new("w6_gbv_idx"), ensure_aot_rt_lib());
    let src = r##"
function scanBatch(objs, nums, holey, ta, paths) {
    let acc = 0;
    for (let i = 0; i < objs.length; i++) {
        const o = objs[i];
        acc += o.v;
    }
    for (let i = 0; i < nums.length; i++) {
        acc += nums[i];
    }
    // Holey array, negative, OOB, and fractional indices must bail out soundly.
    let holeSum = 0;
    for (let i = -1; i <= holey.length; i++) {
        const v = holey[i];
        holeSum += v === undefined ? 100 : v;
    }
    const frac = nums[1.5] === undefined ? 1 : 0;
    // TypedArray GetByVal must fall back cleanly.
    let taSum = 0;
    for (let i = 0; i < ta.length; i++) taSum += ta[i];
    // 1-arg String.prototype.indexOf / includes + fallbacks (empty, OOB, UTF-16, 2-arg, coerced)
    // (Enough branches to trigger `compact_ics` and exercise Wave 6's inline `CELL_ARRAY` GetByVal probe!)
    let strScore = 0;
    for (let i = 0; i < paths.length; i++) {
        const p = paths[i];
        if (p.indexOf("token=") >= 0) strScore += 10;
        if (p.includes("admin")) strScore += 3;
        if (p.indexOf("") === 0) strScore += 1;
        if (p.includes("not-present-anywhere-at-all-xyz")) strScore += 1000;
        if (p.indexOf("a", 2) >= 2) strScore += 2;
        if (p.indexOf(42) >= 0) strScore += 7;
        if (p.includes("v1")) strScore += 1;
        else if (p.includes("health")) strScore += 1;
        else if (p.includes("panel")) strScore += 1;
        else if (p.includes("42")) strScore += 1;
        else if (p.includes("users")) strScore += 1;
        else if (p.includes("api")) strScore += 1;
        else if (p.includes("xyz")) strScore += 1;
        else if (p.includes("abc")) strScore += 1;
    }
    const u16 = "hi\uD83D\uDE80token=ok";
    const u16Hit = u16.indexOf("token=") + (u16.includes("\uD83D\uDE80") ? 100 : 0);
    return [Math.round(acc * 10), holeSum, frac, taSum, strScore, u16Hit].join("|");
}

const objs = [];
const nums = [];
for (let i = 0; i < 40; i++) {
    objs.push({ v: i + 1 });
    nums.push(i * 0.5);
}
const holey = [1, , 3, , 5];
const ta = new Uint16Array([10, 20, 30, 40]);
const paths = [
    "/api/v1/users?token=abc42",
    "/admin/panel",
    "/health",
    "/api/42/admin?token=xyz",
    "a",
];
// Allocate churn to exercise GC/marking before calling scanBatch
let churn = [];
for (let k = 0; k < 200; k++) churn.push("str_" + k);
print(scanBatch(objs, nums, holey, ta, paths) + "|" + churn.length);
"##;
    let ibc = compile_js(src);
    let c_src = ibex_aot::emit_c_module(&ibc).expect("emit_c_module failed");
    assert!(
        c_src.contains("_gbv_hit"),
        "expected Wave 6 inline CELL_ARRAY GetByVal probe (`_gbv_hit`) in emitted C"
    );

    let (interp_out, _) = run_interpreted(&ibc);
    let bin = dir.path().join("w6_gbv_idx_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    for (args, gc_stress) in [(&[][..], false), (&[][..], true), (&["--step-fuel", "11"][..], false)] {
        let mut cmd = Command::new(&bin);
        cmd.args(args);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

/// Wave 8 (`LLP 0007.010`): AOT `PIC_PROTO_GETTER` on `CellKind::NativeFn` getters
/// (`RegExp.prototype.source` / `.flags`) + prototype override invalidation under UBSan + `GC_STRESS`.
#[test]
fn aot_native_getter_pic_and_override_invalidation_ubsan() {
    let (dir, rt) = (TempDir::new("w8_native_getter_pic"), ensure_aot_rt_lib());
    let src = r##"
class MyRE extends RegExp {}
function readGetters(list) {
    let acc = "";
    for (let i = 0; i < list.length; i++) {
        const r = list[i];
        acc += r.source + ":" + r.flags + "|";
        if (i === 4) {
            Object.defineProperty(MyRE.prototype, "flags", { get() { return "OVR"; }, configurable: true });
            acc += r.flags + "!";
            delete MyRE.prototype.flags;
        }
    }
    return acc;
}
const arr = [new MyRE("foo", "g"), new MyRE("bar", "i"), new MyRE("baz", "m"), new MyRE("qux", "gi"), new MyRE("hit", "s"), new MyRE("end", "u")];
print(readGetters(arr));
"##;
    let ibc = compile_js(src);
    let (interp_out, _) = run_interpreted(&ibc);
    let bin = dir.path().join("w8_native_getter_pic_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    for (args, gc_stress) in [(&[][..], false), (&[][..], true), (&["--step-fuel", "11"][..], false)] {
        let mut cmd = Command::new(&bin);
        cmd.args(args);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

/// Wave 22 (`LLP 0007.023`): AOT `inline_prim_to_f64` in `OP_ADD`/`OP_SUB`/`to_num` +
/// inline 2/3-arg `Math.min`/`Math.max` (including `-0.0` and `NaN`) under UBSan + `GC_STRESS`.
#[test]
fn aot_prim_to_f64_and_math_min_max_ubsan() {
    let (dir, rt) = (TempDir::new("w22_prim_math"), ensure_aot_rt_lib());
    let src = r##"
function levStep(a, b) {
    let acc = 0;
    for (let i = 0; i < a.length; i++) {
        for (let j = 0; j < b.length; j++) {
            const diff = a.charCodeAt(i) !== b.charCodeAt(j);
            const rpl = acc + +diff;
            const del = acc + 1;
            const ins = acc + 2;
            acc = Math.min(rpl, del, ins);
        }
    }
    return acc;
}
function edgeCases(t, f, n, u) {
    return [
        t + 1, f + 2, n + 3, Number.isNaN(u + 1),
        t - f, n - t, "s" + t,
        Math.min(5, 2), Math.max(5, 8),
        Math.min(3, 1, 2), Math.max(1, 3, 2),
        Object.is(Math.min(0, -0), -0),
        Object.is(Math.max(-0, 0), 0),
        Number.isNaN(Math.min(1, NaN, 2)),
        Number.isNaN(Math.max(1, 2, NaN)),
    ].join(",");
}
print(levStep("kitten", "sitting") + "|" + edgeCases(true, false, null, undefined));
"##;
    let ibc = compile_js(src);
    let (interp_out, _) = run_interpreted(&ibc);
    let bin = dir.path().join("w22_prim_math_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    for (args, gc_stress) in [(&[][..], false), (&[][..], true), (&["--step-fuel", "17"][..], false)] {
        let mut cmd = Command::new(&bin);
        cmd.args(args);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

/// Regression: `plan_selective_aot` must skip oversized candidates rather than breaking out of
/// the hottest-first packing loop and wasting the remaining `__TEXT` budget.
#[test]
fn aot_select_packer_skips_oversized_candidate() {
    let mut big_body = String::from("let s = n;\n");
    for i in 0..80 {
        big_body.push_str(&format!(
            "if ((s & {}) === 0) s = (s + {}.1 + n * 0.5) | 0; else s = (s - {}) ^ {};\n",
            (i & 15) + 1,
            i,
            i + 3,
            i * 7 + 1
        ));
    }
    big_body.push_str("return s;\n");
    let src = format!(
        "function tinyHot(n) {{ return n + 1; }}\n\
         function hugeMid(n) {{\n{big_body}}}\n\
         function tinyTail(n) {{ return n * 2 + 3; }}\n\
         print(tinyHot(5) + hugeMid(7) + tinyTail(9));\n"
    );
    let ibc = compile_js(&src);
    let manifest = ibex_aot::parse_selection_manifest(
        r#"{"hot":[{"name":"tinyHot","weight":1000},{"name":"hugeMid","weight":500},{"name":"tinyTail","weight":100}]}"#,
    )
    .unwrap();
    let opts = CompileAotOptions {
        rt_lib_path: Some(ensure_aot_rt_lib()),
        ..Default::default()
    };
    let uncapped = ibex_aot::plan_selective_aot(
        &ibc,
        Some(&manifest),
        None,
        &opts,
        &ibex_aot::EmitOptions::default(),
    )
    .unwrap();
    let sz_hot = uncapped.entries.iter().find(|e| e.name == "tinyHot").unwrap().text_bytes;
    let sz_huge = uncapped.entries.iter().find(|e| e.name == "hugeMid").unwrap().text_bytes;
    let sz_tail = uncapped.entries.iter().find(|e| e.name == "tinyTail").unwrap().text_bytes;
    assert!(
        sz_huge > sz_hot + sz_tail + 4096,
        "test setup expects hugeMid ({sz_huge}B) >> tinyHot ({sz_hot}B) + tinyTail ({sz_tail}B)"
    );
    // Pick a budget strictly above tinyHot + tinyTail + other_text_bytes, and strictly below tinyHot + hugeMid.
    let need_both_tiny = uncapped.other_text_bytes + sz_hot + sz_tail + 2048;
    let budget_kb = need_both_tiny.div_ceil(1024);
    assert!(
        budget_kb * 1024 < sz_hot + sz_huge,
        "test setup expects budget ({}B) < tinyHot + hugeMid ({}B)",
        budget_kb * 1024,
        sz_hot + sz_huge
    );
    let packed = ibex_aot::plan_selective_aot(
        &ibc,
        Some(&manifest),
        Some(budget_kb),
        &opts,
        &ibex_aot::EmitOptions::default(),
    )
    .unwrap();
    assert!(packed.total_text_bytes <= budget_kb * 1024);
    assert!(packed.entries.iter().any(|e| e.name == "tinyHot" && e.compiled));
    assert!(packed.entries.iter().any(|e| e.name == "hugeMid" && !e.compiled));
    assert!(
        packed.entries.iter().any(|e| e.name == "tinyTail" && e.compiled),
        "oversized hugeMid must be skipped so tinyTail still packs within budget"
    );
}
