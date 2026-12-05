//! End-to-end Exact3 full-stack integration test & micro-benchmark:
//! - Multi-file TypeScript app (`types.ts` + `transform.ts` + `app.ts`) compiled via `ibex-compile`
//! - Strict OCap lockdown (`VmConfig { lockdown: true, .. }`) + `ibex-web-core` (`URL`, `TextEncoder`, `TextDecoder`)
//! - Zero-copy `ibex-seam` (`register_record_shape`, `push_rows_array_with`, `end_seam_turn`, `read_record_row`, `as_bytes`)
//! - IBS0 launch snapshot (`export_snapshot` -> `Vm::from_snapshot`) AND `RealmTemplate` zero-mmap pooled turn resets

use ibex_compile::{CompileOptions, compile_file};
use ibex_seam::{
    ContractShape, ContractValue, as_bytes, end_seam_turn, get_plain_prop, push_rows_array_with,
    read_record_row, register_record_shape,
};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};
use std::path::PathBuf;
use std::time::Instant;

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let id = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("ibex-exact3-{}-{tag}-{id}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn exact3_multifile_ts_seam_webcore_snapshot_and_realm_template_e2e() {
    let dir = TempDir::new("fullstack");
    std::fs::write(
        dir.0.join("types.ts"),
        r#"
export interface FeedItem {
  id: number;
  url: string;
  tag: string;
  score: number;
  active: boolean;
}

export interface RankedSummary {
  total: number;
  matched: number;
  scoreSum: number;
  hostSummary: string;
}
"#,
    )
    .unwrap();

    std::fs::write(
        dir.0.join("transform.ts"),
        r#"
import type { FeedItem, RankedSummary } from "./types.ts";

const enc = new TextEncoder();
const dec = new TextDecoder();

export function rankBatch(items: FeedItem[], minScore: number): {
  summary: RankedSummary;
  digest: Uint8Array;
} {
  let matched = 0;
  let scoreSum = 0;
  let lastHost = "";
  for (let i = 0; i < items.length; i++) {
    const it = items[i];
    if (!it.active || it.score < minScore) continue;
    const u = new URL(it.url);
    const v = u.searchParams.get("v") || "0";
    matched++;
    scoreSum += it.score + Number(v);
    lastHost = u.hostname + ":" + it.tag;
  }
  const digest = enc.encode(matched + "|" + scoreSum + "|" + lastHost);
  const roundtrip = dec.decode(digest);
  return {
    summary: {
      total: items.length,
      matched,
      scoreSum,
      hostSummary: roundtrip,
    },
    digest,
  };
}
"#,
    )
    .unwrap();

    let app_path = dir.0.join("app.ts");
    std::fs::write(
        &app_path,
        r#"
import { rankBatch } from "./transform.ts";
import type { FeedItem } from "./types.ts";

let turnCounter = 0;

globalThis.exact3HandleTurn = function (items: FeedItem[], minScore: number) {
  turnCounter++;
  const res = rankBatch(items, minScore);
  return {
    total: res.summary.total,
    matched: res.summary.matched,
    scoreSum: res.summary.scoreSum,
    hostSummary: res.summary.hostSummary,
    digest: res.digest,
    turnCounter,
    protoFrozen: Object.isFrozen(Object.prototype),
  };
};
"#,
    )
    .unwrap();

    let t_compile = Instant::now();
    let ibc = compile_file(
        &app_path.canonicalize().unwrap(),
        &CompileOptions {
            is_typescript: true,
            ..Default::default()
        },
    )
    .expect("multi-file TS compilation failed");
    let compile_us = t_compile.elapsed().as_micros();

    // 1. Build a locked-down realm with ibex-web-core + our compiled TS app, then snapshot it!
    let mut base_vm = Vm::new(VmConfig {
        lockdown: true,
        ..VmConfig::default()
    })
    .expect("vm init");
    ibex_web_core::install(&mut base_vm).expect("web-core install");
    base_vm.run_module(ibc).expect("run app module");
    base_vm.drain_microtasks().expect("drain");

    let snap_bytes = base_vm.save_snapshot().expect("save IBS0 snapshot");
    let template = base_vm.capture_realm_template().expect("capture_realm_template");

    // 2. Cold-boot a brand-new VM from the IBS0 launch snapshot and verify zero-copy seam turn!
    let t_snap = Instant::now();
    let mut vm = Vm::from_snapshot_with_natives(
        &snap_bytes,
        64 * 1024 * 1024,
        ibex_web_core::snapshot_natives(),
    )
    .expect("from_snapshot_with_natives");
    let snap_boot_us = t_snap.elapsed().as_micros();

    let in_fields = [
        ("id".to_owned(), ContractShape::Number),
        ("url".to_owned(), ContractShape::String),
        ("tag".to_owned(), ContractShape::String),
        ("score".to_owned(), ContractShape::Number),
        ("active".to_owned(), ContractShape::Bool),
    ];
    let out_fields = [
        ("total".to_owned(), ContractShape::Number),
        ("matched".to_owned(), ContractShape::Number),
        ("scoreSum".to_owned(), ContractShape::Number),
        ("hostSummary".to_owned(), ContractShape::String),
        ("turnCounter".to_owned(), ContractShape::Number),
        ("protoFrozen".to_owned(), ContractShape::Bool),
    ];

    let in_reg = register_record_shape(&mut vm, &in_fields);
    let out_reg = register_record_shape(&mut vm, &out_fields);

    let n_rows = 256usize;
    let urls: Vec<String> = (0..n_rows)
        .map(|i| format!("https://api.expo.dev/v1/feed/{i}?v={}", i % 5))
        .collect();
    let tags = ["news", "release", "perf", "security"];

    let t_seam = Instant::now();
    let arr_val = push_rows_array_with(&mut vm, &in_reg, n_rows, |i, w| {
        w.set_f64(0, i as f64)?;
        w.set_str_copied(1, &urls[i])?;
        w.set_str_copied(2, tags[i & 3])?;
        w.set_f64(3, ((i * 17) % 100) as f64)?;
        w.set_bool(4, (i & 1) == 0);
        Ok(())
    })
    .expect("push_rows_array_with");
    let r_arr = vm.push_root(arr_val);
    let handler = vm.get_global("exact3HandleTurn");
    let arr_live = vm.root_at(r_arr);
    let res = vm
        .call_value(handler, Value::UNDEFINED, &[arr_live, Value::from_f64(50.0)])
        .expect("exact3HandleTurn");
    vm.pop_roots(r_arr);
    let r_res = vm.push_root(res);
    end_seam_turn(&mut vm).expect("end_seam_turn");
    let seam_us = t_seam.elapsed().as_micros();

    let res_live = vm.root_at(r_res);
    let row = read_record_row(&mut vm, &out_reg, res_live).expect("read_record_row");
    let digest_val = get_plain_prop(&mut vm, res_live, "digest").expect("digest prop");
    let digest_bytes = as_bytes(&vm, digest_val).expect("zero-copy Uint8Array bytes");

    let mut exp_matched = 0usize;
    let mut exp_sum = 0usize;
    let mut exp_last = String::new();
    for i in 0..n_rows {
        let active = (i & 1) == 0;
        let score = (i * 17) % 100;
        if active && score >= 50 {
            exp_matched += 1;
            exp_sum += score + (i % 5);
            exp_last = format!("api.expo.dev:{}", tags[i & 3]);
        }
    }
    let exp_summary = format!("{exp_matched}|{exp_sum}|{exp_last}");
    assert_eq!(row[0], ContractValue::Number(n_rows as f64));
    assert_eq!(row[1], ContractValue::Number(exp_matched as f64));
    assert_eq!(row[2], ContractValue::Number(exp_sum as f64));
    assert_eq!(row[3], ContractValue::String(exp_summary.clone()));
    assert_eq!(row[4], ContractValue::Number(1.0));
    assert_eq!(row[5], ContractValue::Bool(true));
    assert_eq!(digest_bytes, exp_summary.as_bytes());
    vm.pop_roots(r_res);

    // 3. RealmTemplate zero-mmap pooled resets: 10 turns must isolate `turnCounter === 1` every time!
    let mut pooled = Vm::new(VmConfig {
        lockdown: true,
        ..VmConfig::default()
    })
    .expect("pooled vm");
    let mut reset_times_us = Vec::with_capacity(10);
    for _ in 0..10 {
        let t0 = Instant::now();
        pooled.reset_from_template(&template).expect("reset_from_template");
        reset_times_us.push(t0.elapsed().as_micros());
        let in_r = register_record_shape(&mut pooled, &in_fields);
        let out_r = register_record_shape(&mut pooled, &out_fields);
        let batch = push_rows_array_with(&mut pooled, &in_r, 8, |i, w| {
            w.set_f64(0, i as f64)?;
            w.set_str_copied(1, &urls[i])?;
            w.set_str_copied(2, tags[i & 3])?;
            w.set_f64(3, 80.0)?;
            w.set_bool(4, true);
            Ok(())
        })
        .unwrap();
        let rb = pooled.push_root(batch);
        let h = pooled.get_global("exact3HandleTurn");
        let bl = pooled.root_at(rb);
        let rv = pooled.call_value(h, Value::UNDEFINED, &[bl, Value::from_f64(50.0)]).unwrap();
        pooled.pop_roots(rb);
        let rr = pooled.push_root(rv);
        end_seam_turn(&mut pooled).unwrap();
        let r_live = pooled.root_at(rr);
        let out_row = read_record_row(&mut pooled, &out_r, r_live).unwrap();
        assert_eq!(out_row[1], ContractValue::Number(8.0));
        assert_eq!(out_row[4], ContractValue::Number(1.0), "turnCounter must reset to 1 across RealmTemplate resets");
        assert_eq!(out_row[5], ContractValue::Bool(true));
        pooled.pop_roots(rr);
    }

    reset_times_us.sort();
    eprintln!(
        "Exact3 full-stack E2E: ts_compile={}us, ibs0_boot={}us, seam_256rows={}us, template_reset_med={}us, snap_bytes={}",
        compile_us,
        snap_boot_us,
        seam_us,
        reset_times_us[reset_times_us.len() / 2],
        snap_bytes.len(),
    );
}
