//! Head-to-head Rust-embedding benchmark:
//! In-process `IbexHost` (`ibex-seam` zero-JSON records + zero-copy `Arc<[u8]>` + `RealmTemplate`)
//! vs. `scriptc 0.5.1` / `bun` / `node` subprocess + JSON / stdin pipe.

use ibex_seam::{IbexHost, ibex_record};
use ibex_vm::VmConfig;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::time::Instant;

ibex_record! {
    #[derive(Clone, Debug, PartialEq)]
    struct OrderRow {
        id: i32,
        price: f64,
        qty: i32,
        active: bool,
        region: String,
    }
}

impl serde::Serialize for OrderRow {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let mut st = s.serialize_struct("OrderRow", 5)?;
        st.serialize_field("id", &self.id)?;
        st.serialize_field("price", &self.price)?;
        st.serialize_field("qty", &self.qty)?;
        st.serialize_field("active", &self.active)?;
        st.serialize_field("region", &self.region)?;
        st.end()
    }
}

impl<'de> serde::Deserialize<'de> for OrderRow {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> serde::de::Visitor<'de> for V {
            type Value = OrderRow;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("OrderRow map")
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> Result<Self::Value, A::Error> {
                let (mut id, mut price, mut qty, mut active, mut region) =
                    (0i32, 0.0f64, 0i32, false, String::new());
                while let Some(k) = map.next_key::<String>()? {
                    match k.as_str() {
                        "id" => id = map.next_value()?,
                        "price" => price = map.next_value()?,
                        "qty" => qty = map.next_value()?,
                        "active" => active = map.next_value()?,
                        "region" => region = map.next_value()?,
                        _ => {
                            let _: serde::de::IgnoredAny = map.next_value()?;
                        }
                    }
                }
                Ok(OrderRow { id, price, qty, active, region })
            }
        }
        d.deserialize_map(V)
    }
}

fn median_ms(mut samples: Vec<f64>) -> f64 {
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    samples[samples.len() / 2]
}

fn make_rows(n: usize) -> Vec<OrderRow> {
    const REGIONS: [&str; 4] = ["us-west", "us-east", "eu-west", "ap-south"];
    (0..n)
        .map(|i| OrderRow {
            id: i as i32,
            price: ((i * 37) % 1000) as f64 + 0.5,
            qty: ((i & 7) + 1) as i32,
            active: (i & 1) == 0,
            region: REGIONS[i & 3].to_owned(),
        })
        .collect()
}

fn encode_rows_json(rows: &[OrderRow]) -> Vec<u8> {
    use std::fmt::Write as _;
    let mut s = String::with_capacity(rows.len() * 64);
    s.push('[');
    for (i, r) in rows.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        let _ = write!(
            s,
            "{{\"id\":{},\"price\":{},\"qty\":{},\"active\":{},\"region\":\"{}\"}}",
            r.id, r.price, r.qty, r.active, r.region
        );
    }
    s.push(']');
    s.into_bytes()
}

/// Fast streaming JSON decoder for `OrderRow[]` (avoids needing `serde_json` dependency).
fn decode_rows_json(bytes: &[u8]) -> Vec<OrderRow> {
    let s = std::str::from_utf8(bytes).unwrap();
    let mut out = Vec::with_capacity(5000);
    let mut pos = 0usize;
    let b = s.as_bytes();
    while let Some(rel) = s[pos..].find("{\"id\":") {
        let i0 = pos + rel + 6;
        let c1 = i0 + s[i0..].find(",\"price\":").unwrap();
        let id: i32 = s[i0..c1].parse().unwrap();
        let p0 = c1 + 9;
        let c2 = p0 + s[p0..].find(",\"qty\":").unwrap();
        let price: f64 = s[p0..c2].parse().unwrap();
        let q0 = c2 + 7;
        let c3 = q0 + s[q0..].find(",\"active\":").unwrap();
        let qty: i32 = s[q0..c3].parse().unwrap();
        let a0 = c3 + 10;
        let c4 = a0 + s[a0..].find(",\"region\":\"").unwrap();
        let active = &s[a0..c4] == "true";
        let r0 = c4 + 11;
        let mut r1 = r0;
        while r1 < b.len() && b[r1] != b'"' {
            r1 += 1;
        }
        let region = s[r0..r1].to_owned();
        out.push(OrderRow { id, price, qty, active, region });
        pos = r1 + 1;
    }
    out
}

fn run_subprocess_pipe(cmd: &str, args: &[&str], stdin_bytes: &[u8]) -> Result<Vec<u8>, String> {
    let mut child = Command::new(cmd)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn {cmd}: {e}"))?;
    {
        let mut stdin = child.stdin.take().unwrap();
        stdin
            .write_all(stdin_bytes)
            .map_err(|e| format!("write {cmd}: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("wait {cmd}: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{cmd} failed ({}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(out.stdout)
}

fn main() {
    let scriptc_bin = "/tmp/scriptc-bench/node_modules/.bin/scriptc";
    let has_scriptc = Path::new(scriptc_bin).exists();
    let work_dir = Path::new("/tmp/ibex3_embed_bench");
    let _ = std::fs::create_dir_all(work_dir);

    // =========================================================================
    // SCENARIO 1: 10,000 typed Rust OrderRow structs -> TS transform -> Vec<OrderRow>
    // =========================================================================
    let rows = make_rows(10_000);
    let ts_rows = r#"
        interface OrderRow {
            id: number;
            price: number;
            qty: number;
            active: boolean;
            region: string;
        }
        function filterAndReprice(rows: OrderRow[]): OrderRow[] {
            const out: OrderRow[] = [];
            for (let i = 0; i < rows.length; i++) {
                const r = rows[i];
                if (r.active) {
                    out.push({
                        id: r.id,
                        price: r.price * 1.1,
                        qty: r.qty,
                        active: r.active,
                        region: r.region,
                    });
                }
            }
            return out;
        }
    "#;
    let make_cfg = || VmConfig {
        max_heap_bytes: 64 * 1024 * 1024,
        ..Default::default()
    };
    let mut host = IbexHost::from_ts(ts_rows, make_cfg()).unwrap();
    // Warm shapes & caches once
    let expected: Vec<OrderRow> = host.call_records("filterAndReprice", &rows).unwrap();
    assert_eq!(expected.len(), 5_000);

    let mut ibex_rec_ms = Vec::new();
    for _ in 0..7 {
        let t0 = Instant::now();
        let out: Vec<OrderRow> = host.call_records("filterAndReprice", &rows).unwrap();
        ibex_rec_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
        assert_eq!(out.len(), expected.len());
    }
    let mut ibex_serde_ms = Vec::new();
    for _ in 0..7 {
        let t0 = Instant::now();
        let out: Vec<OrderRow> = host.call_serde("filterAndReprice", &rows).unwrap();
        ibex_serde_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
        assert_eq!(out.len(), expected.len());
    }

    // Build equivalent scriptc/node/bun stdin->stdout JSON worker
    let ts_rows_cli = work_dir.join("rows_cli.ts");
    let ts_rows_cli_src = format!(
        r#"import * as fs from "node:fs";
{ts_rows}
const raw = fs.readFileSync(0, "utf8");
const input: OrderRow[] = JSON.parse(raw);
const out = filterAndReprice(input);
process.stdout.write(JSON.stringify(out));
"#
    );
    std::fs::write(&ts_rows_cli, &ts_rows_cli_src).unwrap();
    let sc_rows_exe = work_dir.join("rows_sc");
    let sc_rows_ok = has_scriptc
        && Command::new(scriptc_bin)
            .args([
                "build",
                ts_rows_cli.to_str().unwrap(),
                "-o",
                sc_rows_exe.to_str().unwrap(),
                "--optimization",
                "speed",
                "--strip",
            ])
            .output()
            .is_ok_and(|o| o.status.success());

    let mut sc_rows_ms = None;
    if sc_rows_ok {
        let mut samples = Vec::new();
        for _ in 0..5 {
            let t0 = Instant::now();
            let json_in = encode_rows_json(&rows);
            let stdout = run_subprocess_pipe(sc_rows_exe.to_str().unwrap(), &[], &json_in).unwrap();
            let out: Vec<OrderRow> = decode_rows_json(&stdout);
            samples.push(t0.elapsed().as_secs_f64() * 1000.0);
            assert_eq!(out.len(), expected.len());
        }
        sc_rows_ms = Some(median_ms(samples));
    }

    let mut node_rows_samples = Vec::new();
    for _ in 0..3 {
        let t0 = Instant::now();
        let json_in = encode_rows_json(&rows);
        let stdout =
            run_subprocess_pipe("node", &[ts_rows_cli.to_str().unwrap()], &json_in).unwrap();
        let out: Vec<OrderRow> = decode_rows_json(&stdout);
        node_rows_samples.push(t0.elapsed().as_secs_f64() * 1000.0);
        assert_eq!(out.len(), expected.len());
    }
    let mut bun_rows_samples = Vec::new();
    for _ in 0..3 {
        let t0 = Instant::now();
        let json_in = encode_rows_json(&rows);
        let stdout =
            run_subprocess_pipe("bun", &[ts_rows_cli.to_str().unwrap()], &json_in).unwrap();
        let out: Vec<OrderRow> = decode_rows_json(&stdout);
        bun_rows_samples.push(t0.elapsed().as_secs_f64() * 1000.0);
        assert_eq!(out.len(), expected.len());
    }

    // =========================================================================
    // SCENARIO 2: 16 MiB Rust Arc<[u8]> -> JS Uint8Array checksum (zero-copy!)
    // =========================================================================
    let big_bytes: Arc<[u8]> = Arc::from(vec![3u8; 16 * 1024 * 1024]);
    let ts_bytes = r#"
        function sampleChecksum(buf: Uint8Array): number {
            let s = 0;
            // Strided 64-byte sample across entire 16 MiB buffer (isolates handoff/copy cost)
            for (let i = 0; i < buf.length; i += 64) s += buf[i];
            return s;
        }
    "#;
    let mut host_b = IbexHost::from_ts(ts_bytes, make_cfg()).unwrap();
    let expected_sum = (16 * 1024 * 1024 / 64) as f64 * 3.0;
    let mut ibex_zc_ms = Vec::new();
    for _ in 0..7 {
        let t0 = Instant::now();
        let v = host_b
            .call_with_shared_bytes("sampleChecksum", Arc::clone(&big_bytes))
            .unwrap();
        ibex_zc_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
        assert_eq!(v.as_f64(), Some(expected_sum));
    }
    let mut ibex_copy_ms = Vec::new();
    for _ in 0..7 {
        let t0 = Instant::now();
        let v = host_b
            .call_with_bytes("sampleChecksum", &big_bytes)
            .unwrap();
        ibex_copy_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
        assert_eq!(v.as_f64(), Some(expected_sum));
    }

    let ts_bytes_cli = work_dir.join("bytes_cli.ts");
    std::fs::write(
        &ts_bytes_cli,
        format!(
            r#"import * as fs from "node:fs";
{ts_bytes}
const raw = fs.readFileSync(0);
const u8 = new Uint8Array(raw.buffer, raw.byteOffset, raw.byteLength);
process.stdout.write(String(sampleChecksum(u8)));
"#
        ),
    )
    .unwrap();
    let sc_bytes_exe = work_dir.join("bytes_sc");
    let sc_bytes_ok = has_scriptc
        && Command::new(scriptc_bin)
            .args([
                "build",
                ts_bytes_cli.to_str().unwrap(),
                "-o",
                sc_bytes_exe.to_str().unwrap(),
                "--optimization",
                "speed",
                "--strip",
            ])
            .output()
            .is_ok_and(|o| o.status.success());

    let mut sc_bytes_ms = None;
    if sc_bytes_ok {
        let mut samples = Vec::new();
        for _ in 0..5 {
            let t0 = Instant::now();
            let stdout = run_subprocess_pipe(sc_bytes_exe.to_str().unwrap(), &[], &big_bytes).unwrap();
            let s = String::from_utf8_lossy(&stdout).trim().parse::<f64>().unwrap();
            samples.push(t0.elapsed().as_secs_f64() * 1000.0);
            assert_eq!(s, expected_sum);
        }
        sc_bytes_ms = Some(median_ms(samples));
    }

    // =========================================================================
    // SCENARIO 3: Isolated sandboxed turns/sec (RealmTemplate reset vs fresh proc)
    // =========================================================================
    let ts_turn = r#"
        let state = 10;
        function handleTurn(x: number): number {
            state += x;
            return state * 2;
        }
    "#;
    let mut host_t = IbexHost::from_ts(ts_turn, VmConfig::default()).unwrap();
    let tmpl = host_t.snapshot_template().unwrap();
    let n_turns = 1_000usize;
    let t0 = Instant::now();
    for i in 0..n_turns {
        host_t.reset(&tmpl).unwrap();
        let out = host_t.call_f64("handleTurn", &[(i & 7) as f64]).unwrap();
        assert_eq!(out, (10 + (i & 7)) as f64 * 2.0);
    }
    let ibex_turns_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let ibex_per_turn_us = (ibex_turns_ms * 1000.0) / n_turns as f64;
    let ibex_turns_per_sec = (n_turns as f64) / (ibex_turns_ms / 1000.0);

    let ts_turn_cli = work_dir.join("turn_cli.ts");
    std::fs::write(
        &ts_turn_cli,
        r#"let state = 10;
function handleTurn(x: number): number { state += x; return state * 2; }
console.log(handleTurn(3));
"#,
    )
    .unwrap();
    let sc_turn_exe = work_dir.join("turn_sc");
    let sc_turn_ok = has_scriptc
        && Command::new(scriptc_bin)
            .args([
                "build",
                ts_turn_cli.to_str().unwrap(),
                "-o",
                sc_turn_exe.to_str().unwrap(),
                "--optimization",
                "speed",
                "--strip",
            ])
            .output()
            .is_ok_and(|o| o.status.success());

    let mut sc_per_turn_us = None;
    let mut sc_turns_per_sec = None;
    if sc_turn_ok {
        let m = 25usize;
        let t0 = Instant::now();
        for _ in 0..m {
            let out = Command::new(&sc_turn_exe).output().unwrap();
            assert!(out.status.success());
            assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "26");
        }
        let dt_ms = t0.elapsed().as_secs_f64() * 1000.0;
        sc_per_turn_us = Some((dt_ms * 1000.0) / m as f64);
        sc_turns_per_sec = Some((m as f64) / (dt_ms / 1000.0));
    }

    println!("=== RUST-EMBEDDING HEAD-TO-HEAD BENCHMARK ===");
    println!("1. 10,000 typed OrderRow structs (Rust -> TS -> Rust):");
    println!("   ibex3 (IbexHost::call_records, zero-JSON) : {:.2} ms", median_ms(ibex_rec_ms));
    println!("   ibex3 (IbexHost::call_serde, zero-JSON)   : {:.2} ms", median_ms(ibex_serde_ms));
    if let Some(ms) = sc_rows_ms {
        println!("   scriptc 0.5.1 (subprocess + JSON pipe)    : {:.2} ms", ms);
    } else {
        println!("   scriptc 0.5.1 (subprocess + JSON pipe)    : BUILD FAILED / N/A");
    }
    println!("   bun (subprocess + JSON pipe)              : {:.2} ms", median_ms(bun_rows_samples));
    println!("   node (subprocess + JSON pipe)             : {:.2} ms", median_ms(node_rows_samples));

    println!("\n2. 16 MiB binary buffer handoff (Rust Arc<[u8]> -> JS Uint8Array):");
    println!("   ibex3 (call_with_shared_bytes, ZERO-COPY) : {:.2} ms", median_ms(ibex_zc_ms));
    println!("   ibex3 (call_with_bytes, owned copy)       : {:.2} ms", median_ms(ibex_copy_ms));
    if let Some(ms) = sc_bytes_ms {
        println!("   scriptc 0.5.1 (subprocess + raw pipe)     : {:.2} ms", ms);
    } else {
        println!("   scriptc 0.5.1 (subprocess + raw pipe)     : BUILD FAILED / N/A");
    }

    println!("\n3. Isolated multi-tenant turns/sec (state reset per turn):");
    println!(
        "   ibex3 (RealmTemplate reset + call_f64)    : {:.1} us/turn ({:.0} turns/sec)",
        ibex_per_turn_us, ibex_turns_per_sec
    );
    if let (Some(us), Some(tps)) = (sc_per_turn_us, sc_turns_per_sec) {
        println!(
            "   scriptc 0.5.1 (fresh process per turn)    : {:.1} us/turn ({:.0} turns/sec)",
            us, tps
        );
    }
}
