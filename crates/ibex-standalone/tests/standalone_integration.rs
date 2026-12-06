//! End-to-end integration tests for `ibex-standalone` (`LLP 0019`):
//! - Unified single-threaded `EventLoop` (real timers, `clearTimeout`, `.unref()`, async `spawn`)
//! - Tier 1 `fs` (faithful `err.code`, `mkdtempSync`, `readdirSync` `withFileTypes`/`recursive`, streams)
//! - `node:readline`, `node:querystring`, `node:assert.deepStrictEqual`, `node:zlib`, `node:crypto`
//! - `#[cfg(feature = "net")]` live local HTTP `fetch()` streaming + `AbortSignal`

use ibex_compile::{CompileOptions, compile_source};
use ibex_standalone::cli_host::{install_cli_host, set_embedded_vfs};
use ibex_standalone::trailer::{FLAG_WEB_FETCH, append_payload_with_vfs, read_embedded_payload};
use ibex_standalone::vfs::EmbeddedVfs;
use ibex_vm::{Vm, VmConfig};
use std::fs;

fn run_cli_js(src: &str, argv: Vec<String>) -> (String, i32) {
    let ibc = compile_source(
        src,
        &CompileOptions {
            filename: "test.mjs".to_string(),
            ..CompileOptions::default()
        },
    )
    .expect("compile_source failed");

    let cfg = VmConfig {
        lockdown: false,
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).expect("Vm::new failed");
    let handle = install_cli_host(&mut vm, argv, true, true).expect("install_cli_host failed");

    let _ = vm.run_module(ibc).expect("run_module failed");
    handle.run_until_idle(&mut vm).expect("run_until_idle failed");
    let val = vm.get_global("__test_out");
    let out = vm.format_value(val);
    let code = handle.exit_code(&mut vm);
    (out, code)
}

#[test]
fn cli_host_fs_errno_streams_timers_spawn_readline_zlib_crypto() {
    let tmp = std::env::temp_dir().join(format!("ibex-standalone-it-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let sample = tmp.join("hello.txt");

    let src = format!(
        r#"
const fs = globalThis.__ibex_node_modules["node:fs"];
const path = globalThis.__ibex_node_modules["node:path"];
const util = globalThis.__ibex_node_modules["node:util"];
const assert = globalThis.__ibex_node_modules["node:assert"];
const qs = globalThis.__ibex_node_modules["node:querystring"];
const zlib = globalThis.__ibex_node_modules["node:zlib"];
const crypto = globalThis.__ibex_node_modules["node:crypto"];
const cp = globalThis.__ibex_node_modules["node:child_process"];
const readline = globalThis.__ibex_node_modules["node:readline"];
const {{ Readable }} = globalThis.__ibex_node_modules["node:stream"];

// 1. Lockdown holds while process remains mutable
let lockedOk = false;
try {{ Object.prototype.polluted = 1; }} catch {{ lockedOk = true; }}
process.title = "ibex-it";
process.exitCode = 7;

// 2. Faithful Node err.code === 'ENOENT'
let enoentCode = "";
try {{ fs.readFileSync({missing_path:?}); }} catch (e) {{ enoentCode = e.code; }}

// 3. Buffer.indexOf + mkdtemp + readdir withFileTypes + streams
const dir = fs.mkdtempSync({tmp_prefix:?});
const file = path.join(dir, "hello.txt");
fs.writeFileSync(file, Buffer.from("line1\nline2\n", "utf8"));
const entries = fs.readdirSync(dir, {{ withFileTypes: true }});
const bufIdx = Buffer.from("abc\ndef").indexOf("\n");

// 4. node:zlib gzip/gunzip + deflate/inflate
const gz = zlib.gzipSync("hello zlib compression!");
const ungz = zlib.gunzipSync(gz).toString("utf8");
const def = zlib.deflateSync("deflate-test");
const inf = zlib.inflateSync(def).toString("utf8");

// 5. node:crypto SHA-256, HMAC, PBKDF2, HKDF, randomUUID, timingSafeEqual
const sha = crypto.createHash("sha256").update("abc").digest("hex");
const hmac = crypto.createHmac("sha256", "key").update("msg").digest("hex");
const uuid = crypto.randomUUID();
const eq = crypto.timingSafeEqual(Buffer.from("same"), Buffer.from("same"));
const pbk = crypto.pbkdf2Sync("pass", "salt", 10, 16, "sha256").length;
const hkd = new Uint8Array(crypto.hkdfSync("sha256", "ikm", "salt", "info", 16)).length;

// 6. querystring + real deepStrictEqual + parseArgs
const q = qs.parse("a=1&b=2&b=3");
assert.deepStrictEqual({{ x: [1, 2], m: new Map([["k", 3]]) }}, {{ x: [1, 2], m: new Map([["k", 3]]) }});
const parsed = util.parseArgs({{
  options: {{ port: {{ type: "string", short: "p" }} }},
  allowPositionals: true,
}});

// 7. Real EventLoop timers: cancelled timer never fires, unref'd long timer doesn't block exit
const events = [];
const cancelled = setTimeout(() => events.push("BAD"), 1);
clearTimeout(cancelled);
const unrefed = setTimeout(() => events.push("NEVER"), 60000);
unrefed.unref();

// 8. Real async child_process.spawn + readline over Readable stream
const rlLines = [];
const rl = readline.createInterface({{ input: Readable.from(["first\nsecond\nthird"]) }});
rl.on("line", (l) => rlLines.push(l));

const child = cp.spawn("cat", []);
let childOut = "";
child.stdout.setEncoding("utf8");
child.stdout.on("data", (d) => {{ childOut += d; }});
child.stdin.end("piped-async-ok");

setTimeout(() => {{
  events.push("TIMER_OK");
  globalThis.__test_out = JSON.stringify({{
    lockedOk,
    enoentCode,
    direntOk: entries.length === 1 && entries[0].name === "hello.txt" && entries[0].isFile(),
    bufIdx,
    ungz,
    inf,
    sha,
    hmacLen: hmac.length,
    uuidLen: uuid.length,
    eq,
    pbk,
    hkd,
    qB: q.b,
    port: parsed.values.port,
    events,
    rlLines,
    childOut,
  }});
  fs.rmSync(dir, {{ recursive: true, force: true }});
}}, 25);
"#,
        missing_path = sample.to_string_lossy(),
        tmp_prefix = tmp.join("sub-").to_string_lossy(),
    );

    let argv = vec![
        "ibex".to_string(),
        "test.mjs".to_string(),
        "-p".to_string(),
        "8080".to_string(),
        "input.md".to_string(),
    ];
    let (out, exit_code) = run_cli_js(&src, argv);
    assert_eq!(exit_code, 7);
    assert_eq!(
        out,
        r#"{"lockedOk":true,"enoentCode":"ENOENT","direntOk":true,"bufIdx":3,"ungz":"hello zlib compression!","inf":"deflate-test","sha":"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","hmacLen":64,"uuidLen":36,"eq":true,"pbk":16,"hkd":16,"qB":["2","3"],"port":"8080","events":["TIMER_OK"],"rlLines":["first","second","third"],"childOut":"piped-async-ok"}"#
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn trailer_append_and_read_compiled_ibc() {
    let tmp = std::env::temp_dir().join(format!("ibex-standalone-pkg-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let ibc = compile_source("1 + 2 + 3;", &CompileOptions::default()).unwrap();
    let fake_stub = tmp.join("stub");
    let out_bin = tmp.join("app");
    fs::write(&fake_stub, b"STUB_BYTES_PLACEHOLDER").unwrap();

    let mut vfs = EmbeddedVfs::new();
    vfs.insert_file("/$ibex/assets/hello.txt", b"embedded-vfs-ok".to_vec());
    vfs.insert_file("/$ibex/assets/sub/info.json", b"{\"v\":1}".to_vec());

    let stats = append_payload_with_vfs(&fake_stub, &out_bin, &ibc, Some(&vfs), true, FLAG_WEB_FETCH).unwrap();
    assert!(stats.final_binary_bytes > stats.stub_bytes);

    let embedded = read_embedded_payload(&out_bin).unwrap().unwrap();
    assert_eq!(embedded.ibc_bytes, ibc);
    assert_eq!(embedded.flags & FLAG_WEB_FETCH, FLAG_WEB_FETCH);
    assert_eq!(
        embedded.vfs.read_file("/$ibex/assets/hello.txt"),
        Some(&b"embedded-vfs-ok"[..])
    );

    // Verify transparent node:fs reads over EmbeddedVfs + fd API + zlib streams + keypress
    set_embedded_vfs(embedded.vfs);
    let fd_file = tmp.join("fd_test.bin");
    let src = format!(
        r#"
const fs = globalThis.__ibex_node_modules["node:fs"];
const zlib = globalThis.__ibex_node_modules["node:zlib"];
const readline = globalThis.__ibex_node_modules["node:readline"];
const {{ EventEmitter }} = globalThis.__ibex_node_modules["node:events"];

const vfsText = fs.readFileSync("/$ibex/assets/hello.txt", "utf8");
const vfsExists = fs.existsSync("/$ibex/assets/sub/info.json");
const vfsStat = fs.statSync("/$ibex/assets/hello.txt");
const vfsDir = fs.readdirSync("/$ibex/assets");

// File-descriptor API round-trip
const p = {fd_path:?};
const wfd = fs.openSync(p, "w");
const written = fs.writeSync(wfd, Buffer.from("fd-hello-world"));
const fst = fs.fstatSync(wfd);
fs.closeSync(wfd);
const rfd = fs.openSync(p, "r");
const rbuf = Buffer.alloc(14);
const nread = fs.readSync(rfd, rbuf, 0, 14, 0);
fs.closeSync(rfd);

// readline.emitKeypressEvents
const ee = new EventEmitter();
const keys = [];
readline.emitKeypressEvents(ee);
ee.on("keypress", (_ch, k) => keys.push(k.name + (k.ctrl ? "+ctrl" : "")));
ee.emit("data", "\x1b[A\x03a");

// zlib streaming createGzip -> createGunzip
const gz = zlib.createGzip();
const gunz = zlib.createGunzip();
gz.pipe(gunz);
const zchunks = [];
gunz.on("data", (c) => zchunks.push(c));
gunz.on("end", () => {{
  globalThis.__test_out = JSON.stringify({{
    vfsText,
    vfsExists,
    vfsSize: vfsStat.size,
    vfsDir,
    written,
    fstatSize: fst.size,
    nread,
    fdRead: rbuf.toString("utf8"),
    keys,
    zstream: Buffer.concat(zchunks).toString("utf8"),
  }});
}});
gz.end("streamed-gzip-payload");
"#,
        fd_path = fd_file.to_string_lossy()
    );
    let (out, code) = run_cli_js(&src, vec!["ibex".to_string(), "vfs.mjs".to_string()]);
    set_embedded_vfs(EmbeddedVfs::new());
    assert_eq!(code, 0);
    assert_eq!(
        out,
        r#"{"vfsText":"embedded-vfs-ok","vfsExists":true,"vfsSize":15,"vfsDir":["hello.txt","sub"],"written":14,"fstatSize":14,"nread":14,"fdRead":"fd-hello-world","keys":["up","c+ctrl","a"],"zstream":"streamed-gzip-payload"}"#
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[cfg(feature = "net")]
#[test]
fn net_fetch_streaming_and_abort() {
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::thread;

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let srv = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener.accept() {
            let mut req_buf = [0u8; 1024];
            let _ = stream.read(&mut req_buf);
            let resp = "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n9\r\n{\"ok\":42}\r\n0\r\n\r\n";
            let _ = stream.write_all(resp.as_bytes());
            let _ = stream.flush();
        }
    });

    let src = format!(
        r#"
(async () => {{
  const res = await fetch("http://127.0.0.1:{port}/data");
  const json = await res.json();
  const ac = new AbortController();
  ac.abort();
  let aborted = false;
  try {{ await fetch("http://127.0.0.1:{port}/data", {{ signal: ac.signal }}); }}
  catch (e) {{ aborted = e && e.name === "AbortError"; }}
  globalThis.__test_out = JSON.stringify({{ status: res.status, ok: json.ok, aborted }});
}})();
"#
    );

    let (out, code) = run_cli_js(&src, vec!["ibex".to_string(), "net.mjs".to_string()]);
    let _ = srv.join();
    assert_eq!(code, 0);
    assert_eq!(out, r#"{"status":200,"ok":42,"aborted":true}"#);
}

#[test]
fn sigint_unref_and_readline_prompt_and_atomic_inode() {
    let js = r#"
const rlMod = globalThis.__ibex_node_modules["node:readline"];
const modMod = globalThis.__ibex_node_modules["node:module"];
const { EventEmitter } = globalThis.__ibex_node_modules["node:events"];

// 1. SIGINT listener must NOT pin the event loop once real work completes (Node.js parity)
process.on("SIGINT", () => {});

// 2. createRequire exposes main === module for Bun's import.meta.main lowering
const req = modMod.createRequire(globalThis.__ibex_main_url);
const isMain = req.main === req.module && typeof req.main === "object";

// 3. readline.Interface prompt/setPrompt/getPrompt/write
const fakeIn = new EventEmitter();
let written = "";
const fakeOut = { write(s) { written += String(s); } };
const rl = rlMod.createInterface({ input: fakeIn, output: fakeOut, prompt: "p> " });
rl.prompt();
rl.setPrompt("q> ");
const gotPrompt = rl.getPrompt();
const lines = [];
rl.on("line", (l) => lines.push(l));
rl.write("alpha\nbeta\n");
rl.close();

setTimeout(() => {
  globalThis.__test_out = JSON.stringify({ isMain, written, gotPrompt, lines });
}, 15);
"#;
    let (out, code) = run_cli_js(js, vec!["ibex".into(), "/tmp/test.js".into()]);
    assert_eq!(code, 0);
    assert_eq!(
        out,
        r#"{"isMain":true,"written":"p> ","gotPrompt":"q> ","lines":["alpha","beta"]}"#
    );

    // 4. Overwriting an existing packaged binary allocates a fresh inode (macOS arm64 AMFI safe)
    let dir = std::env::temp_dir().join(format!("ibex-inode-it-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let stub = dir.join("fake-stub");
    let app = dir.join("out-app");
    fs::write(&stub, b"FAKE-MACH-O-STUB-BYTES").unwrap();

    append_payload_with_vfs(&stub, &app, b"payload-v1", None, true, FLAG_WEB_FETCH)
        .expect("first package");
    #[cfg(unix)]
    let ino1 = {
        use std::os::unix::fs::MetadataExt;
        fs::metadata(&app).expect("stat 1").ino()
    };

    append_payload_with_vfs(&stub, &app, b"payload-v2", None, true, FLAG_WEB_FETCH)
        .expect("second package");
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let ino2 = fs::metadata(&app).expect("stat 2").ino();
        assert_ne!(ino1, ino2, "atomic rename must allocate a fresh inode");
    }
    let decoded = read_embedded_payload(&app).expect("read").expect("some");
    assert_eq!(decoded.ibc_bytes, b"payload-v2");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn embedded_host_mode_routes_output_and_tui_invalidate_and_soft_exit() {
    use ibex_standalone::cli_host::{EmbeddedHostConfig, install_cli_host_embedded};
    use std::sync::{Arc, Mutex};
    use std::time::Duration;

    let logs: Arc<Mutex<Vec<(bool, String)>>> = Arc::new(Mutex::new(Vec::new()));
    let invalidations: Arc<Mutex<Vec<Option<String>>>> = Arc::new(Mutex::new(Vec::new()));
    let exit_code: Arc<Mutex<Option<i32>>> = Arc::new(Mutex::new(None));

    let logs_c = logs.clone();
    let inv_c = invalidations.clone();
    let exit_c = exit_code.clone();

    let cfg = EmbeddedHostConfig {
        allow_stdin: false,
        allow_raw_mode: false,
        install_signal_bridge: false,
        output_sink: Some(Arc::new(move |is_err, bytes| {
            logs_c
                .lock()
                .unwrap()
                .push((is_err, String::from_utf8_lossy(bytes).into_owned()));
        })),
        on_exit: Some(Arc::new(move |code| {
            *exit_c.lock().unwrap() = Some(code);
        })),
        on_invalidate: Some(Arc::new(move |src| {
            inv_c.lock().unwrap().push(src.map(|s| s.to_string()));
        })),
    };

    let js = r#"
console.log("hello-console");
process.stdout.write("hello-stdout\n");
process.stderr.write("hello-stderr\n");
process.stdin.setRawMode(true);
const rawOk = process.stdin.isRaw;
tui.invalidate("getStream");
tui.invalidate();
setTimeout(() => {
  tui.invalidate("afterTimer");
  process.exit(42);
}, 10);
globalThis.__rawOk = rawOk;
"#;
    let ibc = compile_source(js, &CompileOptions::default()).expect("compile");
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..VmConfig::default()
    })
    .expect("Vm::new");
    let handle = install_cli_host_embedded(&mut vm, vec!["tui".into()], true, true, true, cfg)
        .expect("install_cli_host_embedded");

    let _ = vm.run_module(ibc).expect("run_module");
    assert_eq!(vm.get_global("__rawOk").as_bool(), Some(false));

    // Pump until timer fires and triggers soft embedded exit (does NOT call std::process::exit!)
    let mut saw_exit = false;
    for _ in 0..20 {
        match handle.pump_once(&mut vm, Some(Duration::from_millis(20))) {
            Ok(_) => {}
            Err(_) => {
                if *exit_code.lock().unwrap() == Some(42) {
                    saw_exit = true;
                    break;
                }
            }
        }
        if *exit_code.lock().unwrap() == Some(42) {
            saw_exit = true;
            break;
        }
    }
    assert!(saw_exit, "expected soft embedded exit code 42");
    assert_eq!(
        *invalidations.lock().unwrap(),
        vec![
            Some("getStream".to_string()),
            None,
            Some("afterTimer".to_string())
        ]
    );
    let captured = logs.lock().unwrap();
    assert!(captured.iter().any(|(err, s)| !err && s.contains("hello-console")));
    assert!(captured.iter().any(|(err, s)| !err && s.contains("hello-stdout")));
    assert!(captured.iter().any(|(err, s)| *err && s.contains("hello-stderr")));
}

#[test]
fn native_zero_bun_bundler_and_elf_stub_format_detection() {
    use ibex_standalone::bundler::{BundlerMode, bundle_entry, detect_stub_format};

    let dir = std::env::temp_dir().join(format!("ibex-native-it-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();

    // 1. Native single-file bundler handles shebang, node:* named/default/ns imports, and import.meta
    let script = dir.join("cli.mjs");
    fs::write(
        &script,
        "#!/usr/bin/env bun\nimport { readFileSync as rfs } from 'node:fs';\nimport * as p from 'path';\nif (import.meta.main) globalThis.__test_out = p.join('a', typeof rfs);\n",
    )
    .unwrap();

    let (bundled, imports, backend) =
        bundle_entry(&script, true, BundlerMode::Native).expect("native bundle");
    assert_eq!(backend, "native");
    assert_eq!(imports, vec!["node:fs".to_string(), "node:path".to_string()]);
    let (out, code) = run_cli_js(&bundled, vec!["ibex".into(), "/tmp/cli.mjs".into()]);
    assert_eq!(code, 0);
    assert_eq!(out, "a/function");

    // 2. Fail-closed on unsupported Node built-in even in native zero-bun mode
    let bad = dir.join("bad.mjs");
    fs::write(&bad, "import http from 'node:http';\nconsole.log(http);\n").unwrap();
    let err = bundle_entry(&bad, true, BundlerMode::Native).unwrap_err();
    assert!(err.contains("node:http"), "unexpected err: {err}");

    // 3. Container format detection for cross-target stubs
    let elf = dir.join("stub-linux-x64");
    fs::write(&elf, b"\x7fELF\x02\x01\x01\x00").unwrap();
    assert_eq!(detect_stub_format(&elf), "ELF");
    let macho = dir.join("stub-macos-arm64");
    fs::write(&macho, b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01").unwrap();
    assert_eq!(detect_stub_format(&macho), "Mach-O");

    // 4. Multi-file zero-bun native Oxc resolver (TS + subdir index + JSON + CJS + node:*)
    use ibex_standalone::bundler::{StubProfile, compile_entry};
    let sub = dir.join("util");
    fs::create_dir_all(&sub).unwrap();
    fs::write(
        dir.join("math.ts"),
        "export interface Pair { a: number; b: number; }\nexport function add(p: Pair): number { return p.a + p.b; }\n",
    )
    .unwrap();
    fs::write(
        sub.join("index.ts"),
        "import { createHash } from 'node:crypto';\nexport const tag = (s: string) => createHash('sha256').update(s).digest('hex').slice(0, 8);\n",
    )
    .unwrap();
    fs::write(dir.join("meta.json"), r#"{"name":"multi-native"}"#).unwrap();
    fs::write(
        dir.join("cjs.js"),
        "module.exports = { twice(n) { return n * 2; } };\n",
    )
    .unwrap();
    let multi = dir.join("entry.ts");
    fs::write(
        &multi,
        "import { basename } from 'node:path';\nimport { add } from './math';\nimport { tag } from './util';\nimport meta from './meta.json';\nimport cjs from './cjs.js';\nglobalThis.__test_out = JSON.stringify({ sum: add({ a: 20, b: cjs.twice(11) }), name: meta.name, base: basename('/x/y/z'), tag: tag('ibex') });\n",
    )
    .unwrap();

    let compiled = compile_entry(&multi, true, BundlerMode::Native, false).expect("multi-file native");
    assert_eq!(compiled.bundler_used, "native");
    assert_eq!(compiled.required_profile, StubProfile::Crypto);
    assert_eq!(compiled.module_count, 5);
    assert_eq!(
        compiled.used_node,
        vec!["node:crypto".to_string(), "node:path".to_string()]
    );
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let handle =
        install_cli_host(&mut vm, vec!["ibex".into(), "entry.ts".into()], true, false).unwrap();
    vm.run_module(compiled.ibc_bytes).unwrap();
    handle.run_until_idle(&mut vm).unwrap();
    let a_out = vm.roots.atoms.intern("__test_out");
    let g = ibex_value::Value::from_object(vm.roots.intrinsics.global_obj);
    let v = ibex_vm::object::get_prop_by_atom(&mut vm, g, a_out);
    let out = vm.format_value(v);
    assert_eq!(
        out,
        r#"{"sum":42,"name":"multi-native","base":"z","tag":"b71815eb"}"#
    );

    // 5. Bare npm package resolution (`node_modules` + package.json `exports`) via oxc_resolver (zero bun!)
    let pkg_dir = dir.join("node_modules").join("demo-pkg");
    fs::create_dir_all(pkg_dir.join("dist")).unwrap();
    fs::write(
        pkg_dir.join("package.json"),
        r#"{"name":"demo-pkg","type":"module","exports":{".":"./dist/index.mjs","./sub":"./dist/sub.cjs"}}"#,
    )
    .unwrap();
    fs::write(
        pkg_dir.join("dist/index.mjs"),
        "export function greet(who) { return 'hi:' + who; }\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("dist/sub.cjs"),
        "module.exports = { factor: 7 };\n",
    )
    .unwrap();
    let npm_entry = dir.join("npm_entry.ts");
    fs::write(
        &npm_entry,
        "import { greet } from 'demo-pkg';\nimport sub from 'demo-pkg/sub';\nglobalThis.__test_out = greet('oxc') + ':' + sub.factor;\n",
    )
    .unwrap();
    let npm_compiled =
        compile_entry(&npm_entry, true, BundlerMode::Native, false).expect("npm native compile");
    assert_eq!(npm_compiled.bundler_used, "native");
    let mut vm2 = Vm::new(VmConfig::default()).unwrap();
    let h2 = install_cli_host(&mut vm2, vec!["ibex".into(), "npm_entry.ts".into()], true, false)
        .unwrap();
    vm2.run_module(npm_compiled.ibc_bytes).unwrap();
    h2.run_until_idle(&mut vm2).unwrap();
    let a_out2 = vm2.roots.atoms.intern("__test_out");
    let g2 = ibex_value::Value::from_object(vm2.roots.intrinsics.global_obj);
    let v2 = ibex_vm::object::get_prop_by_atom(&mut vm2, g2, a_out2);
    let out2 = vm2.format_value(v2);
    assert_eq!(out2, "hi:oxc:7");

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(feature = "sqlite")]
#[test]
fn node_sqlite_database_sync_positional_named_blob_and_file() {
    let tmp = std::env::temp_dir().join(format!("ibex-sqlite-it-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let db_path = tmp.join("test.db");

    let js = format!(
        r#"
const {{ DatabaseSync }} = globalThis.__ibex_node_modules["node:sqlite"];
const db = new DatabaseSync({db_path:?});
db.exec(`
  CREATE TABLE items (id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT NOT NULL, score REAL, raw BLOB, note TEXT);
`);
const ins = db.prepare("INSERT INTO items (name, score, raw, note) VALUES (?, ?, ?, ?)");
const r1 = ins.run("alpha", 1.5, new Uint8Array([1, 2, 3]), null);
const insNamed = db.prepare("INSERT INTO items (name, score, raw, note) VALUES (:name, :score, :raw, :note)");
const r2 = insNamed.run({{ name: "beta", score: 2.25, raw: new Uint8Array([9, 8]), note: "ok" }});
const got = db.prepare("SELECT id, name, score, note FROM items WHERE name = ?").get("alpha");
const all = db.prepare("SELECT name, score, raw, note FROM items ORDER BY id").all();
const iterNames = [];
for (const row of db.prepare("SELECT name FROM items ORDER BY id").iterate()) iterNames.push(row.name);
const openBefore = db.isOpen;
db.close();
const openAfter = db.isOpen;

// Re-open read-only to confirm persistence on disk
const ro = new DatabaseSync({db_path:?}, {{ readOnly: true }});
const countRow = ro.prepare("SELECT COUNT(*) AS n FROM items").get();
ro.close();

globalThis.__test_out = JSON.stringify({{
  r1,
  r2,
  got,
  allLen: all.length,
  blob0: Array.from(all[0].raw),
  blob1: Array.from(all[1].raw),
  iterNames,
  openBefore,
  openAfter,
  reopenCount: countRow.n,
}});
"#,
        db_path = db_path.to_string_lossy()
    );

    let (out, code) = run_cli_js(&js, vec!["ibex".into(), "sql.mjs".into()]);
    let _ = fs::remove_dir_all(&tmp);
    assert_eq!(code, 0);
    assert_eq!(
        out,
        r#"{"r1":{"changes":1,"lastInsertRowid":1},"r2":{"changes":1,"lastInsertRowid":2},"got":{"id":1,"name":"alpha","score":1.5,"note":null},"allLen":2,"blob0":[1,2,3],"blob1":[9,8],"iterNames":["alpha","beta"],"openBefore":true,"openAfter":false,"reopenCount":2}"#
    );
}
