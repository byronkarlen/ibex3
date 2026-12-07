//! Pass 6 security regression tests for `ibex-standalone` (`LLP 0019`):
//! - Timer overflow clamp (`setTimeout(fn, Infinity)` / `1e20` never panics `Instant + Duration`)
//! - `fs.rmSync(symlinkToDir, { recursive: true })` unlinks only the symlink, preserving target dir
//! - `fs.readSync` huge/Infinity `max_len` and negative position throw clean errors (never OOM abort)
//! - `fs.mkdtempSync` creates mode `0o700` directories on Unix
//! - `node:crypto` (`pbkdf2Sync`, `hkdfSync`, `randomBytes`) reject huge/Infinity/invalid sizes safely
//! - `node:zlib` rejects decompression bombs exceeding 128 MiB safely
//! - `vfs::EmbeddedVfs::decode_bundle` rejects `file_count > MAX_VFS_FILES`
//! - `stubs_fetch::verify_sha256_manifest` rejects symlinks and path traversal entries

use flate2::Compression;
use flate2::write::GzEncoder;
use ibex_compile::{CompileOptions, compile_source};
use ibex_standalone::cli_host::install_cli_host;
use ibex_standalone::vfs::EmbeddedVfs;
use ibex_vm::{Vm, VmConfig};
use std::fs;
use std::io::Write;

fn run_cli_js(src: &str) -> String {
    let ibc = compile_source(
        src,
        &CompileOptions {
            filename: "pass6.mjs".to_string(),
            ..CompileOptions::default()
        },
    )
    .expect("compile_source failed");
    let cfg = VmConfig {
        lockdown: false,
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).expect("Vm::new failed");
    let handle = install_cli_host(&mut vm, vec!["ibex".into()], true, true)
        .expect("install_cli_host failed");
    let _ = vm.run_module(ibc).expect("run_module failed");
    handle
        .run_until_idle(&mut vm)
        .expect("run_until_idle failed");
    let val = vm.get_global("__p6_out");
    vm.format_value(val)
}

#[test]
fn pass6_standalone_timers_fs_symlink_mkdtemp_crypto_and_zlib_bounds() {
    let tmp = std::env::temp_dir().join(format!("ibex-p6-standalone-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let victim_dir = tmp.join("victim_dir");
    fs::create_dir_all(&victim_dir).unwrap();
    let victim_file = victim_dir.join("keep.txt");
    fs::write(&victim_file, b"important").unwrap();
    let sym_link = tmp.join("link_to_victim");
    #[cfg(unix)]
    std::os::unix::fs::symlink(&victim_dir, &sym_link).unwrap();

    let sample_file = tmp.join("sample.bin");
    fs::write(&sample_file, b"abcd").unwrap();

    let mkdtemp_prefix = format!("{}/priv-", tmp.display());

    // Build a small gzip bomb (~135 KiB compressed -> 130 MiB zeros) to verify bounded decompression.
    let bomb_path = tmp.join("bomb.gz");
    {
        let mut enc = GzEncoder::new(Vec::new(), Compression::fast());
        let zeros = vec![0u8; 1024 * 1024];
        for _ in 0..130 {
            enc.write_all(&zeros).unwrap();
        }
        let gz = enc.finish().unwrap();
        fs::write(&bomb_path, &gz).unwrap();
    }

    let src = format!(
        r#"
const fs = globalThis.__ibex_node_modules["node:fs"];
const crypto = globalThis.__ibex_node_modules["node:crypto"];
const zlib = globalThis.__ibex_node_modules["node:zlib"];

// 1. Huge / Infinity timer delays clamp safely instead of panicking Instant + Duration.
const t1 = setTimeout(() => {{}}, Infinity);
const t2 = setTimeout(() => {{}}, 1e20);
clearTimeout(t1);
clearTimeout(t2);

// 2. fs.rmSync on a symlink to a directory removes only the symlink, preserving target dir.
fs.rmSync({sym_link:?}, {{ recursive: true }});
const victimIntact = fs.existsSync({victim_file:?});
const linkGone = !fs.existsSync({sym_link:?});

// 3. fs.readSync huge length / negative pos reject cleanly instead of OOM abort.
const fd = fs.openSync({sample_file:?}, "r");
let readHugeThrew = false;
try {{ fs.readSync(fd, new Uint8Array(4), 0, Infinity, 0); }} catch {{ readHugeThrew = true; }}
let readNegPosThrew = false;
try {{ fs.readSync(fd, new Uint8Array(4), 0, 4, -5); }} catch {{ readNegPosThrew = true; }}
fs.closeSync(fd);

// 4. fs.mkdtempSync creates mode 0o700 private directory on Unix.
const privDir = fs.mkdtempSync({mkdtemp_prefix:?});
const privMode = fs.statSync(privDir).mode & 0o777;

// 5. node:crypto bounds (Infinity / huge keylen / 0 iterations never OOM abort).
let pbkdf2HugeThrew = false;
try {{ crypto.pbkdf2Sync("pw", "salt", 1, Infinity, "sha256"); }} catch {{ pbkdf2HugeThrew = true; }}
let pbkdf2ZeroIterThrew = false;
try {{ crypto.pbkdf2Sync("pw", "salt", 0, 32, "sha256"); }} catch {{ pbkdf2ZeroIterThrew = true; }}
let hkdfHugeThrew = false;
try {{ crypto.hkdfSync("sha256", "ikm", "salt", "info", Infinity); }} catch {{ hkdfHugeThrew = true; }}
let rndNegThrew = false;
try {{ crypto.randomBytes(-1); }} catch {{ rndNegThrew = true; }}

// 6. node:zlib rejects >128 MiB gzip bomb cleanly.
const bombBytes = fs.readFileSync({bomb_path:?});
let zlibBombThrew = false;
try {{ zlib.gunzipSync(bombBytes); }} catch {{ zlibBombThrew = true; }}

globalThis.__p6_out = [
  victimIntact, linkGone, readHugeThrew, readNegPosThrew,
  privMode === 0o700, pbkdf2HugeThrew, pbkdf2ZeroIterThrew,
  hkdfHugeThrew, rndNegThrew, zlibBombThrew
].join("|");
"#,
        sym_link = sym_link.to_string_lossy(),
        victim_file = victim_file.to_string_lossy(),
        sample_file = sample_file.to_string_lossy(),
        mkdtemp_prefix = mkdtemp_prefix,
        bomb_path = bomb_path.to_string_lossy(),
    );

    let out = run_cli_js(&src);
    assert_eq!(out, "true|true|true|true|true|true|true|true|true|true");
    assert!(victim_file.is_file(), "victim file must remain intact");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn pass6_vfs_decode_rejects_excessive_file_count() {
    let mut payload = Vec::new();
    payload.extend_from_slice(&0u32.to_le_bytes()); // ibc_len = 0
    payload.extend_from_slice(&100_000u32.to_le_bytes()); // file_count > 65_536
    let err = EmbeddedVfs::decode_bundle(&payload).unwrap_err();
    assert!(err.contains("exceeds limit"), "unexpected err: {err}");
}

#[test]
fn vfs_decode_rejects_malicious_duplicate_and_conflicting_entries() {
    fn encode_raw_bundle(files: &[(&str, &[u8])], dirs: &[&str]) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&0u32.to_le_bytes()); // ibc_len = 0
        out.extend_from_slice(&(files.len() as u32).to_le_bytes());
        for (p, data) in files {
            out.extend_from_slice(&(p.len() as u32).to_le_bytes());
            out.extend_from_slice(p.as_bytes());
            out.extend_from_slice(&(data.len() as u32).to_le_bytes());
            out.extend_from_slice(data);
        }
        out.extend_from_slice(&(dirs.len() as u32).to_le_bytes());
        for d in dirs {
            out.extend_from_slice(&(d.len() as u32).to_le_bytes());
            out.extend_from_slice(d.as_bytes());
        }
        out
    }

    // 1. Excessive dir_count
    let mut too_many_dirs = Vec::new();
    too_many_dirs.extend_from_slice(&0u32.to_le_bytes()); // ibc_len
    too_many_dirs.extend_from_slice(&0u32.to_le_bytes()); // file_count
    too_many_dirs.extend_from_slice(&100_000u32.to_le_bytes()); // dir_count > 65_536
    let err = EmbeddedVfs::decode_bundle(&too_many_dirs).unwrap_err();
    assert!(err.contains("exceeds limit"), "unexpected err: {err}");

    // 2. Duplicate file path
    let dup_file = encode_raw_bundle(&[("/$ibex/a", b"1"), ("/$ibex/a", b"2")], &[]);
    let err = EmbeddedVfs::decode_bundle(&dup_file).unwrap_err();
    assert!(err.contains("duplicate file"), "unexpected err: {err}");

    // 3. Duplicate directory path
    let dup_dir = encode_raw_bundle(&[], &["/$ibex/empty", "/$ibex/empty"]);
    let err = EmbeddedVfs::decode_bundle(&dup_dir).unwrap_err();
    assert!(err.contains("duplicate directory"), "unexpected err: {err}");

    // 4. File / directory conflicts (same path, parent/child in either order)
    for bad in [
        encode_raw_bundle(&[("/$ibex/x", b"1")], &["/$ibex/x"]),
        encode_raw_bundle(&[("/$ibex/x", b"1")], &["/$ibex/x/child"]),
        encode_raw_bundle(&[("/$ibex/x", b"1"), ("/$ibex/x/child", b"2")], &[]),
        encode_raw_bundle(&[("/$ibex/x/child", b"2"), ("/$ibex/x", b"1")], &[]),
    ] {
        let err = EmbeddedVfs::decode_bundle(&bad).unwrap_err();
        assert!(err.contains("conflicts"), "unexpected err: {err}");
    }

    // 5. Malicious / non-canonical / traversal / NUL / root-file paths
    for bad_path in [
        "",
        "relative/path",
        "/../etc/passwd",
        "/$ibex/../etc/passwd",
        "/$ibex/./a",
        "/$ibex//a",
        "/$ibex/a/",
        "/$ibex/a\0b",
    ] {
        let bad_f = encode_raw_bundle(&[(bad_path, b"x")], &[]);
        assert!(
            EmbeddedVfs::decode_bundle(&bad_f).is_err(),
            "expected file path {bad_path:?} to be rejected"
        );
        let bad_d = encode_raw_bundle(&[], &[bad_path]);
        assert!(
            EmbeddedVfs::decode_bundle(&bad_d).is_err(),
            "expected dir path {bad_path:?} to be rejected"
        );
    }
    let root_file = encode_raw_bundle(&[("/", b"x")], &[]);
    assert!(EmbeddedVfs::decode_bundle(&root_file).is_err());

    // 6. Truncated dir section and trailing garbage bytes
    let mut trunc = Vec::new();
    trunc.extend_from_slice(&0u32.to_le_bytes()); // ibc_len
    trunc.extend_from_slice(&0u32.to_le_bytes()); // file_count
    assert!(EmbeddedVfs::decode_bundle(&trunc).is_err());

    let mut trailing = encode_raw_bundle(&[("/$ibex/ok", b"1")], &["/$ibex/empty"]);
    trailing.push(0x99);
    let err = EmbeddedVfs::decode_bundle(&trailing).unwrap_err();
    assert!(err.contains("trailing"), "unexpected err: {err}");

    // 7. Pass 11: reject deep paths (>64 segments) that previously caused O(L^2) memory amplification
    let deep = "/a".repeat(65);
    let deep_bundle = encode_raw_bundle(&[], &[&deep]);
    let err = EmbeddedVfs::decode_bundle(&deep_bundle).unwrap_err();
    assert!(err.contains("depth"), "expected depth rejection, got: {err}");

    // 8. Pass 11: VFS lookup must ignore relative/empty/NUL paths and never hijack host root `/`
    let mut vfs = EmbeddedVfs::new();
    vfs.insert_dir("/$ibex/assets");
    assert!(vfs.exists("/$ibex/assets"));
    assert!(vfs.exists("/$ibex"));
    assert!(!vfs.exists("/"), "embedding /$ibex must not hijack host root `/`");
    assert!(!vfs.exists(""), "empty path must not match VFS");
    assert!(!vfs.exists("."), "relative `.` must not match VFS");
    assert!(!vfs.exists(".."), "relative `..` must not match VFS");
    assert!(!vfs.exists("$ibex/assets"), "relative `$ibex/assets` must not match VFS");
    assert!(vfs.readdir(".", false).is_none());
    assert!(vfs.readdir("/", false).is_none());
}

#[cfg(feature = "builder")]
#[test]
fn pass6_stubs_manifest_rejects_symlink_targets() {
    let tmp = std::env::temp_dir().join(format!("ibex-p6-stubs-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let real_file = tmp.join("real.bin");
    fs::write(&real_file, b"ibex").unwrap();
    let link_file = tmp.join("link.bin");
    #[cfg(unix)]
    std::os::unix::fs::symlink(&real_file, &link_file).unwrap();
    let sums = tmp.join("SHA256SUMS.txt");
    fs::write(
        &sums,
        "b71815eb41eb9a21e8291332f52c383e514ed8160f4ae0cbacfbc628a1f10941  link.bin\n",
    )
    .unwrap();
    let err = ibex_standalone::stubs_fetch::verify_sha256_manifest(&tmp, &sums).unwrap_err();
    assert!(err.contains("not a regular file"), "unexpected err: {err}");
    let _ = fs::remove_dir_all(&tmp);
}

#[cfg(unix)]
#[test]
fn pass8_standalone_child_kill_spawnsync_pipes_and_tty_restore() {
    use std::process::{Command, Stdio};
    use std::time::Instant;

    // 1. Killing an inherited-stdio child from a timer MUST NOT wait for natural exit!
    let t0 = Instant::now();
    let kill_out = run_cli_js(
        r#"
const { spawn } = globalThis.__ibex_node_modules["node:child_process"];
const child = spawn("/bin/sleep", ["2"], { stdio: "inherit" });
let killRes = false;
let exited = false;
child.on("exit", () => { exited = true; });
setTimeout(() => {
  killRes = child.kill();
  globalThis.__p6_out = String(killRes);
}, 50);
"#,
    );
    let elapsed_ms = t0.elapsed().as_millis();
    assert_eq!(kill_out, "true", "child.kill() must return true");
    assert!(
        elapsed_ms < 1200,
        "child.kill() with inherited stdio blocked for {elapsed_ms}ms (must cancel before 2s natural exit)"
    );

    // 2. Piped spawnSync streaming > pipe buffer (256 KiB) through /bin/cat MUST NOT deadlock!
    let sync_out = run_cli_js(
        r#"
const { spawnSync } = globalThis.__ibex_node_modules["node:child_process"];
const payload = "A".repeat(262144);
const res = spawnSync("/bin/cat", [], { input: payload });
globalThis.__p6_out = [
  res.status === 0,
  res.error === undefined,
  res.stdout.length === 262144,
  res.stdout[0] === 65 && res.stdout[262143] === 65,
].join(",");
"#,
    );
    assert_eq!(sync_out, "true,true,true,true");

    // 3. Uncaught error in ibex-stub after process.stdin.setRawMode(true) MUST restore TTY echo & canonical mode!
    let tmp = std::env::temp_dir().join(format!("ibex-p8-tty-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let ibc_path = tmp.join("raw_throw.ibc");
    let ibc = compile_source(
        r#"process.stdin.setRawMode(true); throw new Error("review fixture");"#,
        &CompileOptions {
            filename: "raw_throw.mjs".into(),
            ..CompileOptions::default()
        },
    )
    .expect("compile raw_throw failed");
    fs::write(&ibc_path, ibc).unwrap();

    let mut master_fd: libc::c_int = -1;
    let mut slave_fd: libc::c_int = -1;
    let rc = unsafe {
        libc::openpty(
            &mut master_fd,
            &mut slave_fd,
            std::ptr::null_mut(),
            std::ptr::null_mut(),
            std::ptr::null_mut(),
        )
    };
    assert_eq!(rc, 0, "openpty failed");

    let mut before: libc::termios = unsafe { std::mem::zeroed() };
    assert_eq!(unsafe { libc::tcgetattr(slave_fd, &mut before) }, 0);
    before.c_lflag |= libc::ECHO | libc::ICANON;
    assert_eq!(
        unsafe { libc::tcsetattr(slave_fd, libc::TCSANOW, &before) },
        0
    );

    let stub_bin = env!("CARGO_BIN_EXE_ibex-stub");
    let slave_for_stdin =
        unsafe { <Stdio as std::os::unix::io::FromRawFd>::from_raw_fd(libc::dup(slave_fd)) };
    let status = Command::new(stub_bin)
        .arg(&ibc_path)
        .stdin(slave_for_stdin)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .expect("failed to launch ibex-stub");
    assert_eq!(status.code(), Some(1), "uncaught error must exit 1");

    let mut after: libc::termios = unsafe { std::mem::zeroed() };
    assert_eq!(unsafe { libc::tcgetattr(slave_fd, &mut after) }, 0);
    unsafe {
        libc::close(slave_fd);
        libc::close(master_fd);
    }
    let _ = fs::remove_dir_all(&tmp);
    assert_ne!(
        after.c_lflag & libc::ECHO,
        0,
        "ECHO flag must be restored after uncaught CLI error"
    );
    assert_ne!(
        after.c_lflag & libc::ICANON,
        0,
        "ICANON flag must be restored after uncaught CLI error"
    );
}
