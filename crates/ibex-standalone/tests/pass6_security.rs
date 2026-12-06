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
    handle.run_until_idle(&mut vm).expect("run_until_idle failed");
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
