//! Prebuilt cross-target stub downloader & SHA-256 verifier for `ibex-build stubs pull|list`
//! (`LLP 0019`).

use crate::bundler::detect_stub_format;
use std::collections::HashSet;
use std::env;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const DEFAULT_REPO: &str = "expo/ibex3";
static STUBS_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn unique_tmp_nonce() -> String {
    let seq = STUBS_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let ns = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    format!("{}-{ns:x}-{seq}", process::id())
}

fn create_private_temp_dir(prefix: &str) -> Result<PathBuf, String> {
    let base = env::temp_dir();
    for _ in 0..32 {
        let dir = base.join(format!("{prefix}-{}", unique_tmp_nonce()));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        match builder.create(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("failed to create staging dir: {e}")),
        }
    }
    Err("failed to allocate unique staging directory".to_string())
}

fn is_safe_ident_seg(s: &str) -> bool {
    !s.is_empty()
        && !s.starts_with('-')
        && !s.starts_with('.')
        && !s.contains("..")
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

fn validate_repo(repo: &str) -> Result<(), String> {
    let Some((owner, name)) = repo.split_once('/') else {
        return Err(format!("invalid --repo {repo:?}: expected <owner/repo>"));
    };
    if name.contains('/') || !is_safe_ident_seg(owner) || !is_safe_ident_seg(name) {
        return Err(format!("invalid --repo {repo:?}: expected <owner/repo>"));
    }
    Ok(())
}

fn validate_version(version: &str) -> Result<(), String> {
    if version.is_empty()
        || version.starts_with('-')
        || version.contains("..")
        || !version
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b'+'))
    {
        return Err(format!("invalid --version {version:?}"));
    }
    Ok(())
}

/// Detect the default host target label matching `.github/workflows/standalone-stubs.yml`.
pub fn host_target_name() -> &'static str {
    match (env::consts::OS, env::consts::ARCH) {
        ("macos", "aarch64") => "macos-arm64",
        ("macos", "x86_64") => "macos-x64",
        ("linux", "x86_64") => "linux-x64",
        ("linux", "aarch64") => "linux-arm64",
        _ => "unknown",
    }
}

/// Default local stubs root directory (`$IBEX_STUBS_DIR` or `~/.ibex/stubs`).
pub fn default_stubs_root() -> Result<PathBuf, String> {
    if let Ok(d) = env::var("IBEX_STUBS_DIR")
        && !d.trim().is_empty()
    {
        return Ok(PathBuf::from(d));
    }
    let home = env::var("HOME")
        .map_err(|_| "HOME is not set; pass `--dest <dir>` or set `IBEX_STUBS_DIR`".to_string())?;
    Ok(PathBuf::from(home).join(".ibex").join("stubs"))
}

/// Handle `ibex-build stubs <pull|list> [...]`.
pub fn run_stubs_command(args: &[String]) -> Result<(), String> {
    match args.first().map(String::as_str) {
        Some("pull") => run_stubs_pull(&args[1..]),
        Some("list") => run_stubs_list(&args[1..]),
        Some("-h" | "--help") | None => {
            println!(
                "Usage:\n  ibex-build stubs pull <target|host> [--version <tag|latest>] [--repo <owner/repo>] [--dest <dir>]\n  ibex-build stubs list [--dest <dir>]\n\nTargets: macos-arm64, linux-x64, linux-arm64 (or `host` = {})",
                host_target_name()
            );
            Ok(())
        }
        Some(other) => Err(format!(
            "unknown `stubs` subcommand {other:?}; expected `pull` or `list`"
        )),
    }
}

fn run_stubs_list(args: &[String]) -> Result<(), String> {
    let mut dest: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--dest" => {
                i += 1;
                let v = args.get(i).ok_or("--dest requires a directory path")?;
                dest = Some(PathBuf::from(v));
            }
            other => return Err(format!("unknown flag {other:?} for `stubs list`")),
        }
        i += 1;
    }

    let root = match dest {
        Some(d) => d,
        None => default_stubs_root()?,
    };
    if !root.is_dir() {
        println!("No stubs installed in {} yet.", root.display());
        println!(
            "Run `ibex-build stubs pull {}` (or `linux-x64`, `linux-arm64`, `macos-arm64`).",
            host_target_name()
        );
        return Ok(());
    }

    let mut targets: Vec<PathBuf> = fs::read_dir(&root)
        .map_err(|e| format!("failed to read {}: {e}", root.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.is_dir())
        .collect();
    targets.sort();

    if targets.is_empty() {
        println!("No target directories under {}.", root.display());
        return Ok(());
    }

    println!("Installed stubs under {}:", root.display());
    for tdir in targets {
        let tname = tdir
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        println!("  {tname}/");
        let mut files: Vec<PathBuf> = fs::read_dir(&tdir)
            .into_iter()
            .flatten()
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.is_file())
            .collect();
        files.sort();
        for f in files {
            let fname = f
                .file_name()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default();
            if fname == "SHA256SUMS.txt" {
                continue;
            }
            let sz = fs::metadata(&f).map(|m| m.len()).unwrap_or(0);
            let fmt = detect_stub_format(&f);
            println!(
                "    {fname:<32} {:>6.2} MiB  ({fmt})",
                sz as f64 / (1024.0 * 1024.0)
            );
        }
    }
    Ok(())
}

fn run_stubs_pull(args: &[String]) -> Result<(), String> {
    let mut target: Option<String> = None;
    let mut version = "latest".to_string();
    let mut repo = env::var("IBEX_STUBS_REPO").unwrap_or_else(|_| DEFAULT_REPO.to_string());
    let mut dest: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--version" => {
                i += 1;
                version = args
                    .get(i)
                    .ok_or("--version requires a release tag (e.g. standalone-v0.1.0) or `latest`")?
                    .clone();
            }
            "--repo" => {
                i += 1;
                repo = args
                    .get(i)
                    .ok_or("--repo requires <owner/repo>")?
                    .clone();
            }
            "--dest" => {
                i += 1;
                let v = args.get(i).ok_or("--dest requires a directory path")?;
                dest = Some(PathBuf::from(v));
            }
            flag if flag.starts_with('-') => {
                return Err(format!("unknown flag {flag:?} for `stubs pull`"));
            }
            pos => {
                if target.is_some() {
                    return Err(format!("unexpected extra argument {pos:?}"));
                }
                target = Some(pos.to_string());
            }
        }
        i += 1;
    }

    let raw_target = target.ok_or("missing <target> (e.g. linux-x64, linux-arm64, macos-arm64, or host)")?;
    let target = if raw_target == "host" {
        host_target_name().to_string()
    } else {
        raw_target
    };
    if !is_safe_ident_seg(&target) {
        return Err(format!("invalid target name {target:?}"));
    }
    validate_repo(&repo)?;
    validate_version(&version)?;

    let root = match dest {
        Some(d) => d,
        None => default_stubs_root()?,
    };
    let archive_name = format!("ibex-stubs-{target}.tar.gz");
    let url = if version == "latest" {
        format!("https://github.com/{repo}/releases/latest/download/{archive_name}")
    } else {
        format!("https://github.com/{repo}/releases/download/{version}/{archive_name}")
    };

    let stage = create_private_temp_dir(&format!("ibex-stubs-pull-{target}"))?;
    let tarball = stage.join(&archive_name);

    println!("Downloading {url} ...");
    let mut curl = Command::new("curl");
    curl.args(["-fsSL", "--proto", "=https", "--retry", "2", "-o"])
        .arg(&tarball)
        .arg(&url)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let token = env::var("GITHUB_TOKEN")
        .or_else(|_| env::var("GH_TOKEN"))
        .ok()
        .map(|t| t.trim().to_string())
        .filter(|t| !t.is_empty());
    if let Some(ref tok) = token {
        if tok.contains(['\r', '\n', '"', '\\']) {
            let _ = fs::remove_dir_all(&stage);
            return Err("invalid characters in GITHUB_TOKEN / GH_TOKEN".to_string());
        }
        curl.args(["-K", "-"]).stdin(Stdio::piped());
    }
    let mut child = curl
        .spawn()
        .map_err(|e| {
            let _ = fs::remove_dir_all(&stage);
            format!("failed to invoke `curl`: {e}")
        })?;
    if let Some(tok) = token
        && let Some(mut stdin) = child.stdin.take()
    {
        let cfg = format!("header = \"Authorization: Bearer {tok}\"\n");
        let _ = stdin.write_all(cfg.as_bytes());
    }
    let dl = child
        .wait_with_output()
        .map_err(|e| {
            let _ = fs::remove_dir_all(&stage);
            format!("failed to wait for `curl`: {e}")
        })?;
    if !dl.status.success() {
        let _ = fs::remove_dir_all(&stage);
        return Err(format!(
            "download failed ({}): {}",
            dl.status,
            String::from_utf8_lossy(&dl.stderr).trim()
        ));
    }

    let extract_dir = stage.join("extracted");
    fs::create_dir(&extract_dir)
        .map_err(|e| {
            let _ = fs::remove_dir_all(&stage);
            format!("failed to create extract dir: {e}")
        })?;
    let untar = Command::new("tar")
        .arg("-xzf")
        .arg(&tarball)
        .arg("-C")
        .arg(&extract_dir)
        .output()
        .map_err(|e| {
            let _ = fs::remove_dir_all(&stage);
            format!("failed to invoke `tar`: {e}")
        })?;
    if !untar.status.success() {
        let _ = fs::remove_dir_all(&stage);
        return Err(format!(
            "failed to extract archive: {}",
            String::from_utf8_lossy(&untar.stderr).trim()
        ));
    }

    let unpacked_target = extract_dir.join(&target);
    let target_meta = fs::symlink_metadata(&unpacked_target).map_err(|_| {
        let _ = fs::remove_dir_all(&stage);
        format!("archive {archive_name} did not contain expected `{target}/` directory")
    })?;
    if target_meta.file_type().is_symlink() || !target_meta.is_dir() {
        let _ = fs::remove_dir_all(&stage);
        return Err(format!(
            "archive {archive_name} `{target}` entry is not a regular directory"
        ));
    }

    let sums_path = unpacked_target.join("SHA256SUMS.txt");
    let sums_meta = fs::symlink_metadata(&sums_path).map_err(|_| {
        let _ = fs::remove_dir_all(&stage);
        format!("archive {archive_name} missing required SHA256SUMS.txt manifest (fail-closed)")
    })?;
    if sums_meta.file_type().is_symlink() || !sums_meta.is_file() {
        let _ = fs::remove_dir_all(&stage);
        return Err("SHA256SUMS.txt must be a regular file".to_string());
    }
    let verified_files = verify_sha256_manifest_files(&unpacked_target, &sums_path).inspect_err(|_| {
        let _ = fs::remove_dir_all(&stage);
    })?;
    if verified_files.is_empty() {
        let _ = fs::remove_dir_all(&stage);
        return Err("SHA256SUMS.txt verified 0 files (refusing empty manifest)".to_string());
    }
    println!("Verified SHA-256 checksums for {} file(s).", verified_files.len());

    let final_dir = root.join(&target);
    fs::create_dir_all(&final_dir)
        .map_err(|e| format!("failed to create {}: {e}", final_dir.display()))?;

    let mut installed = Vec::new();
    for entry in fs::read_dir(&unpacked_target)
        .map_err(|e| format!("failed to read {}: {e}", unpacked_target.display()))?
    {
        let entry = entry.map_err(|e| e.to_string())?;
        let ft = entry.file_type().map_err(|e| e.to_string())?;
        if ft.is_symlink() || !ft.is_file() {
            continue;
        }
        let name = entry.file_name();
        let name_str = name.to_string_lossy().into_owned();
        if name_str != "SHA256SUMS.txt" && !verified_files.contains(&name_str) {
            let _ = fs::remove_dir_all(&stage);
            return Err(format!(
                "refusing unverified archive file `{name_str}` absent from SHA256SUMS.txt"
            ));
        }
        let src = entry.path();
        let dst = final_dir.join(&name);
        let tmp_dst = final_dir.join(format!(".{name_str}.tmp.{}", unique_tmp_nonce()));
        let bytes = fs::read(&src)
            .map_err(|e| format!("failed to read {}: {e}", src.display()))?;
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_dst)
            .map_err(|e| format!("failed to create {}: {e}", tmp_dst.display()))?;
        f.write_all(&bytes)
            .and_then(|()| f.flush())
            .map_err(|e| {
                let _ = fs::remove_file(&tmp_dst);
                format!("failed to write {}: {e}", dst.display())
            })?;
        drop(f);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if name_str.starts_with("ibex-stub") || name_str == "ibex-build" {
                let _ = fs::set_permissions(&tmp_dst, fs::Permissions::from_mode(0o755));
            }
        }
        fs::rename(&tmp_dst, &dst).map_err(|e| {
            let _ = fs::remove_file(&tmp_dst);
            format!("failed to install {}: {e}", dst.display())
        })?;
        let sz = bytes.len() as u64;
        let fmt = detect_stub_format(&dst);
        installed.push((name_str, sz, fmt));
    }

    let _ = fs::remove_dir_all(&stage);
    installed.sort_by(|a, b| a.0.cmp(&b.0));

    println!("Installed stubs for `{target}` into {}:", final_dir.display());
    for (name, sz, fmt) in installed {
        if name == "SHA256SUMS.txt" {
            continue;
        }
        println!(
            "  {name:<32} {:>6.2} MiB  ({fmt})",
            sz as f64 / (1024.0 * 1024.0)
        );
    }
    println!(
        "\nCross-package with:\n  ibex-build <entry.ts> --target {target} -o <out-bin>"
    );
    Ok(())
}

/// Verify every `<sha256hex>  <filename>` entry in `manifest_path` against regular non-symlink
/// files in `dir`.
pub fn verify_sha256_manifest(dir: &Path, manifest_path: &Path) -> Result<usize, String> {
    verify_sha256_manifest_files(dir, manifest_path).map(|s| s.len())
}

fn verify_sha256_manifest_files(dir: &Path, manifest_path: &Path) -> Result<HashSet<String>, String> {
    let raw = fs::read_to_string(manifest_path)
        .map_err(|e| format!("failed to read {}: {e}", manifest_path.display()))?;
    let mut verified = HashSet::new();
    for line in raw.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let mut parts = trimmed.split_whitespace();
        let expected_hex = parts
            .next()
            .ok_or_else(|| format!("malformed checksum line: {trimmed:?}"))?
            .to_ascii_lowercase();
        let filename = parts
            .next()
            .ok_or_else(|| format!("malformed checksum line: {trimmed:?}"))?
            .trim_start_matches('*');
        if filename == "SHA256SUMS.txt" {
            continue;
        }
        if filename.is_empty()
            || filename.contains('/')
            || filename.contains('\\')
            || filename.contains("..")
        {
            return Err(format!("unsafe filename in SHA256SUMS.txt: {filename:?}"));
        }
        let file_path = dir.join(filename);
        let meta = fs::symlink_metadata(&file_path)
            .map_err(|e| format!("checksum target missing {}: {e}", file_path.display()))?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(format!(
                "checksum target is not a regular file: {}",
                file_path.display()
            ));
        }
        let bytes = fs::read(&file_path)
            .map_err(|e| format!("checksum target unreadable {}: {e}", file_path.display()))?;
        let actual_hex = sha256_hex(&bytes)?;
        if actual_hex != expected_hex {
            return Err(format!(
                "SHA-256 mismatch for {filename}: expected {expected_hex}, got {actual_hex}"
            ));
        }
        verified.insert(filename.to_string());
    }
    Ok(verified)
}

#[cfg(feature = "crypto")]
fn sha256_hex(bytes: &[u8]) -> Result<String, String> {
    use sha2::{Digest, Sha256};
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(out, "{b:02x}");
    }
    Ok(out)
}

#[cfg(not(feature = "crypto"))]
fn sha256_hex(bytes: &[u8]) -> Result<String, String> {
    use std::io::Write as _;
    let mut child = Command::new("shasum")
        .args(["-a", "256"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to run shasum: {e}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(bytes)
            .map_err(|e| format!("failed to write to shasum: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("shasum failed: {e}"))?;
    let line = String::from_utf8_lossy(&out.stdout);
    line.split_whitespace()
        .next()
        .map(|s| s.to_ascii_lowercase())
        .ok_or_else(|| "unexpected shasum output".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_sha256_manifest_accepts_valid_and_rejects_tampered() {
        let dir = env::temp_dir().join(format!("ibex-sha-test-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("hello.bin"), b"ibex").unwrap();
        let sums = dir.join("SHA256SUMS.txt");
        fs::write(
            &sums,
            "b71815eb41eb9a21e8291332f52c383e514ed8160f4ae0cbacfbc628a1f10941  hello.bin\n",
        )
        .unwrap();

        assert_eq!(verify_sha256_manifest(&dir, &sums).unwrap(), 1);

        fs::write(dir.join("hello.bin"), b"tampered").unwrap();
        let err = verify_sha256_manifest(&dir, &sums).unwrap_err();
        assert!(err.contains("SHA-256 mismatch"), "unexpected err: {err}");

        let _ = fs::remove_dir_all(&dir);
    }
}
