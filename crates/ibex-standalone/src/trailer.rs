//! Self-contained executable trailer format (`IBEXBIN1`) for appending `.ibc` bytecode to a
//! prebuilt `ibex-stub` binary (`LLP 0019`).
//!
//! Layout at end of executable:
//! ```text
//! [ original Mach-O / ELF stub binary ]
//! [ payload bytes (raw or gzip-compressed .ibc) ]
//! [ 32-byte footer:
//!     payload_offset: u64 LE
//!     payload_len:    u64 LE
//!     flags:          u32 LE  (bit 0 = gzip, bit 1 = no_lockdown, bit 2 = web_fetch)
//!     reserved:       u32 LE  (0)
//!     magic:          [u8; 8] = *b"IBEXBIN1"
//! ]
//! ```
//!
//! @ref LLP 0019#31-build--packaging-pipeline — prebuilt stub trailer format

use crate::vfs::EmbeddedVfs;
use flate2::Compression;
use flate2::read::GzDecoder;
use flate2::write::GzEncoder;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static TRAILER_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub const TRAILER_MAGIC: [u8; 8] = *b"IBEXBIN1";
pub const FOOTER_LEN: usize = 32;

pub const FLAG_GZIP: u32 = 1 << 0;
pub const FLAG_NO_LOCKDOWN: u32 = 1 << 1;
pub const FLAG_WEB_FETCH: u32 = 1 << 2;
pub const FLAG_SNAPSHOT: u32 = 1 << 3;
pub const FLAG_NET: u32 = 1 << 4;
pub const FLAG_CRYPTO: u32 = 1 << 5;
pub const FLAG_HAS_VFS: u32 = 1 << 6;
pub const FLAG_SQLITE: u32 = 1 << 7;

/// Maximum embedded payload accepted on startup (64 MiB uncompressed).
const MAX_PAYLOAD_BYTES: usize = 64 * 1024 * 1024;

#[derive(Debug, Clone)]
pub struct EmbeddedPayload {
    pub ibc_bytes: Vec<u8>,
    pub vfs: EmbeddedVfs,
    pub flags: u32,
}

#[derive(Debug, Clone, Copy)]
pub struct PackageStats {
    pub stub_bytes: u64,
    pub raw_ibc_bytes: u64,
    pub stored_payload_bytes: u64,
    pub final_binary_bytes: u64,
    pub gzip: bool,
}

/// Package `ibc_bytes` (plus optional [`EmbeddedVfs`]) onto `stub_path`.
pub fn append_payload_with_vfs(
    stub_path: &Path,
    out_path: &Path,
    ibc_bytes: &[u8],
    vfs: Option<&EmbeddedVfs>,
    gzip: bool,
    extra_flags: u32,
) -> Result<PackageStats, String> {
    if let Some(v) = vfs
        && !v.is_empty()
    {
        let combined = v.encode_bundle(ibc_bytes);
        return append_payload(
            stub_path,
            out_path,
            &combined,
            gzip,
            extra_flags | FLAG_HAS_VFS,
        );
    }
    append_payload(
        stub_path,
        out_path,
        ibc_bytes,
        gzip,
        extra_flags & !FLAG_HAS_VFS,
    )
}

/// Package `ibc_bytes` onto `stub_path`, writing a runnable standalone executable to `out_path`.
pub fn append_payload(
    stub_path: &Path,
    out_path: &Path,
    ibc_bytes: &[u8],
    gzip: bool,
    extra_flags: u32,
) -> Result<PackageStats, String> {
    let stub_bytes = fs::read(stub_path)
        .map_err(|e| format!("failed to read stub {}: {e}", stub_path.display()))?;
    let payload_offset = stub_bytes.len() as u64;

    let (stored, flags) = if gzip {
        let mut enc = GzEncoder::new(Vec::new(), Compression::best());
        enc.write_all(ibc_bytes)
            .map_err(|e| format!("gzip compress failed: {e}"))?;
        let gz = enc
            .finish()
            .map_err(|e| format!("gzip finish failed: {e}"))?;
        (gz, extra_flags | FLAG_GZIP)
    } else {
        (ibc_bytes.to_vec(), extra_flags & !FLAG_GZIP)
    };

    let payload_len = stored.len() as u64;
    let mut footer = [0u8; FOOTER_LEN];
    footer[0..8].copy_from_slice(&payload_offset.to_le_bytes());
    footer[8..16].copy_from_slice(&payload_len.to_le_bytes());
    footer[16..20].copy_from_slice(&flags.to_le_bytes());
    footer[20..24].copy_from_slice(&0u32.to_le_bytes());
    footer[24..32].copy_from_slice(&TRAILER_MAGIC);

    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
    }

    // Write to a fresh sibling file and atomically rename onto `out_path`.
    // On macOS arm64, overwriting an already-executed Mach-O inode in place triggers an
    // AMFI stale-vnode SIGKILL (exit 137); atomic rename always allocates a fresh inode.
    let nonce = format!(
        "{}-{:x}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0),
        TRAILER_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    );
    let tmp_name = format!(
        ".{}.ibex-tmp-{nonce}",
        out_path
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_else(|| "out".to_string()),
    );
    let tmp_path = out_path.with_file_name(tmp_name);

    {
        let mut out = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
            .map_err(|e| format!("failed to create {}: {e}", tmp_path.display()))?;
        out.write_all(&stub_bytes)
            .and_then(|()| out.write_all(&stored))
            .and_then(|()| out.write_all(&footer))
            .and_then(|()| out.flush())
            .map_err(|e| {
                let _ = fs::remove_file(&tmp_path);
                format!("failed to write {}: {e}", tmp_path.display())
            })?;
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let perms = fs::Permissions::from_mode(0o755);
        fs::set_permissions(&tmp_path, perms).map_err(|e| {
            let _ = fs::remove_file(&tmp_path);
            format!("failed to chmod +x {}: {e}", tmp_path.display())
        })?;
    }

    fs::rename(&tmp_path, out_path).map_err(|e| {
        let _ = fs::remove_file(&tmp_path);
        format!(
            "failed to rename {} -> {}: {e}",
            tmp_path.display(),
            out_path.display()
        )
    })?;

    Ok(PackageStats {
        stub_bytes: payload_offset,
        raw_ibc_bytes: ibc_bytes.len() as u64,
        stored_payload_bytes: payload_len,
        final_binary_bytes: payload_offset + payload_len + FOOTER_LEN as u64,
        gzip,
    })
}

/// Inspect `exe_path` for an appended `IBEXBIN1` payload. Returns `Ok(None)` when no trailer exists.
pub fn read_embedded_payload(exe_path: &Path) -> Result<Option<EmbeddedPayload>, String> {
    let mut f =
        File::open(exe_path).map_err(|e| format!("failed to open {}: {e}", exe_path.display()))?;
    let file_len = f
        .metadata()
        .map_err(|e| format!("failed to stat {}: {e}", exe_path.display()))?
        .len();
    if file_len < FOOTER_LEN as u64 {
        return Ok(None);
    }

    f.seek(SeekFrom::End(-(FOOTER_LEN as i64)))
        .map_err(|e| format!("failed to seek trailer: {e}"))?;
    let mut footer = [0u8; FOOTER_LEN];
    f.read_exact(&mut footer)
        .map_err(|e| format!("failed to read trailer: {e}"))?;

    if footer[24..32] != TRAILER_MAGIC {
        return Ok(None);
    }

    let payload_offset = u64::from_le_bytes(footer[0..8].try_into().unwrap());
    let payload_len = u64::from_le_bytes(footer[8..16].try_into().unwrap());
    let flags = u32::from_le_bytes(footer[16..20].try_into().unwrap());

    let expected_end = payload_offset
        .checked_add(payload_len)
        .and_then(|v| v.checked_add(FOOTER_LEN as u64))
        .ok_or_else(|| "corrupt trailer: integer overflow".to_string())?;
    if expected_end != file_len || payload_len > MAX_PAYLOAD_BYTES as u64 {
        return Err("corrupt trailer: payload bounds mismatch".to_string());
    }

    f.seek(SeekFrom::Start(payload_offset))
        .map_err(|e| format!("failed to seek payload: {e}"))?;
    let mut raw = vec![0u8; payload_len as usize];
    f.read_exact(&mut raw)
        .map_err(|e| format!("failed to read payload: {e}"))?;

    let raw_payload = if (flags & FLAG_GZIP) != 0 {
        let dec = GzDecoder::new(&raw[..]);
        let mut out = Vec::new();
        dec.take((MAX_PAYLOAD_BYTES + 1) as u64)
            .read_to_end(&mut out)
            .map_err(|e| format!("failed to gunzip embedded .ibc: {e}"))?;
        if out.len() > MAX_PAYLOAD_BYTES {
            return Err("embedded .ibc exceeds 64 MiB limit".to_string());
        }
        out
    } else {
        raw
    };

    let (ibc_bytes, vfs) = if (flags & FLAG_HAS_VFS) != 0 {
        EmbeddedVfs::decode_bundle(&raw_payload)?
    } else {
        (raw_payload, EmbeddedVfs::new())
    };

    Ok(Some(EmbeddedPayload {
        ibc_bytes,
        vfs,
        flags,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trailer_roundtrip_gzip_and_raw() {
        let tmp = std::env::temp_dir().join(format!("ibex-trailer-test-{}", std::process::id()));
        let _ = fs::create_dir_all(&tmp);
        let stub = tmp.join("stub.bin");
        let out_gz = tmp.join("out_gz.bin");
        let out_raw = tmp.join("out_raw.bin");

        fs::write(&stub, b"FAKE_STUB_BINARY_CONTENT_1234567890").unwrap();
        assert!(read_embedded_payload(&stub).unwrap().is_none());

        let sample_ibc: Vec<u8> = b"IBC0_SAMPLE_BYTECODE_".repeat(500);
        let st_gz = append_payload(&stub, &out_gz, &sample_ibc, true, FLAG_WEB_FETCH).unwrap();
        assert!(st_gz.stored_payload_bytes < st_gz.raw_ibc_bytes);
        let got_gz = read_embedded_payload(&out_gz).unwrap().unwrap();
        assert_eq!(got_gz.ibc_bytes, sample_ibc);
        assert_eq!(got_gz.flags & FLAG_WEB_FETCH, FLAG_WEB_FETCH);
        assert_eq!(got_gz.flags & FLAG_GZIP, FLAG_GZIP);

        let st_raw = append_payload(&stub, &out_raw, &sample_ibc, false, FLAG_NO_LOCKDOWN).unwrap();
        assert_eq!(st_raw.stored_payload_bytes, sample_ibc.len() as u64);
        let got_raw = read_embedded_payload(&out_raw).unwrap().unwrap();
        assert_eq!(got_raw.ibc_bytes, sample_ibc);
        assert_eq!(got_raw.flags, FLAG_NO_LOCKDOWN);

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn trailer_vfs_roundtrips_empty_and_nested_empty_directories() {
        let tmp =
            std::env::temp_dir().join(format!("ibex-trailer-vfs-dirs-{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        let assets = tmp.join("assets");
        fs::create_dir_all(assets.join("empty")).unwrap();
        fs::create_dir_all(assets.join("nested").join("deep_empty")).unwrap();
        fs::write(assets.join("marker"), b"ok").unwrap();

        let only_empty = tmp.join("only_empty");
        fs::create_dir_all(only_empty.join("sub_empty")).unwrap();

        let stub = tmp.join("stub.bin");
        fs::write(&stub, b"FAKE_STUB_BINARY_CONTENT").unwrap();
        let sample_ibc = b"IBC0_TEST_PAYLOAD";

        // 1. Mixed file + empty dir + nested empty dir
        let mut vfs = EmbeddedVfs::new();
        let count = vfs.add_host_path(&assets, "/$ibex/assets").unwrap();
        assert_eq!(count, 1);
        let out_mixed = tmp.join("mixed.bin");
        append_payload_with_vfs(&stub, &out_mixed, sample_ibc, Some(&vfs), true, 0).unwrap();
        let got = read_embedded_payload(&out_mixed).unwrap().unwrap();
        assert_eq!(got.flags & FLAG_HAS_VFS, FLAG_HAS_VFS);
        assert!(got.vfs.exists("/$ibex/assets/marker"));
        assert!(got.vfs.exists("/$ibex/assets/empty"));
        assert!(got.vfs.exists("/$ibex/assets/nested"));
        assert!(got.vfs.exists("/$ibex/assets/nested/deep_empty"));
        assert_eq!(got.vfs.stat("/$ibex/assets/empty"), Some((0, true)));
        assert_eq!(
            got.vfs.stat("/$ibex/assets/nested/deep_empty"),
            Some((0, true))
        );
        let direct: Vec<String> = got
            .vfs
            .readdir("/$ibex/assets", false)
            .unwrap()
            .into_iter()
            .map(|e| e.0)
            .collect();
        assert_eq!(direct, vec!["empty", "marker", "nested"]);
        assert_eq!(got.vfs.readdir("/$ibex/assets/empty", false), Some(vec![]));
        let rec: Vec<String> = got
            .vfs
            .readdir("/$ibex/assets", true)
            .unwrap()
            .into_iter()
            .map(|e| e.0)
            .collect();
        assert_eq!(rec, vec!["empty", "marker", "nested", "nested/deep_empty"]);

        // 2. Empty-only VFS (zero files, only empty directories)
        let mut empty_vfs = EmbeddedVfs::new();
        let empty_count = empty_vfs
            .add_host_path(&only_empty, "/$ibex/only_empty")
            .unwrap();
        assert_eq!(empty_count, 0);
        assert!(!empty_vfs.is_empty());
        let out_empty = tmp.join("empty_only.bin");
        append_payload_with_vfs(&stub, &out_empty, sample_ibc, Some(&empty_vfs), false, 0).unwrap();
        let got_empty = read_embedded_payload(&out_empty).unwrap().unwrap();
        assert_eq!(got_empty.flags & FLAG_HAS_VFS, FLAG_HAS_VFS);
        assert!(got_empty.vfs.exists("/$ibex/only_empty"));
        assert!(got_empty.vfs.exists("/$ibex/only_empty/sub_empty"));
        assert_eq!(
            got_empty.vfs.stat("/$ibex/only_empty/sub_empty"),
            Some((0, true))
        );
        let entries: Vec<String> = got_empty
            .vfs
            .readdir("/$ibex/only_empty", false)
            .unwrap()
            .into_iter()
            .map(|e| e.0)
            .collect();
        assert_eq!(entries, vec!["sub_empty"]);
        assert_eq!(
            got_empty.vfs.readdir("/$ibex/only_empty/sub_empty", false),
            Some(vec![])
        );

        let _ = fs::remove_dir_all(&tmp);
    }
}
