//! Embedded read-only virtual filesystem (`VFS`) packed inside standalone `IBEXBIN1` executables
//! (`ibex-build --embed <src>[=<mount>]`, `LLP 0019` Phase 1).
//!
//! Default mount root is `/$ibex/<basename>`. `fs.readFileSync`, `fs.existsSync`, `fs.statSync`,
//! `fs.readdirSync`, `fs.accessSync`, and `fs.realpathSync` transparently serve embedded files
//! before falling through to the host OS filesystem.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, Default)]
pub struct EmbeddedVfs {
    files: BTreeMap<String, Vec<u8>>,
    dirs: BTreeSet<String>,
}

impl EmbeddedVfs {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// Normalize a virtual path (`/$ibex/a//b/` -> `/$ibex/a/b`).
    pub fn normalize_path(raw: &str) -> String {
        let mut parts: Vec<&str> = Vec::new();
        for seg in raw.split('/') {
            match seg {
                "" | "." => {}
                ".." => {
                    parts.pop();
                }
                s => parts.push(s),
            }
        }
        format!("/{}", parts.join("/"))
    }

    /// Insert a single file at `mount_path` and register all ancestor directories.
    pub fn insert_file(&mut self, mount_path: &str, data: Vec<u8>) {
        let norm = Self::normalize_path(mount_path);
        self.dirs.insert("/".to_string());
        let mut cur = String::new();
        let segs: Vec<&str> = norm.split('/').filter(|s| !s.is_empty()).collect();
        for seg in &segs[..segs.len().saturating_sub(1)] {
            cur.push('/');
            cur.push_str(seg);
            self.dirs.insert(cur.clone());
        }
        self.files.insert(norm, data);
    }

    /// Recursively pack a host file or directory into the VFS at `mount_prefix`.
    pub fn add_host_path(&mut self, host_path: &Path, mount_prefix: &str) -> Result<usize, String> {
        let meta = fs::metadata(host_path)
            .map_err(|e| format!("--embed cannot stat {}: {e}", host_path.display()))?;
        if meta.is_file() {
            let bytes = fs::read(host_path)
                .map_err(|e| format!("--embed cannot read {}: {e}", host_path.display()))?;
            self.insert_file(mount_prefix, bytes);
            return Ok(1);
        }
        if meta.is_dir() {
            let mut count = 0usize;
            self.add_dir_recursive(host_path, mount_prefix, &mut count)?;
            return Ok(count);
        }
        Err(format!(
            "--embed path is neither file nor directory: {}",
            host_path.display()
        ))
    }

    fn add_dir_recursive(
        &mut self,
        dir: &Path,
        mount_prefix: &str,
        count: &mut usize,
    ) -> Result<(), String> {
        let norm_dir = Self::normalize_path(mount_prefix);
        self.dirs.insert(norm_dir.clone());
        let mut entries: Vec<_> = fs::read_dir(dir)
            .map_err(|e| format!("--embed readdir {}: {e}", dir.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("--embed readdir entry: {e}"))?;
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            let path = entry.path();
            let name = entry.file_name().to_string_lossy().into_owned();
            let child_mount = format!("{norm_dir}/{name}");
            let ft = entry
                .file_type()
                .map_err(|e| format!("--embed file_type {}: {e}", path.display()))?;
            if ft.is_dir() {
                self.add_dir_recursive(&path, &child_mount, count)?;
            } else if ft.is_file() {
                let bytes = fs::read(&path)
                    .map_err(|e| format!("--embed read {}: {e}", path.display()))?;
                self.insert_file(&child_mount, bytes);
                *count += 1;
            }
        }
        Ok(())
    }

    pub fn read_file(&self, path: &str) -> Option<&[u8]> {
        if self.files.is_empty() {
            return None;
        }
        let norm = Self::normalize_path(path);
        self.files.get(&norm).map(|v| v.as_slice())
    }

    pub fn exists(&self, path: &str) -> bool {
        if self.files.is_empty() {
            return false;
        }
        let norm = Self::normalize_path(path);
        self.files.contains_key(&norm) || self.dirs.contains(&norm)
    }

    /// Returns `Some((byte_len, is_dir))` if `path` exists in the VFS.
    pub fn stat(&self, path: &str) -> Option<(u64, bool)> {
        if self.files.is_empty() {
            return None;
        }
        let norm = Self::normalize_path(path);
        if let Some(bytes) = self.files.get(&norm) {
            return Some((bytes.len() as u64, false));
        }
        if self.dirs.contains(&norm) {
            return Some((0, true));
        }
        None
    }

    /// List direct (or recursive) entries of a VFS directory as `(name, parent, is_file, is_dir)`.
    pub fn readdir(&self, path: &str, recursive: bool) -> Option<Vec<(String, String, bool, bool)>> {
        if self.files.is_empty() {
            return None;
        }
        let norm = Self::normalize_path(path);
        if !self.dirs.contains(&norm) {
            return None;
        }
        let prefix = if norm == "/" {
            "/".to_string()
        } else {
            format!("{norm}/")
        };

        let mut seen: BTreeMap<String, (String, bool, bool)> = BTreeMap::new();
        for fpath in self.files.keys() {
            if let Some(rest) = fpath.strip_prefix(&prefix) {
                if !recursive {
                    if let Some((first, _)) = rest.split_once('/') {
                        seen.entry(first.to_string())
                            .or_insert_with(|| (norm.clone(), false, true));
                    } else {
                        seen.insert(rest.to_string(), (norm.clone(), true, false));
                    }
                } else {
                    let parent = match fpath.rfind('/') {
                        Some(0) | None => "/".to_string(),
                        Some(idx) => fpath[..idx].to_string(),
                    };
                    seen.insert(rest.to_string(), (parent, true, false));
                }
            }
        }
        if recursive {
            for dpath in &self.dirs {
                if let Some(rest) = dpath.strip_prefix(&prefix)
                    && !rest.is_empty()
                {
                    let parent = match dpath.rfind('/') {
                        Some(0) | None => "/".to_string(),
                        Some(idx) => dpath[..idx].to_string(),
                    };
                    seen.entry(rest.to_string())
                        .or_insert_with(|| (parent, false, true));
                }
            }
        }
        Some(
            seen.into_iter()
                .map(|(name, (parent, is_f, is_d))| (name, parent, is_f, is_d))
                .collect(),
        )
    }

    /// Encode `(ibc_bytes, vfs)` into a single container buffer for `FLAG_HAS_VFS`.
    pub fn encode_bundle(&self, ibc_bytes: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(ibc_bytes.len() + 64);
        out.extend_from_slice(&(ibc_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(ibc_bytes);
        out.extend_from_slice(&(self.files.len() as u32).to_le_bytes());
        for (path, data) in &self.files {
            let pb = path.as_bytes();
            out.extend_from_slice(&(pb.len() as u32).to_le_bytes());
            out.extend_from_slice(pb);
            out.extend_from_slice(&(data.len() as u32).to_le_bytes());
            out.extend_from_slice(data);
        }
        out
    }

    /// Decode a `FLAG_HAS_VFS` container buffer back into `(ibc_bytes, EmbeddedVfs)`.
    pub fn decode_bundle(buf: &[u8]) -> Result<(Vec<u8>, Self), String> {
        const MAX_VFS_FILES: usize = 65_536;
        let mut pos = 0usize;
        let read_u32 = |pos: &mut usize| -> Result<u32, String> {
            let end = pos
                .checked_add(4)
                .ok_or_else(|| "corrupt VFS bundle: offset overflow".to_string())?;
            if end > buf.len() {
                return Err("corrupt VFS bundle: truncated u32".to_string());
            }
            let v = u32::from_le_bytes(buf[*pos..end].try_into().unwrap());
            *pos = end;
            Ok(v)
        };

        let ibc_len = read_u32(&mut pos)? as usize;
        let ibc_end = pos
            .checked_add(ibc_len)
            .ok_or_else(|| "corrupt VFS bundle: .ibc length overflow".to_string())?;
        if ibc_end > buf.len() {
            return Err("corrupt VFS bundle: truncated .ibc payload".to_string());
        }
        let ibc_bytes = buf[pos..ibc_end].to_vec();
        pos = ibc_end;

        let file_count = read_u32(&mut pos)? as usize;
        if file_count > MAX_VFS_FILES {
            return Err(format!(
                "corrupt VFS bundle: file count {file_count} exceeds limit ({MAX_VFS_FILES})"
            ));
        }
        let mut vfs = Self::new();
        for _ in 0..file_count {
            let plen = read_u32(&mut pos)? as usize;
            let pend = pos
                .checked_add(plen)
                .ok_or_else(|| "corrupt VFS bundle: path length overflow".to_string())?;
            if pend > buf.len() {
                return Err("corrupt VFS bundle: truncated path".to_string());
            }
            let path = std::str::from_utf8(&buf[pos..pend])
                .map_err(|_| "corrupt VFS bundle: invalid UTF-8 path".to_string())?
                .to_string();
            pos = pend;

            let dlen = read_u32(&mut pos)? as usize;
            let dend = pos
                .checked_add(dlen)
                .ok_or_else(|| "corrupt VFS bundle: data length overflow".to_string())?;
            if dend > buf.len() {
                return Err("corrupt VFS bundle: truncated file data".to_string());
            }
            let data = buf[pos..dend].to_vec();
            pos = dend;
            vfs.insert_file(&path, data);
        }
        Ok((ibc_bytes, vfs))
    }
}
