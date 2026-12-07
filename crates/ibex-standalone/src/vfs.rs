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
        self.files.is_empty() && self.dirs.is_empty()
    }

    pub fn len(&self) -> usize {
        self.files.len()
    }

    pub fn dir_len(&self) -> usize {
        self.dirs.len()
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

    /// Normalize a host-supplied lookup path strictly for VFS queries.
    /// Returns `None` for empty, relative, or NUL-containing paths so host OS paths
    /// (`""`, `"."`, `".."`, relative names) are never hijacked by the embedded VFS.
    pub fn normalize_lookup_path(raw: &str) -> Option<String> {
        if !raw.starts_with('/') || raw.contains('\0') {
            return None;
        }
        Some(Self::normalize_path(raw))
    }

    fn validate_bundle_path(raw: &str, allow_root: bool) -> Result<(), String> {
        const MAX_VFS_PATH_LEN: usize = 4096;
        const MAX_VFS_PATH_DEPTH: usize = 64;
        if raw.is_empty() || raw.len() > MAX_VFS_PATH_LEN {
            return Err("corrupt VFS bundle: invalid path length".to_string());
        }
        if !raw.starts_with('/') || raw.contains('\0') {
            return Err(format!("corrupt VFS bundle: invalid path {raw:?}"));
        }
        if !allow_root && raw == "/" {
            return Err("corrupt VFS bundle: file cannot be mounted at root `/`".to_string());
        }
        if raw.split('/').filter(|s| !s.is_empty()).count() > MAX_VFS_PATH_DEPTH {
            return Err(format!(
                "corrupt VFS bundle: path depth exceeds limit ({MAX_VFS_PATH_DEPTH})"
            ));
        }
        if raw != Self::normalize_path(raw) {
            return Err(format!("corrupt VFS bundle: non-canonical path {raw:?}"));
        }
        Ok(())
    }

    fn check_no_file_dir_conflict(&self, norm: &str, is_dir: bool) -> Result<(), String> {
        if !is_dir {
            if norm == "/" {
                return Err("VFS file cannot be mounted at root `/`".to_string());
            }
            if self.dirs.contains(norm) {
                return Err(format!(
                    "VFS path {norm:?} conflicts with an existing directory"
                ));
            }
        } else if self.files.contains_key(norm) {
            return Err(format!(
                "VFS directory {norm:?} conflicts with an existing file"
            ));
        }

        let mut cur = String::new();
        let segs: Vec<&str> = norm.split('/').filter(|s| !s.is_empty()).collect();
        for seg in &segs[..segs.len().saturating_sub(1)] {
            cur.push('/');
            cur.push_str(seg);
            if self.files.contains_key(&cur) {
                return Err(format!(
                    "VFS path {norm:?} conflicts with ancestor file {cur:?}"
                ));
            }
        }
        Ok(())
    }

    /// Insert a directory at `mount_path` and register non-root ancestor directories.
    /// Root `"/"` is only registered when explicitly mounted so embedding under `/$ibex/...`
    /// never shadows host OS `"/"`.
    pub fn insert_dir(&mut self, mount_path: &str) {
        let norm = Self::normalize_path(mount_path);
        if norm == "/" {
            self.dirs.insert("/".to_string());
            return;
        }
        let mut cur = String::new();
        for seg in norm.split('/').filter(|s| !s.is_empty()) {
            cur.push('/');
            cur.push_str(seg);
            self.dirs.insert(cur.clone());
        }
    }

    /// Insert a single file at `mount_path` and register non-root ancestor directories.
    pub fn insert_file(&mut self, mount_path: &str, data: Vec<u8>) {
        let norm = Self::normalize_path(mount_path);
        if norm == "/" {
            return;
        }
        let mut cur = String::new();
        let segs: Vec<&str> = norm.split('/').filter(|s| !s.is_empty()).collect();
        for seg in &segs[..segs.len().saturating_sub(1)] {
            cur.push('/');
            cur.push_str(seg);
            self.dirs.insert(cur.clone());
        }
        self.files.insert(norm, data);
    }

    fn register_dir_bounded(
        &mut self,
        dir: &str,
        max_dirs: usize,
        total_path_bytes: &mut usize,
        max_path_bytes: usize,
    ) -> Result<(), String> {
        if self.dirs.contains(dir) {
            return Ok(());
        }
        if self.dirs.len() >= max_dirs {
            return Err(format!(
                "corrupt VFS bundle: expanded directory count exceeds limit ({max_dirs})"
            ));
        }
        let next_bytes = total_path_bytes
            .checked_add(dir.len())
            .ok_or_else(|| "corrupt VFS bundle: path byte budget overflow".to_string())?;
        if next_bytes > max_path_bytes {
            return Err(format!(
                "corrupt VFS bundle: total VFS path bytes exceed limit ({max_path_bytes})"
            ));
        }
        *total_path_bytes = next_bytes;
        self.dirs.insert(dir.to_string());
        Ok(())
    }

    /// Recursively pack a host file or directory into the VFS at `mount_prefix`.
    pub fn add_host_path(&mut self, host_path: &Path, mount_prefix: &str) -> Result<usize, String> {
        let meta = fs::metadata(host_path)
            .map_err(|e| format!("--embed cannot stat {}: {e}", host_path.display()))?;
        if meta.is_file() {
            let norm = Self::normalize_path(mount_prefix);
            self.check_no_file_dir_conflict(&norm, false)
                .map_err(|e| format!("--embed {e}"))?;
            let bytes = fs::read(host_path)
                .map_err(|e| format!("--embed cannot read {}: {e}", host_path.display()))?;
            self.insert_file(&norm, bytes);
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
        self.check_no_file_dir_conflict(&norm_dir, true)
            .map_err(|e| format!("--embed {e}"))?;
        self.insert_dir(&norm_dir);
        let mut entries: Vec<_> = fs::read_dir(dir)
            .map_err(|e| format!("--embed readdir {}: {e}", dir.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("--embed readdir entry: {e}"))?;
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            let path = entry.path();
            let name = entry.file_name().to_string_lossy().into_owned();
            let child_mount = if norm_dir == "/" {
                format!("/{name}")
            } else {
                format!("{norm_dir}/{name}")
            };
            let ft = entry
                .file_type()
                .map_err(|e| format!("--embed file_type {}: {e}", path.display()))?;
            if ft.is_dir() {
                self.add_dir_recursive(&path, &child_mount, count)?;
            } else if ft.is_file() {
                let norm_child = Self::normalize_path(&child_mount);
                self.check_no_file_dir_conflict(&norm_child, false)
                    .map_err(|e| format!("--embed {e}"))?;
                let bytes =
                    fs::read(&path).map_err(|e| format!("--embed read {}: {e}", path.display()))?;
                self.insert_file(&norm_child, bytes);
                *count += 1;
            }
        }
        Ok(())
    }

    pub fn read_file(&self, path: &str) -> Option<&[u8]> {
        if self.files.is_empty() {
            return None;
        }
        let norm = Self::normalize_lookup_path(path)?;
        self.files.get(&norm).map(|v| v.as_slice())
    }

    pub fn exists(&self, path: &str) -> bool {
        if self.is_empty() {
            return false;
        }
        let Some(norm) = Self::normalize_lookup_path(path) else {
            return false;
        };
        self.files.contains_key(&norm) || self.dirs.contains(&norm)
    }

    /// Returns `Some((byte_len, is_dir))` if `path` exists in the VFS.
    pub fn stat(&self, path: &str) -> Option<(u64, bool)> {
        if self.is_empty() {
            return None;
        }
        let norm = Self::normalize_lookup_path(path)?;
        if let Some(bytes) = self.files.get(&norm) {
            return Some((bytes.len() as u64, false));
        }
        if self.dirs.contains(&norm) {
            return Some((0, true));
        }
        None
    }

    /// List direct (or recursive) entries of a VFS directory as `(name, parent, is_file, is_dir)`.
    pub fn readdir(
        &self,
        path: &str,
        recursive: bool,
    ) -> Option<Vec<(String, String, bool, bool)>> {
        if self.is_empty() {
            return None;
        }
        let norm = Self::normalize_lookup_path(path)?;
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
        for dpath in &self.dirs {
            if let Some(rest) = dpath.strip_prefix(&prefix)
                && !rest.is_empty()
            {
                if !recursive {
                    let first = rest.split_once('/').map(|(f, _)| f).unwrap_or(rest);
                    seen.entry(first.to_string())
                        .or_insert_with(|| (norm.clone(), false, true));
                } else {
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
        let mut has_child: BTreeSet<&str> = BTreeSet::new();
        for path in self.files.keys().chain(self.dirs.iter()) {
            if path != "/" {
                let parent = match path.rfind('/') {
                    Some(0) | None => "/",
                    Some(idx) => &path[..idx],
                };
                has_child.insert(parent);
            }
        }
        let empty_dirs: Vec<&String> = self
            .dirs
            .iter()
            .filter(|d| !has_child.contains(d.as_str()))
            .collect();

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
        out.extend_from_slice(&(empty_dirs.len() as u32).to_le_bytes());
        for dir in empty_dirs {
            let pb = dir.as_bytes();
            out.extend_from_slice(&(pb.len() as u32).to_le_bytes());
            out.extend_from_slice(pb);
        }
        out
    }

    /// Decode a `FLAG_HAS_VFS` container buffer back into `(ibc_bytes, EmbeddedVfs)`.
    pub fn decode_bundle(buf: &[u8]) -> Result<(Vec<u8>, Self), String> {
        const MAX_VFS_FILES: usize = 65_536;
        const MAX_VFS_DIRS: usize = 65_536;
        const MAX_VFS_TOTAL_PATH_BYTES: usize = 16 * 1024 * 1024;
        let mut total_path_bytes = 0usize;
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
        let read_path = |pos: &mut usize| -> Result<String, String> {
            let plen = read_u32(pos)? as usize;
            let pend = pos
                .checked_add(plen)
                .ok_or_else(|| "corrupt VFS bundle: path length overflow".to_string())?;
            if pend > buf.len() {
                return Err("corrupt VFS bundle: truncated path".to_string());
            }
            let path = std::str::from_utf8(&buf[*pos..pend])
                .map_err(|_| "corrupt VFS bundle: invalid UTF-8 path".to_string())?
                .to_string();
            *pos = pend;
            Ok(path)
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
            let path = read_path(&mut pos)?;
            Self::validate_bundle_path(&path, false)?;

            let dlen = read_u32(&mut pos)? as usize;
            let dend = pos
                .checked_add(dlen)
                .ok_or_else(|| "corrupt VFS bundle: data length overflow".to_string())?;
            if dend > buf.len() {
                return Err("corrupt VFS bundle: truncated file data".to_string());
            }
            let data = buf[pos..dend].to_vec();
            pos = dend;

            if vfs.files.contains_key(&path) {
                return Err(format!("corrupt VFS bundle: duplicate file path {path:?}"));
            }
            vfs.check_no_file_dir_conflict(&path, false)
                .map_err(|e| format!("corrupt VFS bundle: {e}"))?;
            let segs: Vec<&str> = path.split('/').filter(|s| !s.is_empty()).collect();
            let mut cur = String::new();
            for seg in &segs[..segs.len().saturating_sub(1)] {
                cur.push('/');
                cur.push_str(seg);
                vfs.register_dir_bounded(&cur, MAX_VFS_DIRS, &mut total_path_bytes, MAX_VFS_TOTAL_PATH_BYTES)?;
            }
            let next_bytes = total_path_bytes
                .checked_add(path.len())
                .ok_or_else(|| "corrupt VFS bundle: path byte budget overflow".to_string())?;
            if next_bytes > MAX_VFS_TOTAL_PATH_BYTES {
                return Err(format!(
                    "corrupt VFS bundle: total VFS path bytes exceed limit ({MAX_VFS_TOTAL_PATH_BYTES})"
                ));
            }
            total_path_bytes = next_bytes;
            vfs.files.insert(path, data);
        }

        let dir_count = read_u32(&mut pos)? as usize;
        if dir_count > MAX_VFS_DIRS {
            return Err(format!(
                "corrupt VFS bundle: directory count {dir_count} exceeds limit ({MAX_VFS_DIRS})"
            ));
        }
        let mut seen_dirs: BTreeSet<String> = BTreeSet::new();
        for _ in 0..dir_count {
            let path = read_path(&mut pos)?;
            Self::validate_bundle_path(&path, true)?;
            if !seen_dirs.insert(path.clone()) {
                return Err(format!(
                    "corrupt VFS bundle: duplicate directory path {path:?}"
                ));
            }
            vfs.check_no_file_dir_conflict(&path, true)
                .map_err(|e| format!("corrupt VFS bundle: {e}"))?;
            if path == "/" {
                vfs.register_dir_bounded("/", MAX_VFS_DIRS, &mut total_path_bytes, MAX_VFS_TOTAL_PATH_BYTES)?;
            } else {
                let mut cur = String::new();
                for seg in path.split('/').filter(|s| !s.is_empty()) {
                    cur.push('/');
                    cur.push_str(seg);
                    vfs.register_dir_bounded(&cur, MAX_VFS_DIRS, &mut total_path_bytes, MAX_VFS_TOTAL_PATH_BYTES)?;
                }
            }
        }

        if pos != buf.len() {
            return Err("corrupt VFS bundle: unexpected trailing bytes".to_string());
        }
        Ok((ibc_bytes, vfs))
    }
}
