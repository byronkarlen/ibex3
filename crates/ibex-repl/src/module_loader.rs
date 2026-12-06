//! Filesystem & `node_modules` `ModuleResolver` for the ibex3 REPL.
//!
//! Resolves relative paths (`./foo`, `../bar`), absolute paths, `file://` URLs, TypeScript `.js` ->
//! `.ts`/`.tsx` extension remapping, directory `index.*`, `.json`, CommonJS, and `node_modules`
//! packages (`package.json` `exports`, `module`, `main`).

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

use ibex_compile::{ImportKind, ModuleFormat, ModuleResolver, ResolveError, ResolveRequest, ResolvedModule};

const PROBE_EXTENSIONS: &[&str] = &[
    "ts", "tsx", "mts", "cts", "js", "mjs", "cjs", "jsx", "json",
];

const INDEX_FILES: &[&str] = &[
    "index.ts",
    "index.tsx",
    "index.mts",
    "index.cts",
    "index.js",
    "index.mjs",
    "index.cjs",
    "index.jsx",
    "index.json",
];

/// Host filesystem + `node_modules` resolver for interactive REPL imports.
pub struct FsModuleResolver {
    base_dir: PathBuf,
}

impl FsModuleResolver {
    pub fn new(base_dir: PathBuf) -> Self {
        Self { base_dir }
    }

    /// Resolve a specifier relative to `importer_path` (or `self.base_dir` if `None`) to a
    /// canonical filesystem path.
    pub fn resolve_path(
        &self,
        specifier: &str,
        importer_path: Option<&Path>,
        import_kind: ImportKind,
    ) -> Result<PathBuf, ResolveError> {
        let spec = specifier.trim();
        if spec.is_empty() {
            return Err(ResolveError::new("empty module specifier"));
        }

        let from_dir = importer_path
            .and_then(|p| p.parent())
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(&self.base_dir);

        // `file://` URL
        if let Some(rest) = spec.strip_prefix("file://") {
            let p = PathBuf::from(percent_decode(rest));
            return probe_file_or_dir(&p)
                .ok_or_else(|| ResolveError::new(format!("cannot find module '{spec}'")));
        }

        // Relative or absolute filesystem path
        if spec.starts_with("./")
            || spec.starts_with("../")
            || spec == "."
            || spec == ".."
            || spec.starts_with('/')
        {
            let candidate = if spec.starts_with('/') {
                PathBuf::from(spec)
            } else {
                from_dir.join(spec)
            };
            return probe_file_or_dir(&candidate).ok_or_else(|| {
                ResolveError::new(format!(
                    "cannot find module '{spec}' (searched from '{}')",
                    from_dir.display()
                ))
            });
        }

        // Bare specifier -> walk up `node_modules`
        if let Some(found) = resolve_node_modules(spec, from_dir, import_kind) {
            return Ok(found);
        }

        // Convenience fallback: allow bare local path like `foo.ts` in cwd if it exists directly.
        if let Some(found) = probe_file_or_dir(&from_dir.join(spec)) {
            return Ok(found);
        }

        Err(ResolveError::new(format!(
            "cannot resolve module '{spec}' from '{}'",
            from_dir.display()
        )))
    }
}

impl ModuleResolver for FsModuleResolver {
    fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
        let importer_path = req.importer_id.map(Path::new);
        let path = self.resolve_path(req.specifier, importer_path, req.import_kind)?;
        let canonical = fs::canonicalize(&path).unwrap_or(path);
        let source = fs::read_to_string(&canonical).map_err(|e| {
            ResolveError::new(format!("failed to read '{}': {e}", canonical.display()))
        })?;
        let format = detect_module_format(&canonical, &source);
        let package_id = find_package_name(&canonical).unwrap_or_else(|| "repl".to_string());
        Ok(ResolvedModule {
            id: canonical.to_string_lossy().into_owned(),
            source,
            format,
            package_id,
            side_effects: true,
            inject_globals: Vec::new(),
        })
    }
}

fn probe_file_or_dir(candidate: &Path) -> Option<PathBuf> {
    if candidate.is_file() {
        return Some(fs::canonicalize(candidate).unwrap_or_else(|_| candidate.to_path_buf()));
    }

    // TypeScript ESM convention: `import "./foo.js"` resolves to `foo.ts` / `foo.tsx` if `.js`
    // does not exist on disk.
    if let Some(ext) = candidate.extension().and_then(|e| e.to_str()) {
        let remap: &[&str] = match ext {
            "js" => &["ts", "tsx"],
            "mjs" => &["mts"],
            "cjs" => &["cts"],
            "jsx" => &["tsx"],
            _ => &[],
        };
        for alt in remap {
            let p = candidate.with_extension(alt);
            if p.is_file() {
                return Some(fs::canonicalize(&p).unwrap_or(p));
            }
        }
    }

    // Append extensions (`./foo` -> `./foo.ts`, `./foo.js`, ...)
    let base_os = candidate.as_os_str();
    for ext in PROBE_EXTENSIONS {
        let mut s = base_os.to_os_string();
        s.push(".");
        s.push(ext);
        let p = PathBuf::from(s);
        if p.is_file() {
            return Some(fs::canonicalize(&p).unwrap_or(p));
        }
    }

    // Directory with `package.json` or `index.*`
    if candidate.is_dir() {
        if let Some(entry) = resolve_package_dir_entry(candidate, ".", ImportKind::Esm) {
            return Some(entry);
        }
        for idx in INDEX_FILES {
            let p = candidate.join(idx);
            if p.is_file() {
                return Some(fs::canonicalize(&p).unwrap_or(p));
            }
        }
    }

    None
}

fn split_package_specifier(spec: &str) -> (&str, Option<&str>) {
    if let Some(rest) = spec.strip_prefix('@') {
        if let Some(slash1) = rest.find('/') {
            let after_scope = &rest[slash1 + 1..];
            if let Some(slash2) = after_scope.find('/') {
                let pkg_end = 1 + slash1 + 1 + slash2;
                return (&spec[..pkg_end], Some(&spec[pkg_end + 1..]));
            }
        }
        (spec, None)
    } else if let Some(slash) = spec.find('/') {
        (&spec[..slash], Some(&spec[slash + 1..]))
    } else {
        (spec, None)
    }
}

const MAX_PKG_JSON_BYTES: u64 = 4 * 1024 * 1024;
const MAX_JSON_DEPTH: usize = 64;

fn read_package_json(path: &Path) -> Option<JsonVal> {
    if fs::metadata(path).ok()?.len() > MAX_PKG_JSON_BYTES {
        return None;
    }
    let text = fs::read_to_string(path).ok()?;
    JsonVal::parse(&text).ok()
}

fn resolve_node_modules(
    spec: &str,
    from_dir: &Path,
    import_kind: ImportKind,
) -> Option<PathBuf> {
    let (pkg_name, subpath) = split_package_specifier(spec);
    if pkg_name.is_empty()
        || pkg_name
            .split('/')
            .any(|seg| seg.is_empty() || seg == "." || seg == "..")
    {
        return None;
    }
    let export_key = match subpath {
        Some(sub) => format!("./{sub}"),
        None => ".".to_string(),
    };

    let mut dir = Some(from_dir);
    while let Some(cur) = dir {
        let pkg_dir = cur.join("node_modules").join(pkg_name);
        if pkg_dir.is_dir() {
            if let Some(entry) = resolve_package_dir_entry(&pkg_dir, &export_key, import_kind) {
                return Some(entry);
            }
            if let Some(sub) = subpath {
                if let Some(found) = probe_file_or_dir(&pkg_dir.join(sub)) {
                    return Some(found);
                }
            } else {
                for idx in INDEX_FILES {
                    let p = pkg_dir.join(idx);
                    if p.is_file() {
                        return Some(fs::canonicalize(&p).unwrap_or(p));
                    }
                }
            }
        }
        dir = cur.parent();
    }
    None
}

fn resolve_package_dir_entry(
    pkg_dir: &Path,
    export_key: &str,
    import_kind: ImportKind,
) -> Option<PathBuf> {
    let pkg_json_path = pkg_dir.join("package.json");
    let json = read_package_json(&pkg_json_path)?;

    let conditions: &[&str] = match import_kind {
        ImportKind::CjsRequire => &["require", "node", "default", "import"],
        _ => &["import", "module", "node", "default", "require"],
    };

    if let Some(exports) = json.get("exports")
        && let Some(target) = resolve_exports_field(exports, export_key, conditions)
        && let Some(found) = probe_file_or_dir(&pkg_dir.join(target))
    {
        return Some(found);
    }

    if export_key == "." {
        for field in ["module", "main"] {
            if let Some(JsonVal::Str(target)) = json.get(field)
                && let Some(found) = probe_file_or_dir(&pkg_dir.join(target))
            {
                return Some(found);
            }
        }
    }
    None
}

fn resolve_exports_field<'a>(
    exports: &'a JsonVal,
    key: &str,
    conditions: &[&str],
) -> Option<&'a str> {
    match exports {
        JsonVal::Str(s) if key == "." => Some(s.as_str()),
        JsonVal::Obj(map) => {
            if let Some(sub) = map.get(key) {
                return resolve_condition_target(sub, conditions);
            }
            if key == "." {
                return resolve_condition_target(exports, conditions);
            }
            None
        }
        _ => None,
    }
}

fn resolve_condition_target<'a>(val: &'a JsonVal, conditions: &[&str]) -> Option<&'a str> {
    match val {
        JsonVal::Str(s) => Some(s.as_str()),
        JsonVal::Arr(items) => {
            for item in items {
                if let Some(s) = resolve_condition_target(item, conditions) {
                    return Some(s);
                }
            }
            None
        }
        JsonVal::Obj(map) => {
            for &cond in conditions {
                if let Some(v) = map.get(cond)
                    && let Some(s) = resolve_condition_target(v, conditions)
                {
                    return Some(s);
                }
            }
            None
        }
        _ => None,
    }
}

fn detect_module_format(path: &Path, source: &str) -> ModuleFormat {
    match path
        .extension()
        .and_then(|e| e.to_str())
        .map(|s| s.to_ascii_lowercase())
        .as_deref()
    {
        Some("json") => ModuleFormat::Json,
        Some("cjs" | "cts") => ModuleFormat::Cjs,
        Some("mjs" | "mts" | "ts" | "tsx") => ModuleFormat::Esm,
        _ => {
            if nearest_package_type(path).as_deref() == Some("module") {
                return ModuleFormat::Esm;
            }
            if looks_like_cjs(source) && !looks_like_esm(source) {
                ModuleFormat::Cjs
            } else {
                ModuleFormat::Esm
            }
        }
    }
}

fn nearest_package_type(path: &Path) -> Option<String> {
    let mut dir = path.parent();
    while let Some(cur) = dir {
        let pkg = cur.join("package.json");
        if pkg.is_file() {
            let json = read_package_json(&pkg)?;
            if let Some(JsonVal::Str(t)) = json.get("type") {
                return Some(t.clone());
            }
            return None;
        }
        dir = cur.parent();
    }
    None
}

fn find_package_name(path: &Path) -> Option<String> {
    let mut dir = path.parent();
    while let Some(cur) = dir {
        let pkg = cur.join("package.json");
        if pkg.is_file() {
            let json = read_package_json(&pkg)?;
            if let Some(JsonVal::Str(name)) = json.get("name") {
                return Some(name.clone());
            }
            return None;
        }
        dir = cur.parent();
    }
    None
}

fn looks_like_cjs(source: &str) -> bool {
    source.contains("module.exports") || source.contains("exports.") || source.contains("require(")
}

fn looks_like_esm(source: &str) -> bool {
    for line in source.lines() {
        let t = line.trim_start();
        if t.starts_with("import ")
            || t.starts_with("import{")
            || t.starts_with("import*")
            || t.starts_with("import\"")
            || t.starts_with("import'")
            || t.starts_with("export ")
            || t.starts_with("export{")
            || t.starts_with("export*")
        {
            return true;
        }
    }
    false
}

fn percent_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let (Some(hi), Some(lo)) = (hex_nibble(bytes[i + 1]), hex_nibble(bytes[i + 2]))
        {
            out.push((hi << 4) | lo);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

// ---- Minimal self-contained JSON parser for `package.json` ----

#[derive(Debug)]
enum JsonVal {
    Null,
    Bool,
    Num,
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(HashMap<String, JsonVal>),
}

impl JsonVal {
    fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(map) => map.get(key),
            _ => None,
        }
    }

    fn parse(input: &str) -> Result<Self, ()> {
        let mut p = JsonParser {
            bytes: input.as_bytes(),
            pos: 0,
            depth: 0,
        };
        let v = p.parse_value()?;
        Ok(v)
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn parse_value(&mut self) -> Result<JsonVal, ()> {
        self.skip_ws();
        let &b = self.bytes.get(self.pos).ok_or(())?;
        match b {
            b'"' => Ok(JsonVal::Str(self.parse_string()?)),
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b't' => self.expect_lit(b"true").map(|_| JsonVal::Bool),
            b'f' => self.expect_lit(b"false").map(|_| JsonVal::Bool),
            b'n' => self.expect_lit(b"null").map(|_| JsonVal::Null),
            b'-' | b'0'..=b'9' => self.skip_number().map(|_| JsonVal::Num),
            _ => Err(()),
        }
    }

    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), ()> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(())
        }
    }

    fn skip_number(&mut self) -> Result<(), ()> {
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.bytes.len()
            && matches!(
                self.bytes[self.pos],
                b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-'
            )
        {
            self.pos += 1;
        }
        Ok(())
    }

    fn parse_string(&mut self) -> Result<String, ()> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err(());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self.bytes.get(self.pos).ok_or(())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            if self.pos + 4 > self.bytes.len() {
                                return Err(());
                            }
                            let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                                .map_err(|_| ())?;
                            let code = u32::from_str_radix(hex, 16).map_err(|_| ())?;
                            self.pos += 4;
                            if let Some(ch) = char::from_u32(code) {
                                out.push(ch);
                            }
                        }
                        _ => return Err(()),
                    }
                }
                _ => {
                    // Preserve UTF-8 cleanly
                    let start = self.pos - 1;
                    let s = std::str::from_utf8(&self.bytes[start..]).map_err(|_| ())?;
                    let ch = s.chars().next().ok_or(())?;
                    out.push(ch);
                    self.pos = start + ch.len_utf8();
                }
            }
        }
        Err(())
    }

    fn parse_array(&mut self) -> Result<JsonVal, ()> {
        if self.depth >= MAX_JSON_DEPTH {
            return Err(());
        }
        self.depth += 1;
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            let item = match self.parse_value() {
                Ok(v) => v,
                Err(()) => {
                    self.depth -= 1;
                    return Err(());
                }
            };
            items.push(item);
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => {
                    self.depth -= 1;
                    return Err(());
                }
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, ()> {
        if self.depth >= MAX_JSON_DEPTH {
            return Err(());
        }
        self.depth += 1;
        self.pos += 1;
        let mut map = HashMap::new();
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = match self.parse_string() {
                Ok(k) => k,
                Err(()) => {
                    self.depth -= 1;
                    return Err(());
                }
            };
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b':') {
                self.depth -= 1;
                return Err(());
            }
            self.pos += 1;
            let val = match self.parse_value() {
                Ok(v) => v,
                Err(()) => {
                    self.depth -= 1;
                    return Err(());
                }
            };
            map.insert(key, val);
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonVal::Obj(map));
                }
                _ => {
                    self.depth -= 1;
                    return Err(());
                }
            }
        }
    }
}
