//! Context-aware Tab completion for the ibex3 REPL.
//!
//! Supports:
//! 1. REPL dot-commands (`.help`, `.mode`, `.load`, ...) and command arguments
//! 2. Filesystem path completion inside `import ... from "./..."`, `import("./...")`, and `.load `
//! 3. Live property completion (`obj.sub.pr<TAB>`, `Math.s<TAB>`, `Array.prototype.m<TAB>`)
//!    safely inspecting own & prototype properties without invoking getters
//! 4. Top-level identifier, `globalThis`, REPL binding, and JS/TS keyword completion

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use ibex_value::Value;
use ibex_vm::descriptor::collect_own_property_names;
use ibex_vm::es2024_ops::prototype_of;

use crate::format::read_data_prop_on_chain;
use crate::runtime::Repl;

pub const DOT_COMMANDS: &[&str] = &[
    ".bytecode",
    ".clear",
    ".exit",
    ".fuel",
    ".help",
    ".imports",
    ".load",
    ".mode",
    ".quit",
    ".reload",
    ".reset",
    ".save",
    ".snapshot",
    ".stats",
];

const JS_TS_KEYWORDS: &[&str] = &[
    "as",
    "async",
    "await",
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "debugger",
    "default",
    "delete",
    "do",
    "else",
    "enum",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "from",
    "function",
    "globalThis",
    "if",
    "implements",
    "import",
    "in",
    "instanceof",
    "interface",
    "let",
    "new",
    "null",
    "of",
    "private",
    "protected",
    "public",
    "readonly",
    "return",
    "satisfies",
    "static",
    "super",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "type",
    "typeof",
    "undefined",
    "var",
    "void",
    "while",
    "yield",
];

/// Result of a Tab completion query at `cursor` (byte index into `line`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompletionResult {
    /// Byte index in `line` where replacement begins.
    pub replace_start: usize,
    /// Sorted, deduplicated candidate completions.
    pub candidates: Vec<String>,
}

impl CompletionResult {
    /// Longest common prefix of all candidates (empty if no candidates).
    pub fn common_prefix(&self) -> String {
        let Some(first) = self.candidates.first() else {
            return String::new();
        };
        let mut prefix = first.as_str();
        for cand in &self.candidates[1..] {
            let mut match_bytes = 0;
            for (a, b) in prefix.chars().zip(cand.chars()) {
                if a == b {
                    match_bytes += a.len_utf8();
                } else {
                    break;
                }
            }
            prefix = &prefix[..match_bytes];
            if prefix.is_empty() {
                break;
            }
        }
        prefix.to_string()
    }
}

/// Compute completions for `line` at byte offset `cursor`.
pub fn complete(repl: &Repl, line: &str, cursor: usize) -> CompletionResult {
    let cursor = cursor.min(line.len());
    let before = &line[..cursor];

    // 1. Dot-command completion at start of line
    let trimmed_start = before.trim_start();
    if trimmed_start.starts_with('.') {
        let leading_ws = before.len() - trimmed_start.len();
        if !trimmed_start.contains(char::is_whitespace) {
            let candidates = DOT_COMMANDS
                .iter()
                .filter(|cmd| cmd.starts_with(trimmed_start))
                .map(|s| (*s).to_string())
                .collect();
            return CompletionResult {
                replace_start: leading_ws,
                candidates,
            };
        }

        // Dot-command arguments: `.mode <ts|js|tsx>` or `.load <path>` / `.save <path>`
        if let Some(rest) = trimmed_start.strip_prefix(".mode ") {
            let arg_start = before.len() - rest.len();
            let prefix = rest.trim_start();
            let start = arg_start + (rest.len() - prefix.len());
            let candidates = ["ts", "js", "tsx"]
                .iter()
                .filter(|m| m.starts_with(prefix))
                .map(|s| (*s).to_string())
                .collect();
            return CompletionResult {
                replace_start: start,
                candidates,
            };
        }
        for cmd in [".load ", ".save ", ".snapshot ", ".reload "] {
            if let Some(rest) = trimmed_start.strip_prefix(cmd) {
                let arg_start = before.len() - rest.len();
                let prefix = rest.trim_start();
                let start = arg_start + (rest.len() - prefix.len());
                let candidates = complete_fs_path(&repl.config.cwd, prefix, false);
                return CompletionResult {
                    replace_start: start,
                    candidates,
                };
            }
        }
    }

    // 2. Import string path completion: `import ... from "./<TAB>` or `import("./<TAB>`
    if let Some((start, prefix)) = detect_import_path_prefix(before) {
        let candidates = complete_fs_path(&repl.config.cwd, prefix, true);
        return CompletionResult {
            replace_start: start,
            candidates,
        };
    }

    // 3. Member property access completion: `a.b.pr<TAB>`
    if let Some((replace_start, chain, prefix)) = extract_member_chain(before) {
        let candidates = complete_member_properties(repl, &chain, prefix);
        return CompletionResult {
            replace_start,
            candidates,
        };
    }

    // 4. Bare identifier / global / keyword completion
    let ident_start = before
        .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '$'))
        .map_or(0, |idx| idx + 1);
    let prefix = &before[ident_start..];

    let mut set = BTreeSet::new();

    // All own property names on `globalThis` (built-ins + user REPL bindings)
    let global_val = Value::from_object(repl.vm.roots.intrinsics.global_obj);
    for key in collect_own_property_names(&repl.vm, global_val) {
        let name = key.as_str(&repl.vm.roots.atoms);
        if !name.starts_with("__ibex_repl_") && name.starts_with(prefix) {
            set.insert(name.to_owned());
        }
    }
    for name in repl.declared_bindings() {
        if name.starts_with(prefix) {
            set.insert(name.clone());
        }
    }
    for &kw in JS_TS_KEYWORDS {
        if kw.starts_with(prefix) {
            set.insert(kw.to_string());
        }
    }

    CompletionResult {
        replace_start: ident_start,
        candidates: set.into_iter().collect(),
    }
}

fn detect_import_path_prefix(before: &str) -> Option<(usize, &str)> {
    // Find last unclosed single or double quote
    let mut quote_pos = None;
    let mut quote_char = b'\0';
    let bytes = before.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if quote_pos.is_some() {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == quote_char {
                quote_pos = None;
            }
        } else if b == b'\'' || b == b'"' {
            quote_pos = Some(i);
            quote_char = b;
        }
        i += 1;
    }

    let qpos = quote_pos?;
    let pre = before[..qpos].trim_end();
    let is_import_ctx = pre.ends_with("from")
        || pre.ends_with("import")
        || pre.ends_with("import(")
        || pre.ends_with("require(");
    if !is_import_ctx {
        return None;
    }
    Some((qpos + 1, &before[qpos + 1..]))
}

fn complete_fs_path(cwd: &Path, prefix: &str, js_ts_priority: bool) -> Vec<String> {
    let (dir_part, file_prefix) = match prefix.rfind('/') {
        Some(idx) => (&prefix[..=idx], &prefix[idx + 1..]),
        None => ("", prefix),
    };

    let search_dir = if dir_part.is_empty() {
        cwd.to_path_buf()
    } else if dir_part.starts_with('/') {
        Path::new(dir_part).to_path_buf()
    } else {
        cwd.join(dir_part)
    };

    let Ok(entries) = fs::read_dir(&search_dir) else {
        return Vec::new();
    };

    let mut out = Vec::new();
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if !name.starts_with(file_prefix) {
            continue;
        }
        if !file_prefix.starts_with('.') && name.starts_with('.') {
            continue;
        }
        let is_dir = entry.file_type().map(|t| t.is_dir()).unwrap_or(false);
        if js_ts_priority && !is_dir {
            let ext = Path::new(&name)
                .extension()
                .and_then(|e| e.to_str())
                .unwrap_or("");
            if !matches!(
                ext,
                "ts" | "tsx" | "mts" | "cts" | "js" | "mjs" | "cjs" | "jsx" | "json"
            ) {
                continue;
            }
        }
        let mut suggestion = format!("{dir_part}{name}");
        if is_dir {
            suggestion.push('/');
        }
        out.push(suggestion);
    }
    out.sort();
    out
}

/// Extract a trailing dotted identifier chain like `foo.bar.ba` -> `(replace_start, ["foo", "bar"], "ba")`.
fn extract_member_chain(before: &str) -> Option<(usize, Vec<&str>, &str)> {
    // Walk backwards across identifier chars, then require `.`
    let prop_start = before
        .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '$'))
        .map_or(0, |idx| idx + 1);
    let prefix = &before[prop_start..];
    if prop_start == 0 || before.as_bytes()[prop_start - 1] != b'.' {
        return None;
    }

    // Collect preceding `ident.ident...` segments before the final `.`.
    let mut chain_end = prop_start - 1;
    let mut parts = Vec::new();
    loop {
        let seg_slice = &before[..chain_end];
        let seg_start = seg_slice
            .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '$'))
            .map_or(0, |idx| idx + 1);
        let seg = &seg_slice[seg_start..];
        if seg.is_empty() {
            break;
        }
        parts.push(seg);
        if seg_start > 0 && before.as_bytes()[seg_start - 1] == b'.' {
            chain_end = seg_start - 1;
        } else {
            break;
        }
    }
    if parts.is_empty() {
        return None;
    }
    parts.reverse();
    Some((prop_start, parts, prefix))
}

fn complete_member_properties(repl: &Repl, chain: &[&str], prefix: &str) -> Vec<String> {
    let mut cur = Value::from_object(repl.vm.roots.intrinsics.global_obj);
    for &seg in chain {
        if seg == "globalThis" && cur == Value::from_object(repl.vm.roots.intrinsics.global_obj) {
            continue;
        }
        let Some(atom) = repl.vm.roots.atoms.lookup(seg) else {
            return Vec::new();
        };
        let Some(next) = read_data_prop_on_chain(&repl.vm, cur, atom) else {
            return Vec::new();
        };
        cur = next;
    }

    // Map primitives to their prototype objects so `str.to<TAB>` / `num.to<TAB>` work!
    let target = if cur.is_object() {
        cur
    } else if cur.is_string() {
        Value::from_object(repl.vm.roots.intrinsics.string_proto)
    } else if cur.as_f64().is_some() {
        Value::from_object(repl.vm.roots.intrinsics.number_proto)
    } else if cur.as_bool().is_some() {
        Value::from_object(repl.vm.roots.intrinsics.boolean_proto)
    } else if cur.is_bigint() {
        Value::from_object(repl.vm.roots.intrinsics.bigint_proto)
    } else if cur.as_symbol().is_some() {
        Value::from_object(repl.vm.roots.intrinsics.symbol_proto)
    } else {
        return Vec::new();
    };

    let mut set = BTreeSet::new();
    let mut walker = target;
    let mut hops = 0;
    while walker.is_object() && hops < 16 {
        hops += 1;
        for key in collect_own_property_names(&repl.vm, walker) {
            let name = key.as_str(&repl.vm.roots.atoms);
            if !name.starts_with("__ibex_repl_")
                && name != "__proto__"
                && name.starts_with(prefix)
                && is_dot_accessible(name)
            {
                set.insert(name.to_owned());
            }
        }
        let proto = prototype_of(&repl.vm, walker);
        if proto.is_null() {
            break;
        }
        walker = Value::from_object(proto);
    }

    set.into_iter().collect()
}

fn is_dot_accessible(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_' || first == '$')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}
