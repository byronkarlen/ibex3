//! ESM-scoped multi-file `.ibx.ts` module linker with exact diagnostic source-span remapping
//! (`LLP 0020.010 §4.1`).
//!
//! Resolves relative `.ibx.ts` imports and embedded `@ibex/std/*` modules in topological
//! post-order, isolates every imported module's top-level declarations under a deterministic
//! C++17-safe FNV-1a-32 prefix (`ibxm_{h8}_`), rejects reserved `ibxm_` user identifiers
//! (`IBX1025`), rejects unimported cross-module references (`IBX1024`), supports aliased value,
//! function, and type imports, detects cyclic imports (`IBX1016`), and preserves exact
//! `(file, line, col)` + byte-offset remapping for diagnostics, `RepairPacket`s, and `--spec-lock`.
//!
//! @ref LLP 0020.010#41-per-module-symbol-isolation-module_scopers — ESM-scoped linking

use std::path::{Component, Path, PathBuf};

use oxc_allocator::Allocator;
use oxc_ast::ast::{Declaration, ImportDeclarationSpecifier, ImportOrExportKind, Statement};
use oxc_parser::{ParseOptions, Parser};
use oxc_span::{GetSpan, SourceType};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::certify::CertReport;
use crate::diag::{DiagBag, Diagnostic};
use crate::module_scope::{
    assign_module_prefixes, collect_top_level_decls, rewrite_module_scope, strip_ibxm_prefix,
    unmangle_ibxm_in_text,
};

#[derive(Clone, Debug)]
struct FileSegment {
    display_path: String,
    /// 1-based inclusive starting line in `combined`.
    start_line: u32,
    /// Number of lines occupied by this file in `combined`.
    line_count: u32,
    /// Byte start of this segment inside `combined`.
    combined_byte_start: u32,
    /// Byte end of the transformed original source inside `combined`.
    combined_orig_byte_end: u32,
    /// Untouched byte spans `(comb_local_off, orig_off, len)` preserving exact byte-to-byte correspondence.
    chunks: Vec<(u32, u32, u32)>,
    /// Rewritten byte spans `(comb_local_start, comb_local_end, orig_start, orig_end)` so
    /// diagnostics on mangled identifiers still map back to their exact original line/col.
    rewritten: Vec<(u32, u32, u32, u32)>,
    /// 0-based byte offset of the start of each 1-based line in the original file.
    orig_line_starts: Vec<u32>,
    /// 0-based byte offset of the start of each 1-based line in the transformed segment (relative to `combined_byte_start`).
    comb_line_starts: Vec<u32>,
}

impl FileSegment {
    fn orig_line_col(&self, orig_byte: u32) -> (u32, u32) {
        let line_idx = self.orig_line_starts.partition_point(|&s| s <= orig_byte).saturating_sub(1);
        let line = (line_idx as u32) + 1;
        let col = orig_byte.saturating_sub(self.orig_line_starts[line_idx]) + 1;
        (line, col)
    }

    /// Map an untouched byte inside `combined` strictly back to original `(orig_byte, line, col)`.
    /// Returns `None` for bytes inside rewritten spans (so `--fix` never edits rewritten imported identifiers).
    fn map_combined_byte(&self, comb_off: u32) -> Option<(u32, u32, u32)> {
        if comb_off < self.combined_byte_start || comb_off > self.combined_orig_byte_end {
            return None;
        }
        let local = comb_off - self.combined_byte_start;
        let mut endpoint_hit = None;
        for &(c_off, o_off, len) in &self.chunks {
            if local >= c_off && local < c_off + len {
                let orig_byte = o_off + (local - c_off);
                let (line, col) = self.orig_line_col(orig_byte);
                return Some((orig_byte, line, col));
            }
            if local == c_off + len && endpoint_hit.is_none() {
                let orig_byte = o_off + len;
                let (line, col) = self.orig_line_col(orig_byte);
                endpoint_hit = Some((orig_byte, line, col));
            }
        }
        endpoint_hit
    }

    fn map_combined_byte_end(&self, comb_off: u32) -> Option<(u32, u32, u32)> {
        if comb_off < self.combined_byte_start || comb_off > self.combined_orig_byte_end {
            return None;
        }
        let local = comb_off - self.combined_byte_start;
        for &(c_off, o_off, len) in &self.chunks {
            if local == c_off + len {
                let orig_byte = o_off + len;
                let (line, col) = self.orig_line_col(orig_byte);
                return Some((orig_byte, line, col));
            }
        }
        self.map_combined_byte(comb_off)
    }

    fn remap_line_col(&self, local_line: u32, comb_col: u32) -> (u32, u32) {
        let idx = local_line.saturating_sub(1) as usize;
        if let Some(&ls) = self.comb_line_starts.get(idx) {
            let local_byte = ls + comb_col.saturating_sub(1);
            let comb_byte = self.combined_byte_start + local_byte;
            for &(cs, ce, os, _) in &self.rewritten {
                if local_byte >= cs && local_byte < ce {
                    return self.orig_line_col(os);
                }
            }
            if let Some((_, ol, oc)) = self.map_combined_byte(comb_byte) {
                return (ol, oc);
            }
        }
        (local_line, comb_col)
    }
}

/// Combined single-compilation-unit source linked from one or more `.ibx.ts` files.
#[derive(Clone, Debug)]
pub struct LinkedSource {
    pub entry_name: String,
    pub combined: String,
    segments: Vec<FileSegment>,
}

impl LinkedSource {
    /// Remap diagnostics produced on `self.combined` back to original file paths, 1-based lines,
    /// exact columns, and unmangled source identifiers.
    pub fn remap_diagnostics(&self, diags: &mut [Diagnostic]) {
        for d in diags {
            d.message = unmangle_ibxm_in_text(&d.message);
            d.fix_hint = unmangle_ibxm_in_text(&d.fix_hint);
            for seg in &self.segments {
                let end_line = seg.start_line + seg.line_count;
                if d.line >= seg.start_line && d.line < end_line {
                    let local_line = d.line - seg.start_line + 1;
                    let (ol, oc) = seg.remap_line_col(local_line, d.col);
                    d.file = seg.display_path.clone();
                    d.line = ol;
                    d.col = oc;
                    d.edits.retain_mut(|ed| {
                        let end_mapped = if ed.end > ed.start {
                            seg.map_combined_byte_end(ed.end)
                        } else {
                            seg.map_combined_byte(ed.end)
                        };
                        if let (Some((os, _, _)), Some((oe, _, _))) =
                            (seg.map_combined_byte(ed.start), end_mapped)
                        {
                            ed.start = os;
                            ed.end = oe;
                            true
                        } else {
                            false
                        }
                    });
                    break;
                }
            }
        }
    }

    /// Remap template provenance spans on `Module::template_specs` back to originating files.
    pub fn remap_module(&self, module: &mut crate::ir::Module) {
        for tmpl in &mut module.template_specs {
            for seg in &self.segments {
                let end_line = seg.start_line + seg.line_count;
                if tmpl.line >= seg.start_line && tmpl.line < end_line {
                    let local_line = tmpl.line - seg.start_line + 1;
                    let (ol, oc) = seg.remap_line_col(local_line, tmpl.col);
                    tmpl.file = seg.display_path.clone();
                    tmpl.line = ol;
                    tmpl.col = oc;
                    break;
                }
            }
        }
    }

    /// Remap every `RepairPacket`, `PatchAnchor` (`insertAt`), and `LineFacts` snapshot in `report`
    /// back to its originating `.ibx.ts` file, byte-exact offsets, and unmangled names (`LLP 0020.007 §4.2`).
    pub fn remap_report(&self, report: &mut CertReport) {
        report.source_files = self.segments.iter().map(|s| s.display_path.clone()).collect();
        self.remap_diagnostics(&mut report.diagnostics);
        for f in &mut report.functions {
            f.name = strip_ibxm_prefix(&f.name).to_owned();
            for seg in &self.segments {
                let end_line = seg.start_line + seg.line_count;
                if f.line >= seg.start_line && f.line < end_line {
                    let local_line = f.line - seg.start_line + 1;
                    let (ol, oc) = seg.remap_line_col(local_line, f.col);
                    f.file = seg.display_path.clone();
                    f.line = ol;
                    f.col = oc;
                    break;
                }
            }
            for l in &mut f.loops {
                for seg in &self.segments {
                    let end_line = seg.start_line + seg.line_count;
                    if l.line >= seg.start_line && l.line < end_line {
                        let local_line = l.line - seg.start_line + 1;
                        let (ol, oc) = seg.remap_line_col(local_line, l.col);
                        l.line = ol;
                        l.col = oc;
                        break;
                    }
                }
            }
        }
        for o in &mut report.obligations {
            o.fn_name = strip_ibxm_prefix(&o.fn_name).to_owned();
            for seg in &self.segments {
                let end_line = seg.start_line + seg.line_count;
                if o.line >= seg.start_line && o.line < end_line {
                    let local_line = o.line - seg.start_line + 1;
                    let (ol, oc) = seg.remap_line_col(local_line, o.col);
                    o.file = seg.display_path.clone();
                    o.line = ol;
                    o.col = oc;
                    break;
                }
            }
        }
        for w in &mut report.loop_witnesses {
            w.fn_name = strip_ibxm_prefix(&w.fn_name).to_owned();
            for seg in &self.segments {
                let end_line = seg.start_line + seg.line_count;
                if w.line >= seg.start_line && w.line < end_line {
                    let local_line = w.line - seg.start_line + 1;
                    let (ol, oc) = seg.remap_line_col(local_line, w.col);
                    w.file = seg.display_path.clone();
                    w.line = ol;
                    w.col = oc;
                    break;
                }
            }
        }
        for pkt in &mut report.repair_packets {
            pkt.fn_name = strip_ibxm_prefix(&pkt.fn_name).to_owned();
            pkt.goal = unmangle_ibxm_in_text(&pkt.goal);
            pkt.missing_bridge = unmangle_ibxm_in_text(&pkt.missing_bridge);
            for seg in &self.segments {
                let end_line = seg.start_line + seg.line_count;
                if pkt.line >= seg.start_line && pkt.line < end_line {
                    let local_line = pkt.line - seg.start_line + 1;
                    let (ol, oc) = seg.remap_line_col(local_line, pkt.col);
                    pkt.file = seg.display_path.clone();
                    pkt.line = ol;
                    pkt.col = oc;
                    break;
                }
            }
            for patch in &mut pkt.suggested_patches {
                patch.patch = unmangle_ibxm_in_text(&patch.patch);
                if let Some(a) = patch.insert_at {
                    let mut mapped = None;
                    for seg in &self.segments {
                        if let (Some((os, sl, sc)), Some((oe, _, _))) =
                            (seg.map_combined_byte(a.start), seg.map_combined_byte(a.end))
                        {
                            mapped = Some((
                                seg.display_path.clone(),
                                crate::repair_packet::PatchAnchor {
                                    start: os,
                                    end: oe,
                                    line: sl,
                                    col: sc,
                                },
                            ));
                            break;
                        }
                    }
                    if let Some((f, na)) = mapped {
                        patch.insert_at = Some(na);
                        patch.insert_file = Some(f);
                    } else {
                        patch.insert_at = None;
                        patch.insert_file = None;
                    }
                }
            }
        }
        for lf in &mut report.line_facts {
            lf.fn_name = strip_ibxm_prefix(&lf.fn_name).to_owned();
            for seg in &self.segments {
                let end_line = seg.start_line + seg.line_count;
                if lf.line >= seg.start_line && lf.line < end_line {
                    lf.file = seg.display_path.clone();
                    lf.line = lf.line - seg.start_line + 1;
                    break;
                }
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum ModuleKey {
    File(PathBuf),
    Std(&'static str),
}

impl ModuleKey {
    fn display_name(&self) -> String {
        match self {
            ModuleKey::File(p) => p.display().to_string(),
            ModuleKey::Std(s) => (*s).to_owned(),
        }
    }
}

#[derive(Clone, Default)]
struct ExportEntry {
    has_value: bool,
    has_type: bool,
}

struct PendingImportSpec {
    imported: String,
    local: String,
    is_type_only: bool,
    span: u32,
}

struct PendingImport {
    target: ModuleKey,
    specs: Vec<PendingImportSpec>,
}

struct ParsedUnit {
    key: ModuleKey,
    canonical_spec: String,
    display: String,
    src: String,
    strip_edits: Vec<(usize, usize, String)>,
    own_top_values: HashSet<String>,
    own_top_types: HashSet<String>,
    pending_imports: Vec<PendingImport>,
}

/// Link `entry_path` and all transitive relative `.ibx.ts` and `@ibex/std/*` imports
/// into a single ESM-scoped [`LinkedSource`].
pub fn link_module_path(entry_path: &Path) -> Result<LinkedSource, Vec<Diagnostic>> {
    link_module_path_with_entry_src(entry_path, None)
}

/// Same as [`link_module_path`], with an optional in-memory override source for the entry file
/// (used by multi-file `--fix-dry-run`).
pub fn link_module_path_with_entry_src(
    entry_path: &Path,
    entry_override: Option<&str>,
) -> Result<LinkedSource, Vec<Diagnostic>> {
    let canonical_entry = std::fs::canonicalize(entry_path).map_err(|e| {
        vec![Diagnostic {
            code: "IBX0002",
            severity: crate::diag::Severity::Error,
            file: entry_path.display().to_string(),
            line: 1,
            col: 1,
            message: format!("Cannot read entry file `{}`: {e}", entry_path.display()),
            why: "The compiler needs to read the entry `.ibx.ts` file from disk.".into(),
            fix_hint: "Check that the file path exists and is readable.".into(),
            edits: Vec::new(),
            origin: None,
        }]
    })?;
    let entry_dir = canonical_entry
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let entry_key = ModuleKey::File(canonical_entry.clone());
    let entry_spec = canonical_spec_for(&entry_key, &entry_dir);

    // Pass 1: Topological DFS discovery + export/declaration collection.
    let mut state = LinkState {
        entry_dir,
        visiting: Vec::new(),
        visited: HashSet::default(),
        order: Vec::new(),
        exports_by_key: HashMap::default(),
        diags: Vec::new(),
        entry_override: entry_override.map(str::to_owned),
    };
    state.visit(&entry_key, &entry_path.display().to_string(), true);
    if !state.diags.is_empty() {
        return Err(state.diags);
    }

    // Pass 2: Deterministic FNV-1a-32 module prefixes (entry is NEVER renamed).
    let all_specs: Vec<String> = state.order.iter().map(|u| u.canonical_spec.clone()).collect();
    let prefix_by_spec = assign_module_prefixes(&entry_spec, &all_specs);
    let prefix_by_key: HashMap<ModuleKey, String> = state
        .order
        .iter()
        .map(|u| {
            let p = prefix_by_spec
                .get(&u.canonical_spec)
                .cloned()
                .unwrap_or_default();
            (u.key.clone(), p)
        })
        .collect();

    // Pass 3: Resolve imports + scope-aware AST identifier rewriting + IBX1024/IBX1025 enforcement.
    let mut rewrite_diags: Vec<Diagnostic> = Vec::new();
    let mut final_edits: Vec<Vec<(usize, usize, String)>> = Vec::with_capacity(state.order.len());
    for (ui, unit) in state.order.iter().enumerate() {
        let mut bag = DiagBag::new(&unit.display, &unit.src);
        let mut imported_values: HashMap<String, String> = HashMap::default();
        let mut imported_types: HashMap<String, String> = HashMap::default();

        for imp in &unit.pending_imports {
            let dep_prefix = prefix_by_key.get(&imp.target).map(String::as_str).unwrap_or("");
            let dep_exports = state.exports_by_key.get(&imp.target);
            for sp in &imp.specs {
                if sp.local.starts_with("ibxm_") {
                    bag.error(
                        "IBX1025",
                        sp.span,
                        format!("Imported binding `{}` uses compiler-reserved module prefix `ibxm_`", sp.local),
                        "The `ibxm_` prefix is reserved for ESM-scoped module isolation (`LLP 0020.010 §4.1`).",
                        "Rename the local alias so it does not start with `ibxm_`.",
                    );
                    continue;
                }
                let Some(entry) = dep_exports.and_then(|m| m.get(&sp.imported)) else {
                    bag.error(
                        "IBX1017",
                        sp.span,
                        format!(
                            "Module `{}` does not export `{}`",
                            imp.target.display_name(),
                            sp.imported
                        ),
                        "Every imported symbol must be exported by the target `.ibx.ts` module.",
                        format!("Add `export` to `{}` or fix the imported name.", sp.imported),
                    );
                    continue;
                };
                let mangled = format!("{dep_prefix}{}", sp.imported);
                if sp.is_type_only {
                    if !entry.has_type {
                        bag.error(
                            "IBX1017",
                            sp.span,
                            format!(
                                "Module `{}` does not export type `{}`",
                                imp.target.display_name(),
                                sp.imported
                            ),
                            "`import type` may only import exported `type` or `interface` declarations.",
                            format!("Remove `type` if `{}` is a runtime function/value.", sp.imported),
                        );
                        continue;
                    }
                    if imported_types.contains_key(&sp.local) || unit.own_top_types.contains(&sp.local)
                    {
                        bag.error(
                            "IBX1024",
                            sp.span,
                            format!(
                                "Duplicate type binding `{}` in module `{}`",
                                sp.local, unit.display
                            ),
                            "Imported type bindings must be unique and cannot collide with local top-level type declarations.",
                            format!("Alias the import with `import type {{ {} as ... }}`.", sp.imported),
                        );
                        continue;
                    }
                    imported_types.insert(sp.local.clone(), mangled);
                } else {
                    if !entry.has_value && entry.has_type {
                        bag.error(
                            "IBX1015",
                            sp.span,
                            format!("Type-only export `{}` must be imported with `type` modifier", sp.imported),
                            "Ibex TS enforces Node native type-stripping (`--erasableSyntaxOnly`): pure types require `import type` or `import { type T }`.",
                            format!("Write `import {{ type {} }}` instead.", sp.imported),
                        );
                        continue;
                    }
                    if entry.has_value {
                        if imported_values.contains_key(&sp.local)
                            || unit.own_top_values.contains(&sp.local)
                        {
                            bag.error(
                                "IBX1024",
                                sp.span,
                                format!(
                                    "Duplicate value binding `{}` in module `{}`",
                                    sp.local, unit.display
                                ),
                                "Imported value bindings must be unique and cannot collide with local top-level declarations.",
                                format!("Alias the import with `import {{ {} as ... }}`.", sp.imported),
                            );
                            continue;
                        }
                        imported_values.insert(sp.local.clone(), mangled.clone());
                    }
                    if entry.has_type {
                        if imported_types.contains_key(&sp.local)
                            || unit.own_top_types.contains(&sp.local)
                        {
                            bag.error(
                                "IBX1024",
                                sp.span,
                                format!(
                                    "Duplicate type binding `{}` in module `{}`",
                                    sp.local, unit.display
                                ),
                                "Imported type bindings must be unique and cannot collide with local top-level type declarations.",
                                format!("Alias the import with `import {{ {} as ... }}`.", sp.imported),
                            );
                            continue;
                        }
                        imported_types.insert(sp.local.clone(), mangled);
                    }
                }
            }
        }

        let mut other_module_values = HashSet::default();
        let mut other_module_types = HashSet::default();
        for (oi, other) in state.order.iter().enumerate() {
            if oi == ui {
                continue;
            }
            for v in &other.own_top_values {
                other_module_values.insert(v.clone());
            }
            for t in &other.own_top_types {
                other_module_types.insert(t.clone());
            }
        }

        let mut edits = unit.strip_edits.clone();
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, &unit.src, SourceType::ts().with_module(true))
            .with_options(ParseOptions::default())
            .parse();
        let my_prefix = prefix_by_key.get(&unit.key).map(String::as_str).unwrap_or("");
        rewrite_module_scope(
            &parsed.program,
            my_prefix,
            &unit.own_top_values,
            &unit.own_top_types,
            &imported_values,
            &imported_types,
            &other_module_values,
            &other_module_types,
            &mut edits,
            &mut bag,
        );
        rewrite_diags.extend(bag.into_vec());
        final_edits.push(edits);
    }

    if !rewrite_diags.is_empty() {
        return Err(rewrite_diags);
    }

    let mut combined = String::new();
    let mut segments = Vec::with_capacity(state.order.len());
    let mut cur_line: u32 = 1;
    for (unit, edits) in state.order.iter().zip(final_edits.iter()) {
        let combined_byte_start = combined.len() as u32;
        let (transformed, chunks, rewritten, orig_transformed_len) =
            apply_line_preserving_edits(&unit.src, edits);
        let mut total_lines = transformed.bytes().filter(|&b| b == b'\n').count() as u32;
        if !transformed.ends_with('\n') {
            total_lines += 1;
        }
        let orig_line_count = {
            let mut lc = unit.src.bytes().filter(|&b| b == b'\n').count() as u32;
            if !unit.src.ends_with('\n') {
                lc += 1;
            }
            lc
        };
        segments.push(FileSegment {
            display_path: unit.display.clone(),
            start_line: cur_line,
            line_count: orig_line_count,
            combined_byte_start,
            combined_orig_byte_end: combined_byte_start + orig_transformed_len,
            chunks,
            rewritten,
            orig_line_starts: compute_line_starts(&unit.src),
            comb_line_starts: compute_line_starts(&transformed[..orig_transformed_len as usize]),
        });
        combined.push_str(&transformed);
        if !transformed.ends_with('\n') {
            combined.push('\n');
        }
        // Reset active `// @origin` provenance between linked modules (`LLP 0020.019 §3.5`).
        combined.push_str("// @origin\n");
        cur_line += total_lines + 1;
    }
    Ok(LinkedSource {
        entry_name: entry_path.display().to_string(),
        combined,
        segments,
    })
}

struct LinkState {
    entry_dir: PathBuf,
    visiting: Vec<ModuleKey>,
    visited: HashSet<ModuleKey>,
    order: Vec<ParsedUnit>,
    exports_by_key: HashMap<ModuleKey, HashMap<String, ExportEntry>>,
    diags: Vec<Diagnostic>,
    entry_override: Option<String>,
}

impl LinkState {
    fn visit(&mut self, key: &ModuleKey, display: &str, is_entry: bool) {
        if self.visited.contains(key) {
            return;
        }
        let src = if is_entry && let Some(ref ov) = self.entry_override {
            ov.clone()
        } else {
            match key {
                ModuleKey::File(canonical) => {
                    let Ok(s) = std::fs::read_to_string(canonical) else {
                        self.diags.push(Diagnostic {
                            code: "IBX0002",
                            severity: crate::diag::Severity::Error,
                            file: display.to_owned(),
                            line: 1,
                            col: 1,
                            message: format!("Failed to read `{}`", canonical.display()),
                            why: "Imported `.ibx.ts` modules must be readable on disk.".into(),
                            fix_hint: "Verify the relative import path.".into(),
                            edits: Vec::new(),
                            origin: None,
                        });
                        return;
                    };
                    s
                }
                ModuleKey::Std(spec) => {
                    let Some(s) = resolve_embedded_std_source(spec) else {
                        self.diags.push(Diagnostic {
                            code: "IBX1015",
                            severity: crate::diag::Severity::Error,
                            file: display.to_owned(),
                            line: 1,
                            col: 1,
                            message: format!("Unknown embedded `@ibex/std` module `{spec}`"),
                            why: "Only built-in `@ibex/std/*` modules are embedded in the compiler.".into(),
                            fix_hint: "Use one of `@ibex/std/{result,algo,bitset,text,hash,json,pool,map,crypto,dfa}`.".into(),
                            edits: Vec::new(),
                            origin: None,
                        });
                        return;
                    };
                    s.to_owned()
                }
            }
        };

        self.visiting.push(key.clone());

        let allocator = Allocator::default();
        let source_type = SourceType::ts().with_module(true);
        let parsed = Parser::new(&allocator, &src, source_type)
            .with_options(ParseOptions::default())
            .parse();

        let mut bag = DiagBag::new(display, &src);
        if !parsed.diagnostics.is_empty() {
            for d in &parsed.diagnostics {
                let off = d.labels.first().map(|l| l.offset()).unwrap_or(0);
                bag.error(
                    "IBX0001",
                    off,
                    format!("Syntax error: {}", d.message),
                    "Ibex TS source must parse cleanly as valid TypeScript.",
                    "Fix the syntax error at this span.",
                );
            }
            self.diags.extend(bag.into_vec());
            self.visiting.pop();
            return;
        }

        let (own_top_values, own_top_types) = collect_top_level_decls(&parsed.program);
        let mut exports: HashMap<String, ExportEntry> = HashMap::default();
        let mut strip_edits: Vec<(usize, usize, String)> = Vec::new();
        let mut pending_imports: Vec<PendingImport> = Vec::new();

        for stmt in &parsed.program.body {
            match stmt {
                Statement::ImportDeclaration(imp) => {
                    let spec = imp.source.value.as_str().unwrap_or("");
                    let span = imp.span();
                    if crate::check_v011::validate_prelude_import(imp, &mut bag) {
                        strip_edits.push((span.start as usize, span.end as usize, String::new()));
                        continue;
                    }
                    // Resolve `@ibex/std/*` BEFORE stripping external `import type`.
                    let target = if let Some(std_key) = resolve_std_key(spec) {
                        ModuleKey::Std(std_key)
                    } else if spec.starts_with("@ibex/std/") {
                        bag.error(
                            "IBX1015",
                            span.start,
                            format!("Unknown `@ibex/std` module `{spec}`"),
                            "Built-in `@ibex/std` modules are `result`, `algo`, `bitset`, `text`, `hash`, and `json`.",
                            "Check the `@ibex/std/<name>` import path.",
                        );
                        continue;
                    } else if spec.starts_with("./") || spec.starts_with("../") {
                        if !(spec.ends_with(".ibx.ts") || spec.ends_with(".ts")) {
                            bag.error(
                                "IBX1015",
                                span.start,
                                format!("Relative import `{spec}` must include explicit `.ibx.ts` or `.ts` extension"),
                                "Node native type-stripping and `ibex3c` require explicit file extensions on relative imports (`LLP 0020.010 §4.1`).",
                                format!("Change the import specifier to `{spec}.ibx.ts`."),
                            );
                            continue;
                        }
                        let Some(canon) = resolve_relative_ibx(key, spec) else {
                            bag.error(
                                "IBX1015",
                                span.start,
                                format!("Cannot resolve relative import `{spec}`"),
                                "Each relative import must resolve to an existing `.ibx.ts` (or `.ts`) file.",
                                "Check the relative path and filename.",
                            );
                            continue;
                        };
                        ModuleKey::File(canon)
                    } else {
                        if imp.import_kind == ImportOrExportKind::Type {
                            strip_edits.push((span.start as usize, span.end as usize, String::new()));
                            continue;
                        }
                        bag.error(
                            "IBX1015",
                            span.start,
                            format!("Non-relative import `{spec}` is forbidden in `.ibx.ts`"),
                            "Ibex TS kernels are zero-runtime and cannot import external JS packages.",
                            "Import only relative `.ibx.ts` files, `@ibex/prelude`, or `@ibex/std/*`.",
                        );
                        continue;
                    };

                    if self.visiting.contains(&target) {
                        bag.error(
                            "IBX1016",
                            span.start,
                            format!("Cyclic `.ibx.ts` import involving `{spec}`"),
                            "Ibex TS module graphs must be strictly acyclic.",
                            "Extract shared types/helpers into a leaf `.ibx.ts` file imported by both modules.",
                        );
                        continue;
                    }
                    let decl_is_type = imp.import_kind == ImportOrExportKind::Type;
                    let mut specs = Vec::new();
                    if let Some(imp_specs) = &imp.specifiers {
                        for sp in imp_specs {
                            match sp {
                                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                                    let imported = s.imported.name().as_str().to_owned();
                                    let local = s.local.name.as_str().to_owned();
                                    let is_type_only =
                                        decl_is_type || s.import_kind == ImportOrExportKind::Type;
                                    specs.push(PendingImportSpec {
                                        imported,
                                        local,
                                        is_type_only,
                                        span: s.span.start,
                                    });
                                }
                                _ => {
                                    bag.error(
                                        "IBX1015",
                                        sp.span().start,
                                        "Only named imports (`import { a, b } from \"./...\"`) are supported in `.ibx.ts`",
                                        "Default and namespace imports have dynamic object semantics.",
                                        "Replace with named imports (`import { foo } from \"./helper.ibx.ts\"`).",
                                    );
                                }
                            }
                        }
                    }
                    strip_edits.push((span.start as usize, span.end as usize, String::new()));
                    pending_imports.push(PendingImport { target, specs });
                }
                Statement::ExportDeclaration(exp) => {
                    let decl = &exp.declaration;
                    match decl {
                        Declaration::FunctionDeclaration(f) => {
                            if let Some(id) = &f.id {
                                exports
                                    .entry(id.name.as_str().to_owned())
                                    .or_default()
                                    .has_value = true;
                            }
                        }
                        Declaration::TSTypeAliasDeclaration(t) => {
                            exports
                                .entry(t.id.name.as_str().to_owned())
                                .or_default()
                                .has_type = true;
                        }
                        Declaration::TSInterfaceDeclaration(i) => {
                            exports
                                .entry(i.id.name.as_str().to_owned())
                                .or_default()
                                .has_type = true;
                        }
                        Declaration::VariableDeclaration(v) => {
                            for d in &v.declarations {
                                if let Some(id) = d.id.get_binding_identifier() {
                                    exports
                                        .entry(id.name.as_str().to_owned())
                                        .or_default()
                                        .has_value = true;
                                }
                            }
                        }
                        _ => {}
                    }
                    if !is_entry {
                        let exp_start = exp.span.start as usize;
                        let decl_start = decl.span().start as usize;
                        if decl_start > exp_start {
                            strip_edits.push((exp_start, decl_start, String::new()));
                        }
                    }
                }
                _ => {}
            }
        }

        // Visit dependencies depth-first before pushing self.
        for imp in &pending_imports {
            let dep_display = imp.target.display_name();
            self.visit(&imp.target, &dep_display, false);
        }

        self.diags.extend(bag.into_vec());
        self.visiting.pop();
        self.visited.insert(key.clone());
        self.exports_by_key.insert(key.clone(), exports);
        let canonical_spec = canonical_spec_for(key, &self.entry_dir);
        self.order.push(ParsedUnit {
            key: key.clone(),
            canonical_spec,
            display: display.to_owned(),
            src,
            strip_edits,
            own_top_values,
            own_top_types,
            pending_imports,
        });
    }
}

fn resolve_std_key(spec: &str) -> Option<&'static str> {
    crate::std_embed::resolve_std_key(spec)
}

fn resolve_embedded_std_source(spec: &str) -> Option<&'static str> {
    crate::std_embed::resolve_embedded_std_source(spec)
}

fn resolve_relative_ibx(from: &ModuleKey, spec: &str) -> Option<PathBuf> {
    let ModuleKey::File(from_file) = from else {
        return None;
    };
    let dir = from_file.parent()?;
    let candidate = dir.join(spec);
    if candidate.is_file()
        && let Ok(canon) = std::fs::canonicalize(&candidate)
    {
        return Some(canon);
    }
    None
}

fn canonical_spec_for(key: &ModuleKey, entry_dir: &Path) -> String {
    match key {
        ModuleKey::Std(s) => (*s).to_owned(),
        ModuleKey::File(p) => {
            if let Some(rel) = relative_path(entry_dir, p) {
                rel
            } else {
                p.to_string_lossy().replace('\\', "/")
            }
        }
    }
}

fn relative_path(base: &Path, target: &Path) -> Option<String> {
    let base_comps: Vec<Component<'_>> = base.components().collect();
    let target_comps: Vec<Component<'_>> = target.components().collect();
    let mut common = 0usize;
    while common < base_comps.len()
        && common < target_comps.len()
        && base_comps[common] == target_comps[common]
    {
        common += 1;
    }
    if common == 0 {
        return None;
    }
    let mut parts: Vec<String> = Vec::new();
    for _ in common..base_comps.len() {
        parts.push("..".to_owned());
    }
    for c in &target_comps[common..] {
        parts.push(c.as_os_str().to_string_lossy().into_owned());
    }
    if parts.is_empty() {
        return Some("./".to_owned());
    }
    let joined = parts.join("/");
    if joined.starts_with("..") {
        Some(joined)
    } else {
        Some(format!("./{joined}"))
    }
}

fn compute_line_starts(s: &str) -> Vec<u32> {
    let mut starts = vec![0u32];
    for (i, b) in s.bytes().enumerate() {
        if b == b'\n' {
            starts.push((i + 1) as u32);
        }
    }
    starts
}

/// Apply non-overlapping byte-range edits while preserving every newline character in removed spans,
/// returning `(transformed_text, untouched_chunks, rewritten_spans, transformed_len)`.
#[allow(clippy::type_complexity)]
fn apply_line_preserving_edits(
    src: &str,
    edits: &[(usize, usize, String)],
) -> (String, Vec<(u32, u32, u32)>, Vec<(u32, u32, u32, u32)>, u32) {
    let mut sorted = edits.to_vec();
    sorted.sort_by_key(|(s, e, _)| (*s, *e));
    let mut out = String::with_capacity(src.len() + sorted.len() * 16);
    let mut chunks = Vec::with_capacity(sorted.len() + 1);
    let mut rewritten = Vec::with_capacity(sorted.len());
    let mut cursor = 0usize;
    for (start, end, repl) in sorted {
        if start < cursor || end > src.len() || start > end {
            continue;
        }
        if start > cursor {
            chunks.push((out.len() as u32, cursor as u32, (start - cursor) as u32));
        }
        out.push_str(&src[cursor..start]);
        let cs = out.len() as u32;
        out.push_str(&repl);
        // Preserve every `\n` inside the removed slice so 1-based line numbers remain exact!
        for b in src[start..end].bytes() {
            if b == b'\n' {
                out.push('\n');
            }
        }
        let ce = out.len() as u32;
        if ce > cs {
            rewritten.push((cs, ce, start as u32, end as u32));
        }
        cursor = end;
    }
    if src.len() >= cursor {
        chunks.push((out.len() as u32, cursor as u32, (src.len() - cursor) as u32));
    }
    out.push_str(&src[cursor..]);
    let orig_transformed_len = out.len() as u32;
    (out, chunks, rewritten, orig_transformed_len)
}
