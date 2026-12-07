//! Multi-file relative `.ibx.ts` module linker with exact diagnostic source-span remapping.
//!
//! Resolves relative ES module imports (`import { a, b } from "./util.ibx.ts"` and
//! `import type { Row } from "./types"`) in topological post-order, verifies imported bindings
//! exist in dependency exports, detects cyclic imports (`IBX1016`), rejects non-relative external
//! packages (`IBX1015`), demotes `export` on dependencies so only the entry file defines the
//! exported ABI, and preserves line-accurate file/line diagnostics.
//!
//! @ref LLP 0020.001#23-invariant-defined-expressiveness-fence — zero-runtime multi-file linking

use std::path::{Path, PathBuf};

use oxc_allocator::Allocator;
use oxc_ast::ast::{Declaration, ImportDeclarationSpecifier, Statement};
use oxc_parser::{ParseOptions, Parser};
use oxc_span::{GetSpan, SourceType};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::certify::CertReport;
use crate::diag::{DiagBag, Diagnostic};

#[derive(Clone, Debug)]
struct FileSegment {
    display_path: String,
    /// 1-based inclusive starting line in `combined`.
    start_line: u32,
    /// Number of lines occupied by this file in `combined` (excluding appended aliases).
    line_count: u32,
    /// Byte start of this segment inside `combined`.
    combined_byte_start: u32,
    /// Byte end of the transformed original source (excluding appended aliases) inside `combined`.
    combined_orig_byte_end: u32,
    /// Untouched byte spans `(comb_local_off, orig_off, len)` preserving exact byte-to-byte correspondence.
    chunks: Vec<(u32, u32, u32)>,
    /// 0-based byte offset of the start of each 1-based line in the original file.
    orig_line_starts: Vec<u32>,
    /// 0-based byte offset of the start of each 1-based line in the transformed segment (relative to `combined_byte_start`).
    comb_line_starts: Vec<u32>,
}

impl FileSegment {
    fn map_combined_byte(&self, comb_off: u32) -> Option<(u32, u32, u32)> {
        if comb_off < self.combined_byte_start || comb_off > self.combined_orig_byte_end {
            return None;
        }
        let local = comb_off - self.combined_byte_start;
        let mut endpoint_hit = None;
        for &(c_off, o_off, len) in &self.chunks {
            if local >= c_off && local < c_off + len {
                let orig_byte = o_off + (local - c_off);
                let line_idx = self.orig_line_starts.partition_point(|&s| s <= orig_byte).saturating_sub(1);
                let line = (line_idx as u32) + 1;
                let col = orig_byte.saturating_sub(self.orig_line_starts[line_idx]) + 1;
                return Some((orig_byte, line, col));
            }
            if local == c_off + len && endpoint_hit.is_none() {
                let orig_byte = o_off + len;
                let line_idx = self.orig_line_starts.partition_point(|&s| s <= orig_byte).saturating_sub(1);
                let line = (line_idx as u32) + 1;
                let col = orig_byte.saturating_sub(self.orig_line_starts[line_idx]) + 1;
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
                let line_idx = self.orig_line_starts.partition_point(|&s| s <= orig_byte).saturating_sub(1);
                let line = (line_idx as u32) + 1;
                let col = orig_byte.saturating_sub(self.orig_line_starts[line_idx]) + 1;
                return Some((orig_byte, line, col));
            }
        }
        self.map_combined_byte(comb_off)
    }

    fn remap_line_col(&self, local_line: u32, comb_col: u32) -> (u32, u32) {
        let idx = local_line.saturating_sub(1) as usize;
        if let Some(&ls) = self.comb_line_starts.get(idx) {
            let comb_byte = self.combined_byte_start + ls + comb_col.saturating_sub(1);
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
    /// Remap diagnostics produced on `self.combined` back to original file paths, 1-based lines, and exact columns.
    pub fn remap_diagnostics(&self, diags: &mut [Diagnostic]) {
        for d in diags {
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

    /// Remap every `RepairPacket`, `PatchAnchor` (`insertAt`), and `LineFacts` snapshot in `report`
    /// back to its originating `.ibx.ts` file and byte-exact offsets (LLP 0020.007 §4.2).
    pub fn remap_report(&self, report: &mut CertReport) {
        report.source_files = self.segments.iter().map(|s| s.display_path.clone()).collect();
        self.remap_diagnostics(&mut report.diagnostics);
        for f in &mut report.functions {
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

#[derive(Clone, Eq, PartialEq)]
enum ExportKind {
    Type(Vec<String>),
    Value,
    Function,
}

struct ParsedUnit {
    display: String,
    src: String,
    /// `(byte_start, byte_end, replacement)` edits applied without shifting line numbers.
    edits: Vec<(usize, usize, String)>,
    /// Extra alias lines appended at end of file (e.g., `type Local = Orig;`).
    aliases: Vec<String>,
}

/// Link `entry_path` and all transitive relative `.ibx.ts` imports into a [`LinkedSource`].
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
        }]
    })?;

    let mut state = LinkState {
        visiting: Vec::new(),
        visited: HashSet::default(),
        order: Vec::new(),
        exports_by_file: HashMap::default(),
        diags: Vec::new(),
        entry_override: entry_override.map(str::to_owned),
    };
    state.visit(&canonical_entry, entry_path, true);
    if !state.diags.is_empty() {
        return Err(state.diags);
    }

    let mut combined = String::new();
    let mut segments = Vec::with_capacity(state.order.len());
    let mut cur_line: u32 = 1;
    for unit in &state.order {
        let combined_byte_start = combined.len() as u32;
        let (transformed, chunks, orig_transformed_len) =
            apply_line_preserving_edits(&unit.src, &unit.edits, &unit.aliases);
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
            orig_line_starts: compute_line_starts(&unit.src),
            comb_line_starts: compute_line_starts(&transformed[..orig_transformed_len as usize]),
        });
        combined.push_str(&transformed);
        if !transformed.ends_with('\n') {
            combined.push('\n');
        }
        cur_line += total_lines;
    }

    Ok(LinkedSource {
        entry_name: entry_path.display().to_string(),
        combined,
        segments,
    })
}

struct LinkState {
    visiting: Vec<PathBuf>,
    visited: HashSet<PathBuf>,
    order: Vec<ParsedUnit>,
    exports_by_file: HashMap<PathBuf, HashMap<String, ExportKind>>,
    diags: Vec<Diagnostic>,
    entry_override: Option<String>,
}

impl LinkState {
    fn visit(&mut self, canonical: &Path, display_path: &Path, is_entry: bool) {
        if self.visited.contains(canonical) {
            return;
        }
        let display = display_path.display().to_string();
        let src = if is_entry && let Some(ref ov) = self.entry_override {
            ov.clone()
        } else {
            let Ok(s) = std::fs::read_to_string(canonical) else {
                self.diags.push(Diagnostic {
                    code: "IBX0002",
                    severity: crate::diag::Severity::Error,
                    file: display,
                    line: 1,
                    col: 1,
                    message: format!("Failed to read `{}`", canonical.display()),
                    why: "Imported `.ibx.ts` modules must be readable on disk.".into(),
                    fix_hint: "Verify the relative import path.".into(),
                    edits: Vec::new(),
                });
                return;
            };
            s
        };

        self.visiting.push(canonical.to_path_buf());

        let allocator = Allocator::default();
        let source_type = SourceType::ts().with_module(true);
        let parsed = Parser::new(&allocator, &src, source_type)
            .with_options(ParseOptions::default())
            .parse();

        let mut bag = DiagBag::new(&display, &src);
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

        let mut exports: HashMap<String, ExportKind> = HashMap::default();
        let mut edits: Vec<(usize, usize, String)> = Vec::new();
        let mut aliases: Vec<String> = Vec::new();
        type PendingImport = (PathBuf, u32, Vec<(String, String)>);
        let mut pending_imports: Vec<PendingImport> = Vec::new();

        for stmt in &parsed.program.body {
            match stmt {
                Statement::ImportDeclaration(imp) => {
                    let spec = imp.source.value.as_str().unwrap_or("");
                    let span = imp.span();
                    if crate::check_v011::validate_prelude_import(imp, &mut bag) {
                        edits.push((span.start as usize, span.end as usize, String::new()));
                        continue;
                    }
                    if !(spec.starts_with("./") || spec.starts_with("../")) {
                        // Allow `import type { ... }` external type-only imports silently.
                        if imp.import_kind == oxc_ast::ast::ImportOrExportKind::Type {
                            edits.push((span.start as usize, span.end as usize, String::new()));
                            continue;
                        }
                        bag.error(
                            "IBX1015",
                            span.start,
                            format!("Non-relative import `{spec}` is forbidden in `.ibx.ts`"),
                            "Ibex TS kernels are zero-runtime and cannot import external JS packages.",
                            "Import only relative `.ibx.ts` helper files (`./helper.ibx.ts`), or keep external packages in regular `.ts` outside the kernel.",
                        );
                        continue;
                    }
                    let Some(target) = resolve_relative_ibx(canonical, spec) else {
                        bag.error(
                            "IBX1015",
                            span.start,
                            format!("Cannot resolve relative import `{spec}`"),
                            "Each relative import must resolve to an existing `.ibx.ts` (or `.ts`) file.",
                            "Check the relative path and filename.",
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
                    let mut names = Vec::new();
                    if let Some(specs) = &imp.specifiers {
                        for sp in specs {
                            match sp {
                                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                                    let imported = s.imported.name().as_str().to_owned();
                                    let local = s.local.name.as_str().to_owned();
                                    names.push((imported, local));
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
                    // Blank out the import statement while preserving exact newlines!
                    edits.push((span.start as usize, span.end as usize, String::new()));
                    pending_imports.push((target, span.start, names));
                }
                Statement::ExportDeclaration(exp) => {
                    let decl = &exp.declaration;
                    match decl {
                        Declaration::FunctionDeclaration(f) => {
                            if let Some(id) = &f.id {
                                exports.insert(id.name.as_str().to_owned(), ExportKind::Function);
                            }
                        }
                        Declaration::TSTypeAliasDeclaration(t) => {
                            let tparams = t
                                .type_parameters
                                .as_ref()
                                .map(|tp| {
                                    tp.params
                                        .iter()
                                        .map(|p| p.name.name.as_str().to_owned())
                                        .collect()
                                })
                                .unwrap_or_default();
                            exports.insert(t.id.name.as_str().to_owned(), ExportKind::Type(tparams));
                        }
                        Declaration::VariableDeclaration(v) => {
                            for d in &v.declarations {
                                if let Some(id) = d.id.get_binding_identifier() {
                                    exports.insert(id.name.as_str().to_owned(), ExportKind::Value);
                                }
                            }
                        }
                        _ => {}
                    }
                    if !is_entry {
                        // Demote `export ` prefix so line numbers stay exact.
                        let exp_start = exp.span.start as usize;
                        let decl_start = decl.span().start as usize;
                        if decl_start > exp_start {
                            edits.push((exp_start, decl_start, String::new()));
                        }
                    }
                }
                _ => {}
            }
        }

        // Visit dependencies depth-first before pushing self.
        for (target, imp_off, names) in pending_imports {
            let dep_display = target.clone();
            self.visit(&target, &dep_display, false);
            if let Some(dep_exports) = self.exports_by_file.get(&target) {
                for (imported, local) in names {
                    match dep_exports.get(&imported) {
                        None => {
                            bag.error(
                                "IBX1017",
                                imp_off,
                                format!(
                                    "Module `{}` does not export `{imported}`",
                                    target.display()
                                ),
                                "Every imported symbol must be exported by the target `.ibx.ts` file.",
                                format!("Add `export` to `{imported}` in `{}` or fix the name.", target.display()),
                            );
                        }
                        Some(kind) if imported != local => match kind {
                            ExportKind::Type(tparams) => {
                                if tparams.is_empty() {
                                    aliases.push(format!("type {local} = {imported};"));
                                } else {
                                    let ps = tparams.join(", ");
                                    aliases.push(format!("type {local}<{ps}> = {imported}<{ps}>;"));
                                }
                            }
                            ExportKind::Value => aliases.push(format!("const {local} = {imported};")),
                            ExportKind::Function => {
                                bag.error(
                                    "IBX1018",
                                    imp_off,
                                    format!("Aliased function import `{imported} as {local}` is not supported"),
                                    "Ibex TS resolves direct function symbols by their declared name.",
                                    format!("Import `{imported}` without `as {local}`."),
                                );
                            }
                        },
                        Some(_) => {}
                    }
                }
            }
        }

        self.diags.extend(bag.into_vec());
        self.visiting.pop();
        self.visited.insert(canonical.to_path_buf());
        self.exports_by_file
            .insert(canonical.to_path_buf(), exports);
        self.order.push(ParsedUnit {
            display,
            src,
            edits,
            aliases,
        });
    }
}

fn resolve_relative_ibx(from_file: &Path, spec: &str) -> Option<PathBuf> {
    let dir = from_file.parent()?;
    let base = dir.join(spec);
    let candidates = [
        base.clone(),
        PathBuf::from(format!("{}.ibx.ts", base.display())),
        PathBuf::from(format!("{}.ts", base.display())),
    ];
    for c in candidates {
        if c.is_file()
            && let Ok(canon) = std::fs::canonicalize(&c)
        {
            return Some(canon);
        }
    }
    None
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
/// returning `(transformed_text, untouched_chunks, transformed_len_before_aliases)`.
fn apply_line_preserving_edits(
    src: &str,
    edits: &[(usize, usize, String)],
    aliases: &[String],
) -> (String, Vec<(u32, u32, u32)>, u32) {
    let mut sorted = edits.to_vec();
    sorted.sort_by_key(|(s, _, _)| *s);
    let mut out = String::with_capacity(src.len() + aliases.len() * 24);
    let mut chunks = Vec::with_capacity(sorted.len() + 1);
    let mut cursor = 0usize;
    for (start, end, repl) in sorted {
        if start < cursor || end > src.len() || start > end {
            continue;
        }
        if start > cursor {
            chunks.push((out.len() as u32, cursor as u32, (start - cursor) as u32));
        }
        out.push_str(&src[cursor..start]);
        out.push_str(&repl);
        // Preserve every `\n` inside the removed slice so 1-based line numbers remain exact!
        for b in src[start..end].bytes() {
            if b == b'\n' {
                out.push('\n');
            }
        }
        cursor = end;
    }
    if src.len() >= cursor {
        chunks.push((out.len() as u32, cursor as u32, (src.len() - cursor) as u32));
    }
    out.push_str(&src[cursor..]);
    let orig_transformed_len = out.len() as u32;
    if !aliases.is_empty() {
        if !out.ends_with('\n') {
            out.push('\n');
        }
        for a in aliases {
            out.push_str(a);
            out.push('\n');
        }
    }
    (out, chunks, orig_transformed_len)
}
