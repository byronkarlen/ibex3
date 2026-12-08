//! Source byte-offset to 1-based `(line, col)` index, optional Source Map v3 remapping,
//! and compact `.ibc` line-table builder.

use ibex_bc::LineEntry;
use oxc_ast::ast::ClassElement;
use oxc_span::GetSpan;

use crate::{
    ir::Instruction,
    scope::{Analysis, Unit},
    sourcemap::SourceMapV3,
};

/// Precomputed byte offsets of line starts for O(log N) span-to-(line, col) lookups,
/// optionally remapped through an ECMA-426 / Source Map v3 table or a constant `line_offset`
/// (e.g. when a host wraps an agent snippet with a synthetic line-0 header).
///
/// @ref LLP 0016.000#22-entry-only-compileoptionsline_offset-cratesibex-compilesrclibrsdebug_inforslimitsrsresolverrs — entry-only line_offset
pub(crate) struct LineIndex<'a> {
    source: &'a str,
    line_starts: Vec<u32>,
    source_map: Option<SourceMapV3>,
    line_offset: i32,
}

impl<'a> LineIndex<'a> {
    pub fn new(source: &'a str) -> Self {
        Self::with_source_map_and_offset(source, None, 0)
    }

    pub fn with_line_offset(source: &'a str, line_offset: i32) -> Self {
        Self::with_source_map_and_offset(source, None, line_offset)
    }

    pub fn with_source_map_and_offset(
        source: &'a str,
        source_map: Option<SourceMapV3>,
        line_offset: i32,
    ) -> Self {
        let mut line_starts = vec![0u32];
        for (idx, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push((idx + 1) as u32);
            }
        }
        Self {
            source,
            line_starts,
            source_map,
            line_offset,
        }
    }

    /// Convert a UTF-8 byte offset into raw unshifted 1-based `(line, col)` in `self.source`
    /// (column in UTF-16 code units).
    pub fn raw_line_col(&self, offset: u32) -> (u32, u32) {
        let clamped = (offset as usize).min(self.source.len()) as u32;
        let line_idx = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts[line_idx] as usize;
        let col_slice = self.source.get(line_start..clamped as usize).unwrap_or("");
        let col = col_slice.encode_utf16().count() as u32 + 1;
        (line_idx as u32 + 1, col)
    }

    /// Convert a UTF-8 byte offset into 1-based `(line, col)`, remapping through any attached
    /// Source Map v3 table or applying `self.line_offset` (clamped at 1).
    pub fn line_col(&self, offset: u32) -> (u32, u32) {
        let (line, col) = self.raw_line_col(offset);
        if let Some(sm) = &self.source_map
            && let Some((_, orig_line, orig_col)) = sm.lookup(line, col)
        {
            return (orig_line, orig_col);
        }
        if self.line_offset != 0 {
            let shifted = (line as i64 - self.line_offset as i64).max(1) as u32;
            return (shifted, col);
        }
        (line, col)
    }

    /// Resolve the mapped original source filename at `offset` if a Source Map v3 is attached.
    pub fn source_file_at(&self, offset: u32) -> Option<&str> {
        let sm = self.source_map.as_ref()?;
        let (line, col) = self.raw_line_col(offset);
        sm.lookup(line, col).map(|(f, _, _)| f)
    }

    /// Resolve the mapped original source filename for a compiled `Unit` if a Source Map v3 is attached.
    pub fn mapped_unit_file(&self, unit: Unit<'_>, analysis: &Analysis<'_>) -> Option<&str> {
        self.source_map.as_ref()?;
        let start = unit_span_start(unit, analysis)?;
        self.source_file_at(start)
    }
}

fn unit_span_start(unit: Unit<'_>, analysis: &Analysis<'_>) -> Option<u32> {
    match unit {
        Unit::Script(p) => p
            .body
            .iter()
            .find(|s| {
                !matches!(
                    s,
                    oxc_ast::ast::Statement::FunctionDeclaration(_)
                        | oxc_ast::ast::Statement::ClassDeclaration(_)
                        | oxc_ast::ast::Statement::TSTypeAliasDeclaration(_)
                        | oxc_ast::ast::Statement::TSInterfaceDeclaration(_)
                )
            })
            .or_else(|| p.body.first())
            .map(|s| s.span().start)
            .or(Some(p.span.start)),
        Unit::Function(f) => Some(f.span.start),
        Unit::Arrow(f) => Some(f.span.start),
        Unit::EmptyConstructor(c) => Some(c.span.start),
        Unit::DerivedEmptyConstructor(cid) | Unit::ClassFieldInit(cid) => {
            Some(analysis.classes[cid as usize].class.span.start)
        }
        Unit::ClassStaticField(cid, idx) => Some(
            analysis.classes[cid as usize].class.body.body[idx as usize]
                .span()
                .start,
        ),
        Unit::ClassStaticBlock(cid, idx) => analysis.classes[cid as usize]
            .class
            .body
            .body
            .iter()
            .filter_map(|e| match e {
                ClassElement::StaticBlock(b) => Some(b.span.start),
                _ => None,
            })
            .nth(idx as usize),
        Unit::ResumableDriver(outer_id) => match analysis.functions[outer_id as usize] {
            Unit::Function(f) => Some(f.span.start),
            Unit::Arrow(f) => Some(f.span.start),
            _ => None,
        },
        _ => None,
    }
}

/// Materialize a compact, deduplicated, sorted `Vec<LineEntry>` from finalized IR positions
/// and spans, emitting locations for function entry plus throwing instructions
/// (matching Hermes `-g1` `DebugInfoSetting::THROWING` backtrace fidelity).
pub(crate) fn build_line_table(
    positions: &[usize],
    instructions: &[Instruction],
    spans: &[Option<u32>],
    unit_start: Option<u32>,
    line_index: &LineIndex<'_>,
) -> Vec<LineEntry> {
    let mut entries: Vec<LineEntry> = Vec::new();
    if let Some(start_off) = unit_start {
        let (line, col) = line_index.line_col(start_off);
        entries.push(LineEntry { pc: 0, line, col });
    }
    for (index, instruction) in instructions.iter().enumerate() {
        let keep = match instruction {
            Instruction::Label(_) => false,
            Instruction::Bytes(b) => {
                if b.is_empty() {
                    false
                } else if entries.is_empty() {
                    true
                } else {
                    ibex_bc::Opcode::from_u8(b[0]).is_some_and(|op| op.spec().flags.may_throw)
                }
            }
            Instruction::Branch { op, .. } => {
                if entries.is_empty() {
                    true
                } else {
                    op.spec().flags.may_throw
                }
            }
        };
        if !keep {
            continue;
        }
        let Some(offset) = spans.get(index).copied().flatten() else {
            continue;
        };
        let pc = positions[index] as u32;
        let (line, col) = line_index.line_col(offset);
        if let Some(last) = entries.last_mut() {
            if last.line == line && last.col == col {
                continue;
            }
            if last.pc == pc {
                last.line = line;
                last.col = col;
                continue;
            }
        }
        entries.push(LineEntry { pc, line, col });
    }
    entries
}
