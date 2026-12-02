//! Source byte-offset to 1-based `(line, col)` index and compact `.ibc` line-table builder.

use ibex_bc::LineEntry;

use crate::ir::Instruction;

/// Precomputed byte offsets of line starts for O(log N) span-to-(line, col) lookups.
pub(crate) struct LineIndex<'a> {
    source: &'a str,
    line_starts: Vec<u32>,
}

impl<'a> LineIndex<'a> {
    pub fn new(source: &'a str) -> Self {
        let mut line_starts = vec![0u32];
        for (idx, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push((idx + 1) as u32);
            }
        }
        Self {
            source,
            line_starts,
        }
    }

    /// Convert a UTF-8 byte offset into 1-based `(line, col)` (column in UTF-16 code units).
    pub fn line_col(&self, offset: u32) -> (u32, u32) {
        let clamped = (offset as usize).min(self.source.len()) as u32;
        let line_idx = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts[line_idx] as usize;
        let col_slice = self
            .source
            .get(line_start..clamped as usize)
            .unwrap_or("");
        let col = col_slice.encode_utf16().count() as u32 + 1;
        (line_idx as u32 + 1, col)
    }
}

/// Materialize a deduplicated, sorted `Vec<LineEntry>` from finalized IR positions and spans.
pub(crate) fn build_line_table(
    positions: &[usize],
    instructions: &[Instruction],
    spans: &[Option<u32>],
    line_index: &LineIndex<'_>,
) -> Vec<LineEntry> {
    let mut entries: Vec<LineEntry> = Vec::new();
    for (index, instruction) in instructions.iter().enumerate() {
        let emits_code = match instruction {
            Instruction::Label(_) => false,
            Instruction::Bytes(b) => !b.is_empty(),
            Instruction::Branch { .. } => true,
        };
        if !emits_code {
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
