//! Offline PGO shape-cardinality and monomorphic-callee feedback for `ibex-aot` (`LLP 0023`).
//!
//! Feedback is exported by `ibex3 --pgo-feedback <out.pgo>` after running a workload and
//! consumed by `ibex3c --aot --aot-feedback <in.pgo>`.
//!
//! Key soundness invariants:
//! - Feedback NEVER hardcodes runtime `shape_id`s (which depend on allocation order or snapshots);
//!   it records only site-level IC cardinality & kind (`IcFeedbackKind`) so runtime `Pic4`
//!   validation remains 100% dynamic and falls back seamlessly if production diverges.
//! - Callee feedback keys by `(caller_fn_id, call_end_pc)` (compile-time `.ibc` constants) and
//!   emits a runtime `_cfid == TARGET && _cfm->aot_fn == {prefix}_fn_TARGET` guard with exact
//!   fallback and bit-exact fuel accounting.
//! - A mismatching `.ibc` content hash (`fnv1a64`) causes feedback to be ignored safely.
//!
//! @ref LLP 0023#4-offline-pgo-shape-and-callee-feedback — offline PGO shape & callee feedback

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// Site-level inline-cache cardinality & dominant kind observed during offline PGO training.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum IcFeedbackKind {
    /// Never populated during training (cold branch) -> emit compact OOL helper call.
    Cold = 0,
    /// Monomorphic ordinary object `PIC_OWN_INLINE` (1 observed shape).
    MonoOwnInline = 1,
    /// Bimorphic ordinary object `PIC_OWN_INLINE` (2 observed shapes).
    DiOwnInline = 2,
    /// Polymorphic ordinary object `PIC_OWN_INLINE` (3-4 observed shapes).
    PolyOwnInline = 3,
    /// Monomorphic prototype inline read `PIC_PROTO_INLINE` (epoch-guarded).
    MonoProtoInline = 4,
    /// Monomorphic ordinary object overflow read `PIC_OWN_OVERFLOW`.
    MonoOwnOverflow = 5,
    /// Monomorphic absent property read `PIC_ABSENT` (epoch-guarded).
    MonoAbsent = 6,
    /// Monomorphic property addition `PIC_ADD_INLINE` (for `PutById`).
    MonoAddInline = 7,
    /// Synthetic cell / primitive / getter / megamorphic / mixed.
    NonObjOrOther = 8,
}

impl IcFeedbackKind {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Cold),
            1 => Some(Self::MonoOwnInline),
            2 => Some(Self::DiOwnInline),
            3 => Some(Self::PolyOwnInline),
            4 => Some(Self::MonoProtoInline),
            5 => Some(Self::MonoOwnOverflow),
            6 => Some(Self::MonoAbsent),
            7 => Some(Self::MonoAddInline),
            8 => Some(Self::NonObjOrOther),
            _ => None,
        }
    }
}

/// Parsed offline PGO feedback for one `.ibc` module.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PgoFeedback {
    /// Expected FNV-1a 64-bit hash of the `.ibc` module (`0` = wildcard, e.g. unit tests).
    pub module_hash: u64,
    /// Functions verified (executed) during training; absent IC slots in these functions are `Cold`.
    pub verified_fns: BTreeSet<u32>,
    /// Observed `(fn_id, ic_slot) -> IcFeedbackKind` for populated IC slots.
    pub ic_kinds: BTreeMap<(u32, u8), IcFeedbackKind>,
    /// Monomorphic `(caller_fn_id, call_end_pc) -> (callee_fn_id, hits)` edges.
    pub mono_calls: BTreeMap<(u32, u32), (u32, u64)>,
}

impl PgoFeedback {
    /// Returns `true` when this feedback applies to an `.ibc` with content hash `hash`.
    #[inline]
    pub fn matches_hash(&self, hash: u64) -> bool {
        self.module_hash == 0 || self.module_hash == hash
    }

    /// Look up observed IC feedback for `(fn_id, ic_slot)`.
    /// Returns `Some(IcFeedbackKind::Cold)` if `fn_id` executed during training and `ic_slot` was
    /// never populated; returns `None` if `fn_id` never ran during training.
    #[inline]
    pub fn ic_kind(&self, fn_id: u32, ic_slot: u8) -> Option<IcFeedbackKind> {
        if let Some(&k) = self.ic_kinds.get(&(fn_id, ic_slot)) {
            return Some(k);
        }
        if self.verified_fns.contains(&fn_id) {
            return Some(IcFeedbackKind::Cold);
        }
        None
    }

    /// Look up a monomorphic same-module callee `fn_id` for a call instruction at `(pc, len)`.
    #[inline]
    pub fn mono_callee(&self, caller_fn_id: u32, pc: usize, len: usize) -> Option<u32> {
        if len == 0 {
            return None;
        }
        let end_pc = (pc + len - 1) as u32;
        self.mono_calls.get(&(caller_fn_id, end_pc)).map(|&(cid, _)| cid)
    }

    /// Collect all monomorphic callee `fn_id`s summed by total observed hits.
    pub fn hot_callees(&self) -> BTreeMap<u32, u64> {
        let mut totals = BTreeMap::new();
        for &(cid, hits) in self.mono_calls.values() {
            let entry = totals.entry(cid).or_insert(0u64);
            *entry = entry.saturating_add(hits);
        }
        totals
    }
}

/// Load and parse an offline `.pgo` feedback file from disk.
pub fn load_pgo_feedback(path: &Path) -> Result<PgoFeedback, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read PGO feedback {}: {e}", path.display()))?;
    parse_pgo_feedback(&text)
        .map_err(|e| format!("invalid PGO feedback {}: {e}", path.display()))
}

/// Parse deterministic line-oriented `.pgo` feedback text.
pub fn parse_pgo_feedback(text: &str) -> Result<PgoFeedback, String> {
    let mut fb = PgoFeedback::default();
    for (line_no, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(rest) = line.strip_prefix('#') {
            let r = rest.trim();
            if let Some(hex) = r.strip_prefix("hash=") {
                fb.module_hash = u64::from_str_radix(hex.trim(), 16)
                    .map_err(|_| format!("line {}: invalid hash '{hex}'", line_no + 1))?;
            }
            continue;
        }
        let mut parts = line.split_whitespace();
        match parts.next() {
            Some("fn") => {
                let fid: u32 = parts
                    .next()
                    .ok_or_else(|| format!("line {}: missing fn_id", line_no + 1))?
                    .parse()
                    .map_err(|_| format!("line {}: invalid fn_id", line_no + 1))?;
                fb.verified_fns.insert(fid);
            }
            Some("ic") => {
                let fid: u32 = parts
                    .next()
                    .ok_or_else(|| format!("line {}: missing fn_id", line_no + 1))?
                    .parse()
                    .map_err(|_| format!("line {}: invalid fn_id", line_no + 1))?;
                let slot: u8 = parts
                    .next()
                    .ok_or_else(|| format!("line {}: missing ic_slot", line_no + 1))?
                    .parse()
                    .map_err(|_| format!("line {}: invalid ic_slot", line_no + 1))?;
                let kind_u8: u8 = parts
                    .next()
                    .ok_or_else(|| format!("line {}: missing ic_kind", line_no + 1))?
                    .parse()
                    .map_err(|_| format!("line {}: invalid ic_kind", line_no + 1))?;
                let kind = IcFeedbackKind::from_u8(kind_u8)
                    .ok_or_else(|| format!("line {}: unknown ic_kind {kind_u8}", line_no + 1))?;
                fb.verified_fns.insert(fid);
                fb.ic_kinds.insert((fid, slot), kind);
            }
            Some("call") => {
                let caller: u32 = parts
                    .next()
                    .ok_or_else(|| format!("line {}: missing caller_fn_id", line_no + 1))?
                    .parse()
                    .map_err(|_| format!("line {}: invalid caller_fn_id", line_no + 1))?;
                let end_pc: u32 = parts
                    .next()
                    .ok_or_else(|| format!("line {}: missing call_pc", line_no + 1))?
                    .parse()
                    .map_err(|_| format!("line {}: invalid call_pc", line_no + 1))?;
                let callee: u32 = parts
                    .next()
                    .ok_or_else(|| format!("line {}: missing callee_fn_id", line_no + 1))?
                    .parse()
                    .map_err(|_| format!("line {}: invalid callee_fn_id", line_no + 1))?;
                let hits: u64 = parts
                    .next()
                    .unwrap_or("1")
                    .parse()
                    .map_err(|_| format!("line {}: invalid call hits", line_no + 1))?;
                fb.mono_calls.insert((caller, end_pc), (callee, hits));
            }
            Some(other) => {
                return Err(format!("line {}: unknown record '{other}'", line_no + 1));
            }
            None => {}
        }
    }
    Ok(fb)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_and_lookup_pgo_feedback() {
        let text = "\
# ibex-pgo-feedback v1
# hash=0123456789abcdef
fn 3
fn 7
ic 3 0 1
ic 3 1 4
call 3 18 7 42
";
        let fb = parse_pgo_feedback(text).unwrap();
        assert!(fb.matches_hash(0x0123_4567_89ab_cdef));
        assert!(!fb.matches_hash(0x1111));
        assert_eq!(fb.ic_kind(3, 0), Some(IcFeedbackKind::MonoOwnInline));
        assert_eq!(fb.ic_kind(3, 1), Some(IcFeedbackKind::MonoProtoInline));
        assert_eq!(fb.ic_kind(3, 2), Some(IcFeedbackKind::Cold));
        assert_eq!(fb.ic_kind(99, 0), None);
        assert_eq!(fb.mono_callee(3, 14, 5), Some(7));
        assert_eq!(fb.mono_callee(3, 14, 4), None);
        assert_eq!(fb.hot_callees().get(&7), Some(&42));
    }
}
