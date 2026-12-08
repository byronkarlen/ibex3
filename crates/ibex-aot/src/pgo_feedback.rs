//! Offline PGO shape-cardinality and monomorphic-callee feedback for `ibex-aot` (`LLP 0022`).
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
//! @ref LLP 0022 — offline PGO shape & callee feedback for AOT

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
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
    /// Synthetic cell / primitive / getter / megamorphic / mixed -> emit compact helper call.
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

    /// Collect all monomorphic callee `fn_id`s ranked by total observed hits (highest first).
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

/// Emit a 1-branch guarded direct inline fast-leaf call for a PGO-monomorphic fast-leaf callee.
/// Falls through cleanly (`_called == 0`) if the closure is different, non-fast, or bails out.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_pgo_mono_fast_leaf_try(
    out: &mut String,
    prefix: &str,
    tid: u32,
    this_expr: &str,
    a0: &str,
    a1: &str,
    a2: &str,
    a3: &str,
    dst: u8,
) {
    let _ = writeln!(
        out,
        "              if (__builtin_expect(_cfid == {tid}u && (budget > 1u) && (vm->aot_depth < IBEX_AOT_MAX_DEPTH) && (fp + 1 < vm->frames_end) && ((size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u), 1)) {{"
    );
    let _ = writeln!(
        out,
        "                  uint64_t _fl_ret = ETAG_UNDEFINED; FuncExecMeta *_lfm = &vm->funcs[{tid}u];"
    );
    let _ = writeln!(
        out,
        "                  if (__builtin_expect(_lfm->aot_fn == {prefix}_fn_{tid} && {prefix}_fast_leaf_{tid}(vm, cage, (uint32_t)_cv, _lfm->ics, {this_expr}, {a0}, {a1}, {a2}, {a3}, &_fl_ret), 1)) {{ --budget; r{dst} = _fl_ret; _called = 1; }}"
    );
    let _ = writeln!(out, "              }}");
}

/// Emit a self-contained guarded fast-leaf attempt for a compact call site whose PGO feedback
/// observed a monomorphic `fast_leaf` callee (`tid`), avoiding spill/reload and CallFrame push.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_pgo_compact_mono_fl_try(
    out: &mut String,
    prefix: &str,
    tid: u32,
    a0: &str,
    a1: &str,
    a2: &str,
    a3: &str,
) {
    let _ = writeln!(out, "      int _fl_ok = 0;");
    let _ = writeln!(out, "      if (__builtin_expect((_cv & PTAG_MASK) == PTAG_OBJECT && (budget > 1u) && (vm->aot_depth < IBEX_AOT_MAX_DEPTH) && (fp + 1 < vm->frames_end) && ((size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u), 1)) {{");
    let _ = writeln!(out, "          const uint8_t *_cl = cage + (uint32_t)_cv; uint64_t _cw0; uint32_t _cl_mod; memcpy(&_cw0, _cl, 8); memcpy(&_cl_mod, _cl + 20, 4);");
    let _ = writeln!(out, "          if (__builtin_expect(((uint32_t)_cw0 & 0xffu) == CELL_CLOSURE && _cl_mod == vm->cur_module_id && (uint32_t)(_cw0 >> 32) == {tid}u, 1)) {{");
    let _ = writeln!(out, "              FuncExecMeta *_lfm = &vm->funcs[{tid}u];");
    let _ = writeln!(out, "              if (__builtin_expect(_lfm->aot_fn == {prefix}_fn_{tid} && {prefix}_fast_leaf_{tid}(vm, cage, (uint32_t)_cv, _lfm->ics, _tv, {a0}, {a1}, {a2}, {a3}, &_cret), 1)) {{ --budget; _fl_ok = 1; }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      if (__builtin_expect(!_fl_ok, 0)) {{");
}

/// Emit a guarded direct C call (`{prefix}_fn_{tid}`) for a PGO-monomorphic AOT callee,
/// falling back to indirect `_cfm->aot_fn` or interpreter seam if the runtime callee differs.
pub(crate) fn emit_aot_call_dispatch(
    out: &mut String,
    prefix: &str,
    mono_aot_target: Option<u32>,
) {
    if let Some(tid) = mono_aot_target {
        let _ = writeln!(
            out,
            "              if (__builtin_expect(_cfid == {tid}u && _cfm->aot_fn == {prefix}_fn_{tid}, 1)) {{ vm->aot_depth++; _cst = {prefix}_fn_{tid}(vm, _nxt, &_cret); vm->aot_depth--; }}"
        );
        let _ = writeln!(
            out,
            "              else if (__builtin_expect(_cfm->aot_fn != NULL, 1)) {{ vm->aot_depth++; _cst = _cfm->aot_fn(vm, _nxt, &_cret); vm->aot_depth--; }}"
        );
        let _ = writeln!(
            out,
            "              else {{ _cst = ibex_aot_dispatch_interpreted_c(vm, _nxt, _cfid, &_cret); }}"
        );
    } else {
        let _ = writeln!(
            out,
            "              if (__builtin_expect(_cfm->aot_fn != NULL, 1)) {{ vm->aot_depth++; _cst = _cfm->aot_fn(vm, _nxt, &_cret); vm->aot_depth--; }}"
        );
        let _ = writeln!(
            out,
            "              else {{ _cst = ibex_aot_dispatch_interpreted_c(vm, _nxt, _cfid, &_cret); }}"
        );
    }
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
