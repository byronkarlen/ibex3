//! Opt-in slow-path telemetry and hotspot breakdown for profiling real-world JS/TS programs.
//!
//! All counters are incremented exclusively inside already-slow Rust `ibex_slow_*` helpers
//! (zero cost on the C/AOT fast paths). Detailed maps are populated only when
//! `detail == true` (enabled via `--stats-detail` or `IBEX_STATS_DETAIL=1`).

use crate::abi::Pic4;
use crate::builtin_ids::BuiltinId;
use ibex_heap::{CellHeader, CellKind};
use ibex_value::Value;
use std::collections::HashMap;
use std::fmt::Write as _;

#[derive(Default, Debug)]
pub struct SlowStats {
    pub detail: bool,
    pub get_by_val: u64,
    pub put_by_val: u64,
    pub construct: u64,
    pub call_builtin: u64,
    pub add: u64,
    pub strict_eq: u64,
    pub array_push: u64,
    pub get_length: u64,
    pub define_own: u64,
    // Detailed opt-in breakdowns (populated only when `detail == true`):
    pub get_id_pic_full: u64,
    pub get_id_pic_cold: u64,
    pub get_id_non_obj: u64,
    pub get_id_atoms: HashMap<u32, u64>,
    pub put_id_atoms: HashMap<u32, u64>,
    pub native_bids: HashMap<u32, u64>,
    pub builtin_ids: HashMap<u32, u64>,
    pub construct_closure: u64,
    pub construct_native: u64,
    pub construct_proxy: u64,
    pub add_str_str: u64,
    pub add_str_other: u64,
    pub add_other: u64,
}

impl SlowStats {
    pub fn from_env() -> Self {
        let detail = std::env::var("IBEX_STATS_DETAIL")
            .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
            .unwrap_or(false);
        Self {
            detail,
            ..Self::default()
        }
    }

    #[inline]
    pub fn record_get_by_id(&mut self, obj: Value, atom: u32, pic: Option<&Pic4>) {
        if !self.detail {
            return;
        }
        *self.get_id_atoms.entry(atom).or_insert(0) += 1;
        if !obj.is_object() {
            self.get_id_non_obj += 1;
        } else if let Some(p) = pic {
            if p.entries[3].shape_id != 0 {
                self.get_id_pic_full += 1;
            } else {
                self.get_id_pic_cold += 1;
            }
        }
    }

    #[inline]
    pub fn record_put_by_id(&mut self, atom: u32) {
        if !self.detail {
            return;
        }
        *self.put_id_atoms.entry(atom).or_insert(0) += 1;
    }

    #[inline]
    pub fn record_native_call(&mut self, bid: u32) {
        if !self.detail {
            return;
        }
        *self.native_bids.entry(bid).or_insert(0) += 1;
    }

    #[inline]
    pub fn record_builtin_call(&mut self, bid: u32) {
        self.call_builtin += 1;
        if !self.detail {
            return;
        }
        *self.builtin_ids.entry(bid).or_insert(0) += 1;
    }

    #[inline]
    pub fn record_construct(&mut self, hdr: CellHeader) {
        self.construct += 1;
        if !self.detail {
            return;
        }
        match hdr.kind() {
            Some(CellKind::Closure) => self.construct_closure += 1,
            Some(CellKind::NativeFn) => self.construct_native += 1,
            Some(CellKind::Proxy) => self.construct_proxy += 1,
            _ => {}
        }
    }

    #[inline]
    pub fn record_add(&mut self, a: Value, b: Value) {
        self.add += 1;
        if !self.detail {
            return;
        }
        if a.is_string() && b.is_string() {
            self.add_str_str += 1;
        } else if a.is_string() || b.is_string() {
            self.add_str_other += 1;
        } else {
            self.add_other += 1;
        }
    }

    pub fn format_detail(&self, atom_names: &[String]) -> String {
        if !self.detail {
            return String::new();
        }
        let mut out = String::new();
        let _ = writeln!(
            out,
            "stats-detail: get_id(pic_full={} pic_cold={} non_obj={}) construct(closure={} native={} proxy={}) add(str+str={} str+other={} other={}) get_val={} put_val={} define_own={} array_push={} get_len={} strict_eq={}",
            self.get_id_pic_full,
            self.get_id_pic_cold,
            self.get_id_non_obj,
            self.construct_closure,
            self.construct_native,
            self.construct_proxy,
            self.add_str_str,
            self.add_str_other,
            self.add_other,
            self.get_by_val,
            self.put_by_val,
            self.define_own,
            self.array_push,
            self.get_length,
            self.strict_eq,
        );

        let top_bids = |map: &HashMap<u32, u64>, label: &str, out: &mut String| {
            if map.is_empty() {
                return;
            }
            let mut pairs: Vec<(u32, u64)> = map.iter().map(|(&k, &v)| (k, v)).collect();
            pairs.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            let _ = write!(out, "  {label}:");
            for (bid, cnt) in pairs.into_iter().take(12) {
                let name = BuiltinId::from_u32(bid);
                let _ = write!(out, " {name:?}({bid})={cnt}");
            }
            out.push('\n');
        };
        top_bids(&self.native_bids, "top_native_calls", &mut out);
        top_bids(&self.builtin_ids, "top_op_builtins", &mut out);

        let top_atoms = |map: &HashMap<u32, u64>, label: &str, out: &mut String| {
            if map.is_empty() {
                return;
            }
            let mut pairs: Vec<(u32, u64)> = map.iter().map(|(&k, &v)| (k, v)).collect();
            pairs.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            let _ = write!(out, "  {label}:");
            for (atom, cnt) in pairs.into_iter().take(12) {
                let name = atom_names
                    .get(atom as usize)
                    .map(String::as_str)
                    .unwrap_or("?");
                let _ = write!(out, " .{name}={cnt}");
            }
            out.push('\n');
        };
        top_atoms(&self.get_id_atoms, "top_slow_get_id", &mut out);
        top_atoms(&self.put_id_atoms, "top_slow_put_id", &mut out);
        out
    }
}
