//! Read-only AOT fast-path & missed-optimization diagnostics (`--aot-report` / `--aot-report-json`).
//!
//! Reports per-function AOT compilation eligibility, active fast tiers (`fast_leaf`,
//! `pure_numeric_leaf`, `numeric_twin`, counted-loop specializations), and concrete reasons
//! any function missed a fast tier — zero `.ibc` format changes, zero runtime overhead.
//!
//! @ref LLP 0021.000#23-read-only---aot-report----aot-report-json-diagnostics-cratesibex-aotsrcreportrs — read-only AOT diagnostics

use crate::analyze::{CountedLoop, analyze_function, is_aot_eligible};
use crate::{direct_call, loop_opt_call};
use ibex_bc::{verify_function, verify_module_header};
use std::fmt::Write;

#[derive(Clone, Debug)]
pub struct AotLoopEntry {
    pub pc: usize,
    pub kind: &'static str,
}

#[derive(Clone, Debug)]
pub struct AotFuncReport {
    pub fn_id: u32,
    pub name: String,
    pub code_len: u32,
    pub num_regs: u16,
    pub num_params: u16,
    pub aot_compiled: bool,
    pub is_fast_leaf: bool,
    pub is_pure_numeric_leaf: bool,
    pub is_numeric_twin: bool,
    pub counted_loops: Vec<AotLoopEntry>,
    pub missed_reasons: Vec<&'static str>,
}

#[derive(Clone, Debug)]
pub struct AotModuleReport {
    pub num_functions: u32,
    pub functions: Vec<AotFuncReport>,
}

/// Analyze a verified `.ibc` module and produce a structured per-function AOT fast-path report.
pub fn analyze_module_report(ibc_bytes: &[u8]) -> Result<AotModuleReport, String> {
    let view = verify_module_header(ibc_bytes).map_err(|e| e.to_string())?;
    let nf = view.header.num_functions;
    for id in 0..nf {
        verify_function(&view, id).map_err(|e| e.to_string())?;
    }
    let mut functions = Vec::with_capacity(nf as usize);
    for id in 0..nf {
        let fa = analyze_function(&view, id)?;
        let name = view
            .string_entry(fa.meta.name_str)
            .map(|s| String::from_utf8_lossy(s.raw).into_owned())
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| "<anonymous>".to_owned());
        let aot_compiled = is_aot_eligible(&fa);
        let is_fast_leaf = aot_compiled && fa.is_fast_leaf;
        let is_pure_numeric_leaf = aot_compiled && loop_opt_call::is_pure_numeric_leaf(&fa);
        let is_numeric_twin = aot_compiled && direct_call::analyze_numeric_twin(&fa).is_some();
        let counted_loops: Vec<AotLoopEntry> = fa
            .counted_loops
            .iter()
            .map(|(&pc, cl)| {
                let kind = match cl {
                    CountedLoop::Uint8Sum { .. } => "uint8_sum",
                    CountedLoop::PureNumeric { .. } => "pure_numeric",
                    CountedLoop::DenseArrayReadLoop { .. } => "dense_array_read",
                    CountedLoop::TypedNumericLoop { .. } => "typed_numeric",
                    CountedLoop::CallLeafLoop { .. } => "call_leaf",
                    CountedLoop::StringByteLoop { .. } => "string_byte",
                };
                AotLoopEntry { pc, kind }
            })
            .collect();

        let mut missed_reasons = Vec::new();
        if !aot_compiled {
            if fa.meta.code_len > 8192 {
                missed_reasons.push("exceeds_aot_code_len_8192");
            }
            if fa.label_pcs.len() > 256 {
                missed_reasons.push("exceeds_aot_labels_256");
            }
        } else {
            if !fa.handlers.is_empty() {
                missed_reasons.push("has_exception_handlers");
            }
            if fa.has_loops && counted_loops.is_empty() && !is_numeric_twin {
                missed_reasons.push("loop_unspecialized");
            }
            if !fa.has_loops && !is_fast_leaf && !is_numeric_twin && fa.meta.num_params <= 3 {
                missed_reasons.push("not_fast_leaf");
            }
        }

        functions.push(AotFuncReport {
            fn_id: id,
            name,
            code_len: fa.meta.code_len,
            num_regs: fa.meta.num_regs,
            num_params: fa.meta.num_params,
            aot_compiled,
            is_fast_leaf,
            is_pure_numeric_leaf,
            is_numeric_twin,
            counted_loops,
            missed_reasons,
        });
    }
    Ok(AotModuleReport {
        num_functions: nf,
        functions,
    })
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl AotModuleReport {
    /// Compact human-readable table for `ibex3c --aot --aot-report`.
    pub fn format_text(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "AOT fast-path report ({} functions):", self.num_functions);
        for f in &self.functions {
            let mut tiers = Vec::new();
            if f.aot_compiled {
                tiers.push("aot");
            } else {
                tiers.push("interp-fallback");
            }
            if f.is_numeric_twin {
                tiers.push("numeric_twin");
            }
            if f.is_pure_numeric_leaf {
                tiers.push("pure_num_leaf");
            } else if f.is_fast_leaf {
                tiers.push("fast_leaf");
            }
            for lp in &f.counted_loops {
                tiers.push(lp.kind);
            }
            let missed = if f.missed_reasons.is_empty() {
                String::new()
            } else {
                format!(" missed=[{}]", f.missed_reasons.join(","))
            };
            let _ = writeln!(
                out,
                "  fn#{:<3} {:<24} bytes={:<4} regs={:<3} tiers=[{}]{}",
                f.fn_id,
                f.name,
                f.code_len,
                f.num_regs,
                tiers.join(","),
                missed
            );
        }
        out
    }

    /// Deterministic JSON representation for `ibex3c --aot --aot-report-json`.
    pub fn to_json(&self) -> String {
        let mut out = String::from("{\"numFunctions\":");
        let _ = write!(out, "{},\"functions\":[", self.num_functions);
        for (i, f) in self.functions.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                "{{\"fnId\":{},\"name\":{},\"codeLen\":{},\"numRegs\":{},\"numParams\":{},\"aotCompiled\":{},\"isFastLeaf\":{},\"isPureNumericLeaf\":{},\"isNumericTwin\":{},\"countedLoops\":[",
                f.fn_id,
                json_escape(&f.name),
                f.code_len,
                f.num_regs,
                f.num_params,
                f.aot_compiled,
                f.is_fast_leaf,
                f.is_pure_numeric_leaf,
                f.is_numeric_twin,
            );
            for (li, lp) in f.counted_loops.iter().enumerate() {
                if li > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{{\"pc\":{},\"kind\":{}}}", lp.pc, json_escape(lp.kind));
            }
            out.push_str("],\"missedReasons\":[");
            for (mi, r) in f.missed_reasons.iter().enumerate() {
                if mi > 0 {
                    out.push(',');
                }
                out.push_str(&json_escape(r));
            }
            out.push_str("]}");
        }
        out.push_str("]}");
        out
    }
}
