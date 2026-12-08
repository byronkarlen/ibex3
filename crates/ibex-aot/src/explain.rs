//! Structured AOT optimization & loop-blocker diagnostics (`--aot-explain`, `--aot-explain-json`).
//!
//! Runs pure `.ibc` analysis with ZERO Clang invocation and ZERO external serialization crates
//! (`serde`), emitting deterministic human-readable and JSON reports describing every function's
//! eligibility, register mode, `fast_leaf` / `direct_num` specialization, local alloc/concat/Math
//! fast paths, and per-loop specialization kind or actionable fallback blocker (`LLP 0018.004`).
//!
//! @ref LLP 0018.004#22---aot-explain----aot-explain-json-cratesibex-aotsrcexplainrs — structured AOT diagnostics

use crate::alloc_opt::plan_alloc_opts;
use crate::analyze::{CountedLoop, analyze_function, is_aot_eligible, MAX_AOT_FN_CODE_LEN, MAX_AOT_FN_LABELS};
use crate::direct_num::DirectNumMode;
use crate::fast_leaf;
use crate::loop_cfg;
use crate::math_opt::plan_math_calls;
use crate::EmitOptions;
use ibex_bc::{verify_function, verify_module_header};
use std::collections::BTreeMap;
use std::fmt::Write;

#[derive(Clone, Debug)]
pub struct LoopExplain {
    pub pc: usize,
    pub kind: &'static str,
    pub abc_eliminated: bool,
    pub restrict_fast: bool,
    pub narrowed_iv: bool,
    pub blocker: Option<String>,
}

#[derive(Clone, Debug)]
pub struct FnExplain {
    pub fn_id: u32,
    pub name: String,
    pub code_len: u32,
    pub num_regs: u16,
    pub num_labels: usize,
    pub status: &'static str,
    pub reg_mode: &'static str,
    pub compact_ics: bool,
    pub fast_leaf: bool,
    pub direct_num: &'static str,
    pub fused_obj_inits: u32,
    pub forwarded_reads: u32,
    pub dead_concat_lens: u32,
    pub fused_concats: u32,
    pub inlined_math_ops: u32,
    pub loops: Vec<LoopExplain>,
}

#[derive(Clone, Debug)]
pub struct AotExplainReport {
    pub num_functions: u32,
    pub functions: Vec<FnExplain>,
}

/// Analyze an `.ibc` module and return structured per-function and per-loop optimization diagnostics.
pub fn explain_module(ibc_bytes: &[u8], opts: &EmitOptions) -> Result<AotExplainReport, String> {
    let view = verify_module_header(ibc_bytes).map_err(|e| format!("invalid .ibc header: {e}"))?;
    let nf = view.header.num_functions;
    if let Some(ref mask) = opts.compile_mask
        && mask.len() != nf as usize
    {
        return Err(format!(
            "compile_mask length {} does not match module function count {nf}",
            mask.len()
        ));
    }

    let mut analyses = Vec::with_capacity(nf as usize);
    let mut pure_fast_leaves = Vec::new();
    for id in 0..nf {
        verify_function(&view, id).map_err(|e| format!("fn {id} verify failed: {e}"))?;
        let fa = analyze_function(&view, id)?;
        if is_aot_eligible(&fa)
            && opts.compile_mask.as_ref().is_none_or(|m| m[id as usize])
            && fast_leaf::is_pure_noalloc_fast_leaf(&fa)
        {
            pure_fast_leaves.push(id);
        }
        analyses.push(fa);
    }
    for fa in &mut analyses {
        loop_cfg::populate_cfg_loops(&view, fa, &pure_fast_leaves);
    }

    let mut functions = Vec::with_capacity(nf as usize);
    for fa in &analyses {
        let id = fa.fn_id;
        let name = view
            .string_entry(fa.meta.name_str)
            .and_then(|se| (!se.is_two_byte).then(|| std::str::from_utf8(se.raw).ok()).flatten())
            .filter(|s| !s.is_empty())
            .map(ToOwned::to_owned)
            .unwrap_or_else(|| format!("fn_{id}"));
        let status = if opts.compile_mask.as_ref().is_some_and(|m| !m[id as usize]) {
            "skipped_mask"
        } else if opts.compile_mask.is_none() && crate::select::is_cold_entry_init(&view, fa) {
            "skipped_cold_entry"
        } else if fa.meta.code_len > MAX_AOT_FN_CODE_LEN {
            "skipped_too_large"
        } else if fa.label_pcs.len() > MAX_AOT_FN_LABELS {
            "skipped_too_many_labels"
        } else {
            "compiled"
        };
        let reg_mode = if (fa.meta.num_regs as usize) > 48 {
            "frame_backed"
        } else {
            "scalar"
        };
        let compact_ics = fa.label_pcs.len() > 24
            || fa.meta.code_len > 2048
            || (!fa.has_loops && nf > 32);
        let direct_num = match fa.direct_num.as_ref().map(|d| d.mode) {
            Some(DirectNumMode::I32) => "i32",
            Some(DirectNumMode::F64) => "f64",
            None => "none",
        };
        let alloc_plan = plan_alloc_opts(&view, fa);
        let math_plan = plan_math_calls(&view, fa);
        let loop_math_ops: usize = fa.cfg_loops.values().map(|c| c.math_calls.len()).sum();

        let mut loops_by_pc: BTreeMap<usize, LoopExplain> = BTreeMap::new();
        for (&pc, cl) in &fa.counted_loops {
            let (kind, abc, restr, narrow) = match cl {
                CountedLoop::Uint8Sum { .. } => ("uint8_sum", true, false, true),
                CountedLoop::PureNumeric { .. } => ("pure_numeric", false, false, false),
                CountedLoop::DenseArrayReadLoop { .. } => ("dense_array_read", true, false, true),
                CountedLoop::TypedNumericLoop { .. } => ("typed_numeric", false, false, false),
            };
            loops_by_pc.insert(
                pc,
                LoopExplain {
                    pc,
                    kind,
                    abc_eliminated: abc,
                    restrict_fast: restr,
                    narrowed_iv: narrow,
                    blocker: None,
                },
            );
        }
        for (&pc, cfl) in &fa.cfg_loops {
            let has_abc = cfl.abc_restrict.is_some();
            loops_by_pc.insert(
                pc,
                LoopExplain {
                    pc,
                    kind: "cfg_unboxed",
                    abc_eliminated: has_abc,
                    restrict_fast: has_abc,
                    narrowed_iv: has_abc,
                    blocker: None,
                },
            );
        }
        for (&pc, reason) in &fa.loop_blockers {
            loops_by_pc.entry(pc).or_insert_with(|| LoopExplain {
                pc,
                kind: "fallback",
                abc_eliminated: false,
                restrict_fast: false,
                narrowed_iv: false,
                blocker: Some(reason.clone()),
            });
        }

        functions.push(FnExplain {
            fn_id: id,
            name,
            code_len: fa.meta.code_len,
            num_regs: fa.meta.num_regs,
            num_labels: fa.label_pcs.len(),
            status,
            reg_mode,
            compact_ics,
            fast_leaf: fa.is_fast_leaf,
            direct_num,
            fused_obj_inits: (alloc_plan.fused_inits.len() + alloc_plan.fused_arr_inits.len()) as u32,
            forwarded_reads: alloc_plan.forwarded_reads.len() as u32,
            dead_concat_lens: alloc_plan.dead_concat_lens.len() as u32,
            fused_concats: alloc_plan.fused_concats.len() as u32,
            inlined_math_ops: (math_plan.by_call.len() + loop_math_ops) as u32,
            loops: loops_by_pc.into_values().collect(),
        });
    }

    Ok(AotExplainReport {
        num_functions: nf,
        functions,
    })
}

impl AotExplainReport {
    /// Human-readable summary of every function and loop analyzed by `ibex-aot`.
    pub fn format_human(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "ibex-aot explain ({} functions):", self.num_functions);
        for f in &self.functions {
            let mut tags = Vec::new();
            if f.fast_leaf {
                tags.push("fast_leaf");
            }
            if f.direct_num != "none" {
                tags.push(if f.direct_num == "i32" {
                    "direct_num:i32"
                } else {
                    "direct_num:f64"
                });
            }
            if f.compact_ics {
                tags.push("compact_ics");
            }
            let tag_str = if tags.is_empty() {
                String::new()
            } else {
                format!(" [{}]", tags.join(", "))
            };
            let _ = writeln!(
                out,
                "  fn#{:<3} {:<24} {:<10} {:>4}B regs={:<3} labels={:<3} mode={:<12}{}",
                f.fn_id, f.name, f.status, f.code_len, f.num_regs, f.num_labels, f.reg_mode, tag_str
            );
            if f.fused_obj_inits > 0
                || f.forwarded_reads > 0
                || f.dead_concat_lens > 0
                || f.fused_concats > 0
                || f.inlined_math_ops > 0
            {
                let _ = writeln!(
                    out,
                    "        opts: fused_obj={} fwd_reads={} dead_concat_len={} fused_concat3={} math={}",
                    f.fused_obj_inits,
                    f.forwarded_reads,
                    f.dead_concat_lens,
                    f.fused_concats,
                    f.inlined_math_ops
                );
            }
            for lp in &f.loops {
                let mut lflags = Vec::new();
                if lp.abc_eliminated {
                    lflags.push("abc");
                }
                if lp.restrict_fast {
                    lflags.push("restrict");
                }
                if lp.narrowed_iv {
                    lflags.push("narrow_iv");
                }
                let fstr = if lflags.is_empty() {
                    String::new()
                } else {
                    format!(" ({})", lflags.join("+"))
                };
                if let Some(ref b) = lp.blocker {
                    let _ = writeln!(out, "        loop@pc={:<4} {:<16} blocker={b}", lp.pc, lp.kind);
                } else {
                    let _ = writeln!(out, "        loop@pc={:<4} {}{}", lp.pc, lp.kind, fstr);
                }
            }
        }
        out
    }

    /// Deterministic JSON report (zero serde dependency).
    pub fn format_json(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "{{");
        let _ = writeln!(out, "  \"num_functions\": {},", self.num_functions);
        let _ = writeln!(out, "  \"functions\": [");
        for (fi, f) in self.functions.iter().enumerate() {
            let comma = if fi + 1 < self.functions.len() { "," } else { "" };
            let _ = writeln!(out, "    {{");
            let _ = writeln!(out, "      \"fn_id\": {},", f.fn_id);
            let _ = writeln!(out, "      \"name\": {},", json_str(&f.name));
            let _ = writeln!(out, "      \"code_len\": {},", f.code_len);
            let _ = writeln!(out, "      \"num_regs\": {},", f.num_regs);
            let _ = writeln!(out, "      \"num_labels\": {},", f.num_labels);
            let _ = writeln!(out, "      \"status\": {},", json_str(f.status));
            let _ = writeln!(out, "      \"reg_mode\": {},", json_str(f.reg_mode));
            let _ = writeln!(out, "      \"compact_ics\": {},", f.compact_ics);
            let _ = writeln!(out, "      \"fast_leaf\": {},", f.fast_leaf);
            let _ = writeln!(out, "      \"direct_num\": {},", json_str(f.direct_num));
            let _ = writeln!(out, "      \"fused_obj_inits\": {},", f.fused_obj_inits);
            let _ = writeln!(out, "      \"forwarded_reads\": {},", f.forwarded_reads);
            let _ = writeln!(out, "      \"dead_concat_lens\": {},", f.dead_concat_lens);
            let _ = writeln!(out, "      \"fused_concats\": {},", f.fused_concats);
            let _ = writeln!(out, "      \"inlined_math_ops\": {},", f.inlined_math_ops);
            if f.loops.is_empty() {
                let _ = writeln!(out, "      \"loops\": []");
            } else {
                let _ = writeln!(out, "      \"loops\": [");
                for (li, lp) in f.loops.iter().enumerate() {
                    let lcomma = if li + 1 < f.loops.len() { "," } else { "" };
                    let blocker_json = match lp.blocker {
                        Some(ref s) => json_str(s),
                        None => "null".to_owned(),
                    };
                    let _ = writeln!(
                        out,
                        "        {{\"pc\": {}, \"kind\": {}, \"abc_eliminated\": {}, \"restrict_fast\": {}, \"narrowed_iv\": {}, \"blocker\": {}}}{lcomma}",
                        lp.pc,
                        json_str(lp.kind),
                        lp.abc_eliminated,
                        lp.restrict_fast,
                        lp.narrowed_iv,
                        blocker_json
                    );
                }
                let _ = writeln!(out, "      ]");
            }
            let _ = writeln!(out, "    }}{comma}");
        }
        let _ = writeln!(out, "  ]");
        let _ = writeln!(out, "}}");
        out
    }
}

fn json_str(s: &str) -> String {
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
