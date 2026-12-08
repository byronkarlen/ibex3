//! Flat C11 export wrapper emission (`LLP 0020.003 §2.4`), factored from `emit_c.rs`.

use std::fmt::Write as _;

use crate::emit_c::{FnCEmitter, c_impl_nf_symbol, c_impl_symbol};
use crate::emit_c_contracts::c_pod_struct_name;
use crate::emit_c_rt::{c_scalar_ty, emit_flat_export_sig, emit_flat_fueled_export_sig};
use crate::types::*;

impl<'a> FnCEmitter<'a> {
    /// Emit the flat public C11 export wrapper (`LLP 0020.003 §2.4`):
    /// validates `out_result`, buffer null/overflow, `SlabView` headers, entry exclusivity
    /// (including `SlabView` full raw range and output-slot disjointness), calls `ibx_impl_*`,
    /// and writes `*out_result` ONLY upon `IBX_OK`.
    pub(crate) fn emit_export_wrapper(&mut self, fueled: bool) {
        let f = self.func;
        let has_pod = f
            .params
            .iter()
            .any(|&pid| matches!(f.locals[pid.0 as usize].ty, Ty::Struct(_)));
        if !has_pod {
            self.out.push_str("IBX_C_EXPORT ");
        }
        if fueled {
            emit_flat_fueled_export_sig(f, &self.module.types, &self.opts.symbol_prefix, self.out);
        } else {
            emit_flat_export_sig(f, &self.module.types, &self.opts.symbol_prefix, false, self.out);
        }
        self.out.push_str(" {\n");
        let has_ret = !matches!(f.ret_ty, Ty::Void | Ty::Error);
        self.out.push_str("    const char *ibx_err = NULL;\n");
        self.out.push_str("    uint32_t ibx_st = IBX_OK;\n");
        self.out.push_str("    (void)ibx_err;\n");
        self.out.push_str("    (void)ibx_st;\n");
        if fueled {
            self.out.push_str(
                "    if (ibx_budget) { ibx_st = ibx_budget_charge(ibx_budget, 1u, &ibx_err); if (IBX_UNLIKELY(ibx_st != IBX_OK)) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; } }\n",
            );
        }

        if has_ret {
            self.out.push_str("    if (!out_result) {\n");
            self.out.push_str("        if (out_trap_msg) { *out_trap_msg = \"null out_result\"; }\n");
            self.out.push_str("        return IBX_TRAP_OTHER;\n");
            self.out.push_str("    }\n");
            // Ensure out_result and out_trap_msg do not overlap each other (pass NULL msg ptr so *out_result is untouched).
            self.out.push_str("    if (out_trap_msg) {\n");
            self.out.push_str("        ibx_st = ibx_check_disjoint(out_result, sizeof(*out_result), out_trap_msg, sizeof(*out_trap_msg), NULL);\n");
            self.out.push_str("        if (ibx_st != IBX_OK) { return ibx_st; }\n");
            self.out.push_str("    }\n");
        }

        // Validate every buffer parameter & construct internal views/slabs.
        let mut impl_args = Vec::with_capacity(f.params.len() + 3);
        let mut buf_ranges: Vec<(usize, String, u32, bool)> = Vec::new();
        for (idx, &pid) in f.params.iter().enumerate() {
            let p = &f.locals[pid.0 as usize];
            let is_written = f.written_params.get(idx).copied().unwrap_or(false);
            match p.ty {
                Ty::Bool | Ty::I32 | Ty::U32 | Ty::I64 | Ty::U64 | Ty::F64 => {
                    if let Some(r) = p.range {
                        crate::verify_ranged::emit_c_ranged_check(&format!("p_{idx}"), p.ty, r, self.out);
                    }
                    impl_args.push(format!("p_{idx}"));
                }
                Ty::I53 => {
                    let _ = writeln!(self.out, "    int64_t a_{idx} = 0; ibx_st = ibx_i53_check(p_{idx}, &a_{idx}, &ibx_err); if (ibx_st != IBX_OK) {{ if (out_trap_msg) {{ *out_trap_msg = ibx_err; }} return ibx_st; }}");
                    if let Some(r) = p.range {
                        crate::verify_ranged::emit_c_ranged_check(&format!("a_{idx}"), Ty::I53, r, self.out);
                    }
                    impl_args.push(format!("a_{idx}"));
                }
                Ty::TypedArray(k) => {
                    let es = k.elem_size();
                    let cname = k.c_arr_type();
                    let celem = k.c_elem();
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_check_buf(p_{idx}_ptr, p_{idx}_len, {es}u, &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                    let ptr_cast = if is_written {
                        format!("p_{idx}_ptr")
                    } else {
                        format!("({celem} *)(uintptr_t)p_{idx}_ptr")
                    };
                    let _ = writeln!(
                        self.out,
                        "    {cname} a_{idx} = {{ p_{idx}_len == 0u ? NULL : {ptr_cast}, p_{idx}_len }};"
                    );
                    buf_ranges.push((idx, format!("p_{idx}_ptr"), es, is_written));
                    impl_args.push(format!("a_{idx}"));
                }
                Ty::BytesView | Ty::StrSlice => {
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_check_buf(p_{idx}_ptr, p_{idx}_len, 1u, &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                    let _ = writeln!(
                        self.out,
                        "    IbxBytesView a_{idx} = {{ p_{idx}_len == 0u ? NULL : p_{idx}_ptr, p_{idx}_len }};"
                    );
                    buf_ranges.push((idx, format!("p_{idx}_ptr"), 1u32, false));
                    impl_args.push(format!("a_{idx}"));
                }
                Ty::SlabView(sid) => {
                    let stride = self.module.types.struct_def(sid).slab_stride.unwrap_or(8);
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_check_buf(p_{idx}_ptr, p_{idx}_len, 1u, &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                    let _ = writeln!(self.out, "    IbxSlabView a_{idx};");
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_slab_open(p_{idx}_ptr, p_{idx}_len, {stride}u, &a_{idx}, &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                    // Full raw byte range [p_ptr, p_ptr + p_len) is checked for overlap against all written buffers!
                    buf_ranges.push((idx, format!("p_{idx}_ptr"), 1u32, false));
                    impl_args.push(format!("a_{idx}"));
                }
                Ty::Struct(sid) => {
                    let s = self.module.types.struct_def(sid);
                    let needs_san = s
                        .fields
                        .iter()
                        .any(|fld| matches!(fld.ty, Ty::I53 | Ty::Bool));
                    if needs_san {
                        let cname = c_pod_struct_name(&s.name, &self.opts.symbol_prefix);
                        let _ = writeln!(self.out, "    {cname} a_{idx} = p_{idx};");
                        for fld in &s.fields {
                            match fld.ty {
                                Ty::I53 => {
                                    let _ = writeln!(
                                        self.out,
                                        "    ibx_st = ibx_i53_check(p_{idx}.f_{0}, &a_{idx}.f_{0}, &ibx_err); if (ibx_st != IBX_OK) {{ if (out_trap_msg) {{ *out_trap_msg = ibx_err; }} return ibx_st; }}",
                                        fld.name
                                    );
                                }
                                Ty::Bool => {
                                    let _ = writeln!(
                                        self.out,
                                        "    a_{idx}.f_{0} = p_{idx}.f_{0} ? 1u : 0u;",
                                        fld.name
                                    );
                                }
                                _ => {}
                            }
                            if let Some(r) = fld.range {
                                crate::verify_ranged::emit_c_ranged_check(&format!("a_{idx}.f_{}", fld.name), fld.ty, r, self.out);
                            }
                        }
                        impl_args.push(format!("a_{idx}"));
                    } else {
                        for fld in &s.fields {
                            if let Some(r) = fld.range {
                                crate::verify_ranged::emit_c_ranged_check(&format!("p_{idx}.f_{}", fld.name), fld.ty, r, self.out);
                            }
                        }
                        impl_args.push(format!("p_{idx}"));
                    }
                }
                _ => {
                    impl_args.push(format!("p_{idx}"));
                }
            }
        }

        // Check entry exclusivity for every (written, other) buffer pair (including full SlabView byte range)
        // plus output-slot disjointness against every writable buffer.
        for i in 0..buf_ranges.len() {
            let (idx_a, ref ptr_a, es_a, written_a) = buf_ranges[i];
            if written_a {
                // Disjoint from out_trap_msg (check first with NULL msg ptr so we never corrupt caller's trap slot).
                let _ = writeln!(
                    self.out,
                    "    if (out_trap_msg) {{ ibx_st = ibx_check_disjoint({ptr_a}, (uint64_t)p_{idx_a}_len * {es_a}u, out_trap_msg, sizeof(*out_trap_msg), NULL); if (ibx_st != IBX_OK) {{ return ibx_st; }} }}"
                );
                if has_ret {
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_check_disjoint({ptr_a}, (uint64_t)p_{idx_a}_len * {es_a}u, out_result, sizeof(*out_result), &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                }
                if fueled {
                    let _ = writeln!(
                        self.out,
                        "    if (ibx_budget) {{ ibx_st = ibx_check_disjoint({ptr_a}, (uint64_t)p_{idx_a}_len * {es_a}u, ibx_budget, sizeof(*ibx_budget), &ibx_err); if (ibx_st != IBX_OK) {{ if (out_trap_msg) {{ *out_trap_msg = ibx_err; }} return ibx_st; }} }}"
                    );
                }
            }
            for (idx_b, ptr_b, es_b, written_b) in buf_ranges.iter().skip(i + 1) {
                if written_a || *written_b {
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_check_disjoint({ptr_a}, (uint64_t)p_{idx_a}_len * {es_a}u, {ptr_b}, (uint64_t)p_{idx_b}_len * {es_b}u, &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                }
            }
        }

        if self.is_fn_recursive(f.id) {
            impl_args.push("0u".to_owned());
        }
        if fueled {
            impl_args.push("ibx_budget".to_owned());
        }
        if has_ret {
            if let Ty::Struct(sid) = f.ret_ty {
                let cname = c_pod_struct_name(&self.module.types.struct_def(sid).name, &self.opts.symbol_prefix);
                let _ = writeln!(self.out, "    {cname} ibx_res; memset(&ibx_res, 0, sizeof(ibx_res));");
            } else {
                let rty = c_scalar_ty(f.ret_ty);
                let _ = writeln!(self.out, "    {rty} ibx_res = 0;");
            }
            impl_args.push("&ibx_res".to_owned());
        }
        impl_args.push("&ibx_err".to_owned());

        let impl_sym = if fueled { c_impl_symbol(f) } else { c_impl_nf_symbol(f) };
        if f.req.bit_exact {
            // Invoke `IBX_NOINLINE` `ibx_impl[_nf]_*` via a `volatile` function pointer inside the
            // FP save/restore window so `-O3` cannot inline or hoist/sink FP ops across the pin.
            let mut param_tys: Vec<String> = Vec::with_capacity(f.params.len() + 4);
            for &pid in &f.params {
                let p = &f.locals[pid.0 as usize];
                let mut t = crate::emit_c::c_type(&self.module.types, p.ty, &self.opts.symbol_prefix);
                if matches!(p.ty, Ty::ValueArray(_)) {
                    t.push_str(" *");
                }
                param_tys.push(t);
            }
            if self.is_fn_recursive(f.id) {
                param_tys.push("uint32_t".to_owned());
            }
            if fueled {
                param_tys.push("IbxBudget *".to_owned());
            }
            if has_ret {
                let mut rt = crate::emit_c::c_type(&self.module.types, f.ret_ty, &self.opts.symbol_prefix);
                rt.push_str(" *");
                param_tys.push(rt);
            }
            param_tys.push("const char **".to_owned());
            let _ = writeln!(
                self.out,
                "    uint32_t (*volatile ibx_fp_call)({}) = {impl_sym};",
                param_tys.join(", ")
            );
            self.out.push_str("    IbxFpEnv ibx_fp_env = ibx_fp_pin_enter();\n");
            let _ = writeln!(self.out, "    ibx_st = ibx_fp_call({});", impl_args.join(", "));
            self.out.push_str("    ibx_fp_pin_exit(ibx_fp_env);\n");
        } else {
            let _ = writeln!(self.out, "    ibx_st = {impl_sym}({});", impl_args.join(", "));
        }
        self.out.push_str("    if (ibx_st != IBX_OK) {\n");
        self.out.push_str("        if (out_trap_msg) { *out_trap_msg = ibx_err; }\n");
        self.out.push_str("        return ibx_st;\n");
        self.out.push_str("    }\n");
        if has_ret {
            self.out.push_str("    *out_result = ibx_res;\n");
        }
        self.out.push_str("    if (out_trap_msg) { *out_trap_msg = NULL; }\n");
        self.out.push_str("    return IBX_OK;\n");
        self.out.push_str("}\n\n");
    }

}
