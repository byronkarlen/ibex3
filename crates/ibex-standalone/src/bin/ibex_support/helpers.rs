//! Build support helpers (stub/AOT lookup, JSON build reports, snapshot capture) for `ibex`.

use super::*;

pub(super) fn locate_aot_rt_lib(explicit: Option<PathBuf>, optimize_size: bool) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        if p.is_file() {
            return Ok(p);
        }
        return Err(format!("specified --aot-rt does not exist: {}", p.display()));
    }
    if let Ok(p) = env::var("IBEX_STANDALONE_AOT_RT_LIB") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    let mut cands = Vec::new();
    let host = host_target_name();
    if let Ok(home) = env::var("HOME") {
        cands.push(
            PathBuf::from(&home)
                .join(".ibex")
                .join("stubs")
                .join(host)
                .join("libibex_standalone_aot_rt.a"),
        );
    }
    if let Ok(exe) = env::current_exe()
        && let Some(dir) = exe.parent()
    {
        cands.push(dir.join("libibex_standalone_aot_rt.a"));
        if let Some(td) = dir.parent() {
            if optimize_size {
                cands.push(td.join("release-size/libibex_standalone_aot_rt.a"));
                cands.push(td.join("release/libibex_standalone_aot_rt.a"));
            } else {
                cands.push(td.join("release/libibex_standalone_aot_rt.a"));
                cands.push(td.join("release-size/libibex_standalone_aot_rt.a"));
            }
            cands.push(td.join("debug/libibex_standalone_aot_rt.a"));
        }
    }
    if optimize_size {
        cands.push(PathBuf::from("target/release-size/libibex_standalone_aot_rt.a"));
        cands.push(PathBuf::from("target/release/libibex_standalone_aot_rt.a"));
    } else {
        cands.push(PathBuf::from("target/release/libibex_standalone_aot_rt.a"));
        cands.push(PathBuf::from("target/release-size/libibex_standalone_aot_rt.a"));
    }
    cands.push(PathBuf::from("target/debug/libibex_standalone_aot_rt.a"));
    cands.into_iter().find(|p| p.is_file()).ok_or_else(|| {
        "could not locate libibex_standalone_aot_rt.a; run `cargo build --profile release-size -p ibex-standalone-aot-rt` or pass `--aot-rt <path>`".to_string()
    })
}

pub(super) fn build_aot_cli_binary(
    ibc_bytes: &[u8],
    output_path: &Path,
    rt_lib: &Path,
    aot_opts: &CompileAotOptions,
    flags: u32,
) -> Result<u64, String> {
    let emit_opts = EmitOptions {
        emit_main: false,
        embed_abi_header: true,
        symbol_prefix: "ibex_aot".to_string(),
        compile_mask: None,
        ..EmitOptions::default()
    };
    let mut c_src = emit_c_module_with_options(ibc_bytes, &emit_opts)?;
    c_src.push_str("\nstatic const uint8_t ibex_standalone_ibc_bytes[] = {\n");
    for chunk in ibc_bytes.chunks(16) {
        c_src.push_str("    ");
        for b in chunk {
            let _ = write!(c_src, "0x{b:02x}, ");
        }
        c_src.push('\n');
    }
    c_src.push_str("};\n");
    let _ = writeln!(
        c_src,
        "extern int ibex_standalone_aot_main(const uint8_t *ibc_ptr, size_t ibc_len, uint64_t expected_hash, uint32_t abi_version, const void *fns_ptr, size_t num_fns, uint32_t flags);\nint main(void) {{\n    return ibex_standalone_aot_main(ibex_standalone_ibc_bytes, sizeof(ibex_standalone_ibc_bytes), ibex_aot_ibc_hash, ibex_aot_abi_version, ibex_aot_fns, ibex_aot_num_fns, {flags}u);\n}}"
    );

    ibex_aot::link_c_with_runtime(&c_src, fnv1a64(ibc_bytes), output_path, rt_lib, aot_opts)?;
    Ok(fs::metadata(output_path).map(|m| m.len()).unwrap_or(0))
}

pub(super) fn locate_stub(
    explicit: Option<PathBuf>,
    profile: StubProfile,
    target: Option<&str>,
) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        if p.is_file() {
            return Ok(p);
        }
        return Err(format!("specified --stub does not exist: {}", p.display()));
    }
    if target.is_none()
        && let Ok(env_p) = env::var("IBEX_STUB")
    {
        let p = PathBuf::from(env_p);
        if p.is_file() {
            return Ok(p);
        }
    }
    let preferred = profile.stub_filename();
    let fallbacks: &[&str] = match profile {
        StubProfile::Sqlite => &[preferred, "ibex-stub"],
        StubProfile::Net => &[preferred, "ibex-stub-sqlite", "ibex-stub"],
        StubProfile::Crypto => &[preferred, "ibex-stub-net", "ibex-stub-sqlite", "ibex-stub"],
        StubProfile::Cli | StubProfile::Auto => &[
            preferred,
            "ibex-stub-crypto",
            "ibex-stub-net",
            "ibex-stub-sqlite",
            "ibex-stub",
        ],
    };

    let effective_target: &str = match target {
        Some(t) => t,
        None => host_target_name(),
    };
    let mut dirs = Vec::new();
    if let Ok(stubs_dir) = env::var("IBEX_STUBS_DIR") {
        let base = PathBuf::from(stubs_dir);
        dirs.push(base.join(effective_target));
        if target.is_none() {
            dirs.push(base);
        }
    }
    if let Ok(home) = env::var("HOME") {
        // Always search `~/.ibex/stubs/<host_target>/` where `ibex stubs pull host` installs (LLP 0022 §2.2).
        dirs.push(
            PathBuf::from(home)
                .join(".ibex")
                .join("stubs")
                .join(effective_target),
        );
    }
    if let Ok(exe) = env::current_exe()
        && let Some(dir) = exe.parent()
    {
        if let Some(t) = target {
            dirs.push(dir.join("stubs").join(t));
            if let Some(td) = dir.parent() {
                dirs.push(td.join("release-size").join(t));
            }
        } else {
            dirs.push(dir.to_path_buf());
        }
    }
    if let Some(t) = target {
        dirs.push(PathBuf::from("target/release-size").join(t));
    } else {
        dirs.push(PathBuf::from("target/release-size"));
        dirs.push(PathBuf::from("target/release"));
        dirs.push(PathBuf::from("target/debug"));
    }

    for name in fallbacks {
        for dir in &dirs {
            let cand = dir.join(name);
            if cand.is_file() {
                return Ok(cand);
            }
        }
    }
    let msg = match target {
        Some(t) => format!(
            "could not locate prebuilt `{preferred}` for target `{t}`; run `ibex stubs pull {t}` or set `IBEX_STUBS_DIR` / `--stub <path>`"
        ),
        None => format!(
            "could not locate prebuilt `{preferred}`; run `ibex stubs pull host`, `./scripts/build-standalone-stubs.sh`, or pass `--stub <path>`"
        ),
    };
    Err(msg)
}

pub(super) fn json_escape(out: &mut String, s: &str) {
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
}

pub(super) fn format_diagnostics_array(out: &mut String, diagnostics: &[CompileDiagnostic]) {
    out.push('[');
    for (i, d) in diagnostics.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"file\":");
        json_escape(out, &d.file);
        let _ = write!(out, ",\"line\":{},\"col\":{}", d.line, d.col);
        if let Some(el) = d.end_line {
            let _ = write!(out, ",\"endLine\":{el}");
        }
        if let Some(ec) = d.end_col {
            let _ = write!(out, ",\"endCol\":{ec}");
        }
        out.push_str(",\"code\":");
        json_escape(out, &d.code);
        out.push_str(",\"message\":");
        json_escape(out, &d.message);
        if let Some(ref sl) = d.source_line {
            out.push_str(",\"sourceLine\":");
            json_escape(out, sl);
        }
        out.push('}');
    }
    out.push(']');
}

pub(super) fn emit_build_error(json: bool, exit_code: i32, message: &str, diagnostics: &[CompileDiagnostic]) -> i32 {
    if json {
        let mut out = format!("{{\"ok\":false,\"exitCode\":{exit_code},\"error\":");
        json_escape(&mut out, message);
        out.push_str(",\"diagnostics\":");
        format_diagnostics_array(&mut out, diagnostics);
        out.push('}');
        println!("{out}");
    } else {
        eprintln!("{message}");
    }
    exit_code
}

pub(super) fn format_build_ok_json(
    mode: &str,
    output: Option<&Path>,
    bytes: u64,
    profile: StubProfile,
    compiled: &CompiledEntry,
    total_ms: f64,
) -> String {
    let mut out = String::from("{\"ok\":true,\"exitCode\":0,\"mode\":");
    json_escape(&mut out, mode);
    if let Some(p) = output {
        out.push_str(",\"output\":");
        json_escape(&mut out, &p.to_string_lossy());
    }
    let _ = write!(out, ",\"bytes\":{bytes},\"profile\":");
    json_escape(&mut out, profile.as_str());
    out.push_str(",\"bundler\":");
    json_escape(&mut out, compiled.bundler_used);
    let _ = write!(
        out,
        ",\"ibcBytes\":{},\"bundleMs\":{:.2},\"compileMs\":{:.2},\"totalMs\":{:.2},\"usedNode\":[",
        compiled.ibc_bytes.len(),
        compiled.bundle_ms,
        compiled.compile_ms,
        total_ms
    );
    for (i, n) in compiled.used_node.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        json_escape(&mut out, n);
    }
    out.push_str("],\"diagnostics\":[]}");
    out
}


pub(super) fn capture_snapshot_payload(
    ibc_bytes: &[u8],
    vfs: &EmbeddedVfs,
    chosen_profile: StubProfile,
    opts: &BuildOpts,
) -> Result<Vec<u8>, String> {
    set_embedded_vfs(vfs.clone());
    let cfg = VmConfig {
        lockdown: false,
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).map_err(|e| format!("snapshot VM init failed: {e}"))?;
    let snap_crypto = matches!(
        chosen_profile,
        StubProfile::Crypto | StubProfile::Net | StubProfile::Sqlite
    );
    install_cli_host_with_profile(
        &mut vm,
        Vec::new(),
        opts.web_fetch,
        snap_crypto,
        !opts.no_lockdown,
    )
    .map_err(|e| format!("snapshot CLI host init failed: {e}"))?;

    let a_snap = vm.roots.atoms.intern("__ibex_snapshotting");
    let g = vm.roots.intrinsics.global_obj;
    let _ = put_own_prop_unchecked(&mut vm, g, a_snap, ibex_value::Value::from_bool(true));
    let ns = vm
        .run_module(ibc_bytes.to_vec())
        .map_err(|e| format!("snapshot module init failed: {e}"))?;
    let r_ns = vm.push_root(ns);
    let g = vm.roots.intrinsics.global_obj;
    let _ = put_own_prop_unchecked(&mut vm, g, a_snap, ibex_value::Value::from_bool(false));
    let entry_fn = if let Some(ref name) = opts.snapshot_entry {
        let a = vm.roots.atoms.intern(name);
        let ns_live = vm.root_at(r_ns);
        get_prop_by_atom(&mut vm, ns_live, a)
    } else {
        let a_main = vm.roots.atoms.intern("main");
        let ns_live = vm.root_at(r_ns);
        let v_main = get_prop_by_atom(&mut vm, ns_live, a_main);
        if v_main.is_object() {
            v_main
        } else {
            let a_def = vm.roots.atoms.intern("default");
            let ns_live = vm.root_at(r_ns);
            get_prop_by_atom(&mut vm, ns_live, a_def)
        }
    };
    vm.pop_roots(r_ns);
    if !entry_fn.is_object() {
        return Err(
            "--snapshot requires the module to export `main()` or `default` (or specify `--entry <name>`)"
                .to_string(),
        );
    }
    let r_entry = vm.push_root(entry_fn);
    let a_entry = vm.roots.atoms.intern("__ibex_entry");
    let g = vm.roots.intrinsics.global_obj;
    let entry_live = vm.root_at(r_entry);
    let reg_res = put_own_prop_unchecked(&mut vm, g, a_entry, entry_live);
    vm.pop_roots(r_entry);
    reg_res.map_err(|_| "OOM registering __ibex_entry".to_string())?;
    CliHostHandle::check_snapshot_clean()?;
    save_snapshot(&mut vm).map_err(|e| format!("save_snapshot failed: {e}"))
}

