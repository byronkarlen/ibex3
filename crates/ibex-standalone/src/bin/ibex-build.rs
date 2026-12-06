//! `ibex-build` — single-file TypeScript/JS CLI packager & dev runner (`LLP 0016`).
//!
//! Two modes:
//! 1. **Build single-file binary (default):**
//!    `ibex-build <entry.ts|js> -o <out-bin> [--profile auto|cli|crypto|net] [--stub <path>]
//!     [--embed <src>[=<mount>]]... [--snapshot] [--entry <fn>] [--no-gzip] [--no-minify] [--no-lockdown]`
//! 2. **Instant dev run (`ibex-build run`):**
//!    `ibex-build run <entry.ts|js> [--profile auto|cli|crypto|net] [-- <app-args...>]`
//!
//! @ref LLP 0016#31-build--packaging-pipeline — single-file CLI packager

use ibex_compile::{CompileOptions, compile_source};
use ibex_standalone::bundler::{
    BundlerMode, StubProfile, bundle_entry, detect_required_profile, detect_stub_format,
};
use ibex_standalone::cli_host::{
    CliHostHandle, install_cli_host_with_profile, set_embedded_vfs,
};
use ibex_standalone::trailer::{
    FLAG_CRYPTO, FLAG_NET, FLAG_NO_LOCKDOWN, FLAG_SNAPSHOT, FLAG_WEB_FETCH, append_payload_with_vfs,
};
use ibex_standalone::vfs::EmbeddedVfs;
use ibex_vm::object::{get_prop_by_atom, put_own_prop_unchecked};
use ibex_vm::{Vm, VmConfig, save_snapshot};
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::{self, Command};
use std::time::Instant;

struct BuildOpts {
    run_mode: bool,
    run_args: Vec<String>,
    entry: PathBuf,
    output: Option<PathBuf>,
    stub: Option<PathBuf>,
    profile: StubProfile,
    target: Option<String>,
    bundler: BundlerMode,
    embeds: Vec<(PathBuf, Option<String>)>,
    gzip: bool,
    minify: bool,
    no_lockdown: bool,
    web_fetch: bool,
    snapshot: bool,
    snapshot_entry: Option<String>,
}

fn usage() -> &'static str {
    "Usage:\n  ibex-build <entry.ts|js|mjs> -o <out-bin> [--profile auto|cli|crypto|net] [--target <target>] [--bundler auto|native|bun] [--stub <path>] [--embed <src>[=<mount>]]... [--snapshot] [--entry <exportName>] [--no-gzip] [--no-minify] [--no-lockdown] [--no-web]\n  ibex-build run <entry.ts|js|mjs> [--profile auto|cli|crypto|net] [--bundler auto|native|bun] [--stub <path>] [--no-lockdown] [-- <app-args...>]"
}

fn parse_embed_spec(raw: &str) -> (PathBuf, Option<String>) {
    if let Some((src, mount)) = raw.split_once('=') {
        (PathBuf::from(src), Some(mount.to_string()))
    } else {
        (PathBuf::from(raw), None)
    }
}

fn parse_args() -> Result<BuildOpts, String> {
    let mut args: Vec<String> = env::args().skip(1).collect();
    let run_mode = args.first().map(|s| s.as_str()) == Some("run");
    if run_mode {
        args.remove(0);
    }

    let mut entry: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut stub: Option<PathBuf> = None;
    let mut profile = StubProfile::Auto;
    let mut target: Option<String> = None;
    let mut bundler = BundlerMode::Auto;
    let mut embeds = Vec::new();
    let mut run_args = Vec::new();
    let mut gzip = true;
    let mut minify = !run_mode;
    let mut no_lockdown = false;
    let mut web_fetch = true;
    let mut snapshot = false;
    let mut snapshot_entry: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if run_mode && entry.is_some() {
            if arg == "--" {
                run_args.extend(args[i + 1..].iter().cloned());
            } else {
                run_args.extend(args[i..].iter().cloned());
            }
            break;
        }
        match arg {
            "-h" | "--help" => {
                println!("{}", usage());
                process::exit(0);
            }
            "-o" | "--outfile" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "-o requires a path".to_string())?;
                output = Some(PathBuf::from(v));
            }
            "--stub" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "--stub requires a path".to_string())?;
                stub = Some(PathBuf::from(v));
            }
            "--profile" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--profile requires auto|cli|crypto|net".to_string())?;
                profile = StubProfile::parse(v)?;
            }
            "--target" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--target requires a target name (e.g. linux-x64, macos-arm64)".to_string())?;
                target = Some(v.clone());
            }
            "--bundler" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--bundler requires auto|native|bun".to_string())?;
                bundler = BundlerMode::parse(v)?;
            }
            "--embed" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--embed requires <path>[=<mount>]".to_string())?;
                embeds.push(parse_embed_spec(v));
            }
            "--snapshot" => snapshot = true,
            "--entry" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--entry requires an export name".to_string())?;
                snapshot_entry = Some(v.clone());
                snapshot = true;
            }
            "--no-gzip" => gzip = false,
            "--no-minify" => minify = false,
            "--no-lockdown" => no_lockdown = true,
            "--no-web" => web_fetch = false,
            flag if flag.starts_with('-') => return Err(format!("unknown flag {flag:?}")),
            pos => {
                if entry.is_some() {
                    return Err(format!("unexpected extra positional argument {pos:?}"));
                }
                entry = Some(PathBuf::from(pos));
            }
        }
        i += 1;
    }

    let entry = entry.ok_or_else(|| "missing entry file".to_string())?;
    if !run_mode && output.is_none() {
        return Err("missing -o <out-bin>".to_string());
    }
    Ok(BuildOpts {
        run_mode,
        run_args,
        entry,
        output,
        stub,
        profile,
        target,
        bundler,
        embeds,
        gzip,
        minify,
        no_lockdown,
        web_fetch,
        snapshot,
        snapshot_entry,
    })
}

fn locate_stub(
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
    if let Ok(env_p) = env::var("IBEX_STUB") {
        let p = PathBuf::from(env_p);
        if p.is_file() {
            return Ok(p);
        }
    }
    let preferred = profile.stub_filename();
    let fallbacks: &[&str] = match profile {
        StubProfile::Net => &[preferred, "ibex-stub"],
        StubProfile::Crypto => &[preferred, "ibex-stub-net", "ibex-stub"],
        StubProfile::Cli | StubProfile::Auto => {
            &[preferred, "ibex-stub-crypto", "ibex-stub-net", "ibex-stub"]
        }
    };

    let mut dirs = Vec::new();
    if let Ok(stubs_dir) = env::var("IBEX_STUBS_DIR") {
        let base = PathBuf::from(stubs_dir);
        if let Some(t) = target {
            dirs.push(base.join(t));
        }
        dirs.push(base);
    }
    if let Ok(home) = env::var("HOME")
        && let Some(t) = target
    {
        dirs.push(PathBuf::from(home).join(".ibex").join("stubs").join(t));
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
            "could not locate prebuilt `{preferred}` for target `{t}`; place it in `~/.ibex/stubs/{t}/{preferred}` or set `IBEX_STUBS_DIR` / `--stub <path>`"
        ),
        None => format!(
            "could not locate prebuilt `{preferred}`; run `./scripts/build-standalone-stubs.sh` or pass `--stub <path>`"
        ),
    };
    Err(msg)
}

fn main() {
    let opts = match parse_args() {
        Ok(o) => o,
        Err(e) => {
            eprintln!("ibex-build: {e}\n{}", usage());
            process::exit(2);
        }
    };

    let t_total = Instant::now();

    // 1. Bundle
    let t_bundle = Instant::now();
    let (bundle_src, used_node, bundler_used) =
        match bundle_entry(&opts.entry, opts.minify, opts.bundler) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("{e}");
                process::exit(1);
            }
        };
    let bundle_ms = t_bundle.elapsed().as_secs_f64() * 1000.0;

    // Auto-select smallest matching profile (or validate explicit profile fail-closed)
    let required_profile = detect_required_profile(&bundle_src, &used_node);
    let chosen_profile = match opts.profile {
        StubProfile::Auto => required_profile,
        explicit => {
            if (explicit == StubProfile::Cli
                && (required_profile == StubProfile::Crypto || required_profile == StubProfile::Net))
                || (explicit == StubProfile::Crypto && required_profile == StubProfile::Net)
            {
                eprintln!(
                    "ibex-build: app requires profile `{}` but `--profile {}` was specified (fail-closed per LLP 0016)",
                    required_profile.as_str(),
                    explicit.as_str()
                );
                process::exit(3);
            }
            explicit
        }
    };

    let stub_path = match locate_stub(opts.stub, chosen_profile, opts.target.as_deref()) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("ibex-build: {e}");
            process::exit(2);
        }
    };
    let stub_fmt = detect_stub_format(&stub_path);

    // Pack optional --embed VFS files (relative mounts resolve under `/$ibex/<mount>`)
    let mut vfs = EmbeddedVfs::new();
    for (src_path, mount_opt) in &opts.embeds {
        let mount = match mount_opt {
            Some(m) if m.starts_with('/') => m.clone(),
            Some(m) => format!("/$ibex/{m}"),
            None => {
                let base = src_path
                    .file_name()
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_else(|| "assets".to_string());
                format!("/$ibex/{base}")
            }
        };
        if let Err(e) = vfs.add_host_path(src_path, &mount) {
            eprintln!("ibex-build: {e}");
            process::exit(1);
        }
    }

    // 2. Compile to .ibc in-process (and optionally capture an IBS0 post-init snapshot)
    let t_compile = Instant::now();
    let compile_opts = CompileOptions {
        filename: opts.entry.to_string_lossy().into_owned(),
        return_module_namespace: opts.snapshot,
        ..CompileOptions::default()
    };
    let ibc_bytes = match compile_source(&bundle_src, &compile_opts) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("ibex-build: compile error: {e}");
            process::exit(1);
        }
    };

    // Dev runner mode: `ibex-build run <entry.ts> [-- args...]`
    if opts.run_mode {
        let tmp_ibc = env::temp_dir().join(format!("ibex-run-{}.ibc", process::id()));
        if let Err(e) = fs::write(&tmp_ibc, &ibc_bytes) {
            eprintln!("ibex-build run: failed to write temp .ibc: {e}");
            process::exit(1);
        }
        let mut cmd = Command::new(&stub_path);
        if opts.no_lockdown {
            cmd.arg("--no-lockdown");
        }
        cmd.arg(&tmp_ibc).args(&opts.run_args);
        let status = cmd.status();
        let _ = fs::remove_file(&tmp_ibc);
        match status {
            Ok(s) => process::exit(s.code().unwrap_or(1)),
            Err(e) => {
                eprintln!("ibex-build run: failed to launch {}: {e}", stub_path.display());
                process::exit(1);
            }
        }
    }

    let payload_bytes = if opts.snapshot {
        set_embedded_vfs(vfs.clone());
        let cfg = VmConfig {
            lockdown: false,
            ..VmConfig::default()
        };
        let mut vm = Vm::new(cfg).unwrap_or_else(|e| {
            eprintln!("ibex-build: snapshot VM init failed: {e}");
            process::exit(1);
        });
        let snap_crypto = matches!(chosen_profile, StubProfile::Crypto | StubProfile::Net);
        if let Err(e) = install_cli_host_with_profile(
            &mut vm,
            Vec::new(),
            opts.web_fetch,
            snap_crypto,
            !opts.no_lockdown,
        ) {
            eprintln!("ibex-build: snapshot CLI host init failed: {e}");
            process::exit(1);
        }
        // Mark snapshot-capture phase so `if (import.meta.main)` guards do not fire during
        // build-time module evaluation; `ibex-stub` invokes `__ibex_entry()` at runtime.
        let a_snap = vm.roots.atoms.intern("__ibex_snapshotting");
        let g = vm.roots.intrinsics.global_obj;
        let _ = put_own_prop_unchecked(&mut vm, g, a_snap, ibex_value::Value::from_bool(true));
        let ns = vm.run_module(ibc_bytes).unwrap_or_else(|e| {
            eprintln!("ibex-build: snapshot module init failed: {e}");
            process::exit(1);
        });
        let g = vm.roots.intrinsics.global_obj;
        let _ = put_own_prop_unchecked(&mut vm, g, a_snap, ibex_value::Value::from_bool(false));
        let r_ns = vm.push_root(ns);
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
            eprintln!(
                "ibex-build: --snapshot requires the module to export `main()` or `default` (or specify `--entry <name>`)"
            );
            process::exit(1);
        }
        let a_entry = vm.roots.atoms.intern("__ibex_entry");
        let g = vm.roots.intrinsics.global_obj;
        if put_own_prop_unchecked(&mut vm, g, a_entry, entry_fn).is_err() {
            eprintln!("ibex-build: OOM registering __ibex_entry");
            process::exit(1);
        }
        if let Err(e) = CliHostHandle::check_snapshot_clean() {
            eprintln!("ibex-build: {e}");
            process::exit(1);
        }
        save_snapshot(&mut vm).unwrap_or_else(|e| {
            eprintln!("ibex-build: save_snapshot failed: {e}");
            process::exit(1);
        })
    } else {
        ibc_bytes
    };
    let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;

    // 3. Package onto prebuilt stub
    let t_pkg = Instant::now();
    let mut flags = 0u32;
    if opts.no_lockdown {
        flags |= FLAG_NO_LOCKDOWN;
    }
    if opts.web_fetch {
        flags |= FLAG_WEB_FETCH;
    }
    if opts.snapshot {
        flags |= FLAG_SNAPSHOT;
    }
    if chosen_profile == StubProfile::Crypto || chosen_profile == StubProfile::Net {
        flags |= FLAG_CRYPTO;
    }
    if chosen_profile == StubProfile::Net {
        flags |= FLAG_NET;
    }
    let output_path = opts.output.unwrap();
    let stats = match append_payload_with_vfs(
        &stub_path,
        &output_path,
        &payload_bytes,
        if vfs.is_empty() { None } else { Some(&vfs) },
        opts.gzip,
        flags,
    ) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("ibex-build: {e}");
            process::exit(1);
        }
    };
    let pkg_ms = t_pkg.elapsed().as_secs_f64() * 1000.0;
    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;

    println!(
        "Built {} ({:.2} MiB, {}, profile={}, bundler={}) in {:.0} ms [bundle {:.0} ms, compile {:.0} ms, package {:.0} ms]",
        output_path.display(),
        stats.final_binary_bytes as f64 / (1024.0 * 1024.0),
        stub_fmt,
        chosen_profile.as_str(),
        bundler_used,
        total_ms,
        bundle_ms,
        compile_ms,
        pkg_ms
    );
    println!(
        "  stub: {} ({:.2} MiB) | bundle: {:.1} KiB | payload: {:.1} KiB -> stored: {:.1} KiB ({}){}",
        stub_path.file_name().unwrap_or_default().to_string_lossy(),
        stats.stub_bytes as f64 / (1024.0 * 1024.0),
        bundle_src.len() as f64 / 1024.0,
        stats.raw_ibc_bytes as f64 / 1024.0,
        stats.stored_payload_bytes as f64 / 1024.0,
        if stats.gzip { "gzip" } else { "raw" },
        if vfs.is_empty() {
            String::new()
        } else {
            format!(" | vfs: {} file(s)", vfs.len())
        }
    );
    if !used_node.is_empty() {
        println!("  node:* imports: {}", used_node.join(", "));
    }
}
