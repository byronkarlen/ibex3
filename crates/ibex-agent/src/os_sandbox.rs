//! Defense-in-depth OS self-sandboxing for `ibex3-agent` (`LLP 0016.005 §2.4`).
//!
//! Strict thread-safe 3-stage startup order (zero Rust 2024 `env::remove_var` UB!):
//! - **Stage 1 (single-threaded, BEFORE ANY `thread::spawn`):** close all inherited FDs `>= 3`
//!   (`close_range` / `/proc/self/fd`), scrub inherited environment variables, set `RLIMIT_CORE=0`,
//!   `PR_SET_DUMPABLE=0`, and `PR_SET_NO_NEW_PRIVS=1`.
//! - **Stage 2 (caller spawns reader/writer threads and blocks on ready barrier).**
//! - **Stage 3 (Linux `x86_64` post-thread-spawn):** set soft+hard `RLIMIT_NOFILE=0` and install
//!   a strict `SECCOMP_SET_MODE_FILTER` + `SECCOMP_FILTER_FLAG_TSYNC` (`ret == 0`) **seccomp-bpf
//!   ALLOWLIST** blocking x32 ABI (`nr >= 0x4000_0000`), `PROT_EXEC` on `mmap`/`mprotect`,
//!   `personality`, `pkey_mprotect`, `memfd_create`, `shmat`, `execve`, `socket`, `openat`,
//!   `io_uring`, etc.
//!
//! Note: Host process ALWAYS remains authoritative over tool grants, budgets, and policy.
//!
//! @ref LLP 0016.005#24-layered-linux-x86_64-allowlist---sandbox-os-cratesibex-agentsrcos_sandboxrs — layered Linux allowlist --sandbox-os

/// Requested OS sandbox strictness mode.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum OsSandboxMode {
    Off,
    Auto,
    Strict,
}

/// Active OS sandbox level honestly reported in `describe`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum OsSandboxLevel {
    Off,
    PosixBasic,
    LinuxSeccompAllowlist,
}

impl OsSandboxLevel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::PosixBasic => "posix-basic",
            Self::LinuxSeccompAllowlist => "linux-seccomp-allowlist",
        }
    }

    pub const fn is_active(self) -> bool {
        !matches!(self, Self::Off)
    }
}

/// **Stage 1** — MUST be called while the process is **strictly single-threaded** (before
/// spawning stdin reader / stdout writer threads!).
///
/// Closes all inherited FDs `>= 3`, scrubs inherited environment variables safely, disables core
/// dumps (`RLIMIT_CORE=0`), and on Linux sets `PR_SET_DUMPABLE=0` + `PR_SET_NO_NEW_PRIVS=1`.
pub fn apply_stage1_single_threaded(mode: OsSandboxMode) -> Result<(), String> {
    if mode == OsSandboxMode::Off {
        return Ok(());
    }
    #[cfg(unix)]
    {
        close_inherited_fds_above_stderr(mode)?;
        // Safe: caller guarantees strictly single-threaded execution BEFORE any `thread::spawn`.
        let keys: Vec<std::ffi::OsString> = std::env::vars_os().map(|(k, _)| k).collect();
        for k in keys {
            unsafe {
                std::env::remove_var(&k);
            }
        }
        // Disable core dumps (`RLIMIT_CORE = 0`).
        unsafe {
            let zero = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            let _ = libc::setrlimit(libc::RLIMIT_CORE, &zero);
        }
        #[cfg(target_os = "linux")]
        unsafe {
            // Clear `READ_IMPLIES_EXEC` personality bit if inherited so `mmap(PROT_READ)` can
            // never silently become executable after seccomp checks `prot`!
            const READ_IMPLIES_EXEC: libc::c_ulong = 0x0040_0000;
            let pers = libc::personality(0xffff_ffff);
            if pers >= 0 && ((pers as libc::c_ulong) & READ_IMPLIES_EXEC) != 0 {
                let cleared = (pers as libc::c_ulong) & !READ_IMPLIES_EXEC;
                if libc::personality(cleared) < 0 {
                    if mode == OsSandboxMode::Strict {
                        return Err(format!(
                            "failed to clear READ_IMPLIES_EXEC personality: {}",
                            std::io::Error::last_os_error()
                        ));
                    }
                } else {
                    let verify = libc::personality(0xffff_ffff);
                    if (verify < 0 || ((verify as libc::c_ulong) & READ_IMPLIES_EXEC) != 0)
                        && mode == OsSandboxMode::Strict
                    {
                        return Err("READ_IMPLIES_EXEC personality remained set".into());
                    }
                }
            }
            if libc::prctl(libc::PR_SET_DUMPABLE, 0, 0, 0, 0) != 0 {
                return Err(format!(
                    "PR_SET_DUMPABLE=0 failed: {}",
                    std::io::Error::last_os_error()
                ));
            }
            if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 {
                return Err(format!(
                    "PR_SET_NO_NEW_PRIVS=1 failed: {}",
                    std::io::Error::last_os_error()
                ));
            }
        }
        Ok(())
    }
    #[cfg(not(unix))]
    {
        if mode == OsSandboxMode::Strict {
            Err("--sandbox-os=strict is unsupported on non-Unix platforms".into())
        } else {
            Ok(())
        }
    }
}

/// **Stage 3** — Called AFTER all worker I/O threads have spawned and reached their ready barrier!
///
/// Installs `RLIMIT_NOFILE=0` and the Linux `x86_64` `seccomp-bpf` allowlist (`TSYNC`, `ret == 0`).
pub fn apply_stage3_post_threads(mode: OsSandboxMode) -> Result<OsSandboxLevel, String> {
    if mode == OsSandboxMode::Off {
        return Ok(OsSandboxLevel::Off);
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        // Pre-warm stdlib HashMap random state & libgcc unwinding TLS before locking down.
        let mut warm = std::collections::HashMap::<u32, u32>::new();
        warm.insert(1, 2);
        drop(warm);

        // Lock soft+hard RLIMIT_NOFILE=0 (preserving already-open 0, 1, 2; blocking any new FD!).
        unsafe {
            let zero = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            if libc::setrlimit(libc::RLIMIT_NOFILE, &zero) != 0 {
                return Err(format!(
                    "RLIMIT_NOFILE=0 failed: {}",
                    std::io::Error::last_os_error()
                ));
            }
        }

        match linux_x86_64::install_seccomp_allowlist_tsync() {
            Ok(()) => Ok(OsSandboxLevel::LinuxSeccompAllowlist),
            Err(e) if mode == OsSandboxMode::Strict => Err(e),
            Err(_) => Ok(OsSandboxLevel::PosixBasic),
        }
    }

    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        if mode == OsSandboxMode::Strict {
            Err("--sandbox-os=strict requires Linux x86_64 seccomp-bpf allowlist".into())
        } else {
            #[cfg(unix)]
            {
                unsafe {
                    let zero = libc::rlimit {
                        rlim_cur: 0,
                        rlim_max: 0,
                    };
                    let _ = libc::setrlimit(libc::RLIMIT_NOFILE, &zero);
                }
                Ok(OsSandboxLevel::PosixBasic)
            }
            #[cfg(not(unix))]
            {
                Ok(OsSandboxLevel::Off)
            }
        }
    }
}

/// Subprocess self-test (`ibex3-agent --sandbox-os --selftest`): verifies Stage 1–3 actually
/// block `socket()`, `openat()`, and `mmap(..., PROT_EXEC)` with `EPERM`, and that inherited
/// secret env vars are scrubbed!
pub fn run_sandbox_selftest(mode: OsSandboxMode) -> Result<OsSandboxLevel, String> {
    apply_stage1_single_threaded(mode)?;
    let level = apply_stage3_post_threads(mode)?;
    if std::env::var_os("IBEX_TEST_SECRET").is_some() {
        return Err("IBEX_TEST_SECRET was not scrubbed by Stage 1".into());
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    if level == OsSandboxLevel::LinuxSeccompAllowlist {
        // 1. Verify `socket(AF_INET, SOCK_STREAM, 0)` fails with EPERM (proving seccomp, not EMFILE!).
        let sock = unsafe { libc::socket(libc::AF_INET, libc::SOCK_STREAM, 0) };
        if sock >= 0 {
            unsafe { libc::close(sock) };
            return Err("selftest FAIL: socket() unexpectedly succeeded".into());
        }
        let sock_err = std::io::Error::last_os_error().raw_os_error();
        if sock_err != Some(libc::EPERM) {
            return Err(format!(
                "selftest FAIL: socket() returned errno {sock_err:?}, expected EPERM ({})",
                libc::EPERM
            ));
        }

        // 2. Verify `openat(AT_FDCWD, "/etc/hosts", O_RDONLY)` fails with EPERM (proving seccomp!).
        let path = c"/etc/hosts";
        let fd = unsafe {
            libc::syscall(libc::SYS_openat, libc::AT_FDCWD, path.as_ptr(), libc::O_RDONLY, 0)
        };
        if fd >= 0 {
            unsafe { libc::close(fd as libc::c_int) };
            return Err("selftest FAIL: openat() unexpectedly succeeded".into());
        }
        let open_err = std::io::Error::last_os_error().raw_os_error();
        if open_err != Some(libc::EPERM) {
            return Err(format!(
                "selftest FAIL: openat() returned errno {open_err:?}, expected EPERM ({})",
                libc::EPERM
            ));
        }

        // 3. Verify `mmap(..., PROT_READ | PROT_EXEC, ...)` fails with EPERM (W^X ban!).
        let ptr = unsafe {
            libc::mmap(
                core::ptr::null_mut(),
                4096,
                libc::PROT_READ | libc::PROT_EXEC,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if ptr != libc::MAP_FAILED {
            unsafe { libc::munmap(ptr, 4096) };
            return Err("selftest FAIL: mmap(PROT_EXEC) unexpectedly succeeded".into());
        }
        let mmap_err = std::io::Error::last_os_error().raw_os_error();
        if mmap_err != Some(libc::EPERM) {
            return Err(format!(
                "selftest FAIL: mmap(PROT_EXEC) returned errno {mmap_err:?}, expected EPERM ({})",
                libc::EPERM
            ));
        }

        // 4. Verify legitimate `Cage` `mmap(PROT_READ | PROT_WRITE)` + `munmap` SUCCEEDS!
        let rw = unsafe {
            libc::mmap(
                core::ptr::null_mut(),
                4096,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if rw == libc::MAP_FAILED {
            return Err(format!(
                "selftest FAIL: legitimate mmap(PROT_READ|PROT_WRITE) blocked: {}",
                std::io::Error::last_os_error()
            ));
        }
        unsafe { libc::munmap(rw, 4096) };
        // 5. Verify cross-process `tgkill(1, 1, 0)` fails with EPERM (tgid-pinned!).
        let tg = unsafe { libc::syscall(libc::SYS_tgkill, 1i64, 1i64, 0i64) };
        if tg >= 0 {
            return Err("selftest FAIL: cross-process tgkill unexpectedly succeeded".into());
        }
        let tg_err = std::io::Error::last_os_error().raw_os_error();
        if tg_err != Some(libc::EPERM) {
            return Err(format!(
                "selftest FAIL: cross-process tgkill returned errno {tg_err:?}, expected EPERM ({})",
                libc::EPERM
            ));
        }
    }
    Ok(level)
}

#[cfg(unix)]
fn close_inherited_fds_above_stderr(mode: OsSandboxMode) -> Result<(), String> {
    #[cfg(target_os = "linux")]
    {
        // Linux 5.9+ `close_range(3, ~0U, 0)` closes the full FD range in one syscall!
        const SYS_CLOSE_RANGE: libc::c_long = 436;
        let ret = unsafe { libc::syscall(SYS_CLOSE_RANGE, 3usize, u32::MAX as usize, 0usize) };
        if ret == 0 {
            return Ok(());
        }
        match std::fs::read_dir("/proc/self/fd") {
            Ok(rd) => {
                let fds = {
                    let mut fds = Vec::new();
                    for entry in rd {
                        let entry = match entry {
                            Ok(e) => e,
                            Err(e) if mode == OsSandboxMode::Strict => {
                                return Err(format!("failed reading /proc/self/fd entry: {e}"));
                            }
                            Err(_) => continue,
                        };
                        if let Some(fd) =
                            entry.file_name().to_str().and_then(|s| s.parse::<i32>().ok())
                            && fd > 2
                        {
                            fds.push(fd);
                        }
                    }
                    fds
                };
                for fd in fds {
                    unsafe {
                        libc::close(fd);
                    }
                }
                return Ok(());
            }
            Err(e) if mode == OsSandboxMode::Strict => {
                return Err(format!(
                    "close_range failed and /proc/self/fd unavailable in strict mode: {e}"
                ));
            }
            Err(_) => {}
        }
    }
    let _ = mode;
    let max_fd = unsafe {
        let mut rl = libc::rlimit {
            rlim_cur: 4096,
            rlim_max: 4096,
        };
        if libc::getrlimit(libc::RLIMIT_NOFILE, &mut rl) == 0 && rl.rlim_cur > 3 {
            rl.rlim_cur.min(65536) as i32
        } else {
            4096
        }
    };
    for fd in 3..max_fd {
        unsafe {
            libc::close(fd);
        }
    }
    Ok(())
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod linux_x86_64 {
    #[repr(C)]
    #[derive(Copy, Clone)]
    struct SockFilter {
        code: u16,
        jt: u8,
        jf: u8,
        k: u32,
    }

    #[repr(C)]
    struct SockFprog {
        len: u16,
        filter: *const SockFilter,
    }

    const BPF_LD: u16 = 0x00;
    const BPF_W: u16 = 0x00;
    const BPF_ABS: u16 = 0x20;
    const BPF_JMP: u16 = 0x05;
    const BPF_JEQ: u16 = 0x10;
    const BPF_JGE: u16 = 0x30;
    const BPF_JSET: u16 = 0x40;
    const BPF_K: u16 = 0x00;
    const BPF_RET: u16 = 0x06;

    const SECCOMP_SET_MODE_FILTER: libc::c_ulong = 1;
    const SECCOMP_FILTER_FLAG_TSYNC: libc::c_ulong = 1;

    const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
    const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
    const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;

    const AUDIT_ARCH_X86_64: u32 = 0xc000_003e;
    const X32_SYSCALL_BIT: u32 = 0x4000_0000;

    // Offsets into `struct seccomp_data` (x86_64 little-endian):
    const OFF_NR: u32 = 0;
    const OFF_ARCH: u32 = 4;
    const OFF_ARG0_LO: u32 = 16; // `tgid` for tgkill(tgid, tid, sig)
    const OFF_ARG0_HI: u32 = OFF_ARG0_LO + 4;
    const OFF_ARG2_LO: u32 = 16 + 2 * 8; // `prot` for mmap(addr, len, prot, ...) & mprotect(addr, len, prot)
    const OFF_ARG2_HI: u32 = OFF_ARG2_LO + 4;

    const fn bpf_stmt(code: u16, k: u32) -> SockFilter {
        SockFilter {
            code,
            jt: 0,
            jf: 0,
            k,
        }
    }

    const fn bpf_jump(code: u16, k: u32, jt: u8, jf: u8) -> SockFilter {
        SockFilter { code, jt, jf, k }
    }

    /// Build and install the strict Linux x86_64 seccomp-bpf ALLOWLIST with `TSYNC`, asserting
    /// exact `ret == 0` (rejecting both negative errno AND positive failing-TID returns!).
    pub fn install_seccomp_allowlist_tsync() -> Result<(), String> {
        let mut f: Vec<SockFilter> = Vec::with_capacity(128);

        // 1. Verify AUDIT_ARCH_X86_64 (kill mismatched arch!).
        f.push(bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARCH));
        f.push(bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0));
        f.push(bpf_stmt(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS));

        // 2. Load syscall nr and kill any x32 ABI syscall (`nr >= 0x4000_0000`)!
        f.push(bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_NR));
        f.push(bpf_jump(BPF_JMP | BPF_JGE | BPF_K, X32_SYSCALL_BIT, 0, 1));
        f.push(bpf_stmt(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS));

        // 3. Loudly kill explicit exploit-class primitives (`execve`, `ptrace`, `bpf`, `io_uring`,
        //    `personality`, `pkey_mprotect`, `memfd_create`, `shmat`, `shmget`, `userfaultfd`).
        const KILL_NRS: &[libc::c_long] = &[
            libc::SYS_execve,
            libc::SYS_execveat,
            libc::SYS_ptrace,
            libc::SYS_bpf,
            libc::SYS_personality,
            libc::SYS_pkey_mprotect,
            libc::SYS_memfd_create,
            libc::SYS_shmat,
            libc::SYS_shmget,
            libc::SYS_userfaultfd,
            libc::SYS_process_vm_readv,
            libc::SYS_process_vm_writev,
            425, // SYS_io_uring_setup
            426, // SYS_io_uring_enter
            427, // SYS_io_uring_register
        ];
        for &nr in KILL_NRS {
            f.push(bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, nr as u32, 0, 1));
            f.push(bpf_stmt(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS));
        }

        // 4. `clone3` -> ENOSYS (clean glibc fallback, never EPERM!).
        const SYS_CLONE3: u32 = 435;
        f.push(bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, SYS_CLONE3, 0, 1));
        f.push(bpf_stmt(
            BPF_RET | BPF_K,
            SECCOMP_RET_ERRNO | (libc::ENOSYS as u32),
        ));

        // 5. W^X check on `mmap` & `mprotect`: allow ONLY when `(prot & PROT_EXEC) == 0`
        //    and high 32 bits of `prot` are 0!
        for &nr in &[libc::SYS_mmap, libc::SYS_mprotect] {
            // 7 body instructions follow (`idx 1..=7`); if nr != target, skip all 7 (`jf = 7`)!
            f.push(bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, nr as u32, 0, 7));
            f.push(bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG2_HI));
            f.push(bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, 0, 1, 0));
            f.push(bpf_stmt(
                BPF_RET | BPF_K,
                SECCOMP_RET_ERRNO | (libc::EPERM as u32),
            ));
            f.push(bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG2_LO));
            f.push(bpf_jump(
                BPF_JMP | BPF_JSET | BPF_K,
                libc::PROT_EXEC as u32,
                0,
                1,
            ));
            f.push(bpf_stmt(
                BPF_RET | BPF_K,
                SECCOMP_RET_ERRNO | (libc::EPERM as u32),
            ));
            // Reload `nr` if we jumped over or return ALLOW right here!
            // Note: reaching here means `(prot & PROT_EXEC) == 0` -> ALLOW!
            f.push(bpf_stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW));
        }

        // Reload `nr` cleanly before main allowlist!
        f.push(bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_NR));

        // 5b. Pin `SYS_tgkill(tgid, tid, sig)` strictly to this worker's own TGID so a compromised
        //     worker cannot signal any other process on the host!
        let self_tgid = unsafe { libc::getpid() } as u32;
        f.push(bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, libc::SYS_tgkill as u32, 0, 7));
        f.push(bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_HI));
        f.push(bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, 0, 1, 0));
        f.push(bpf_stmt(
            BPF_RET | BPF_K,
            SECCOMP_RET_ERRNO | (libc::EPERM as u32),
        ));
        f.push(bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_LO));
        f.push(bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, self_tgid, 0, 1));
        f.push(bpf_stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW));
        f.push(bpf_stmt(
            BPF_RET | BPF_K,
            SECCOMP_RET_ERRNO | (libc::EPERM as u32),
        ));

        // 6. Strict minimal worker allowlist (stdio, Cage memory mgmt, sync/futex, entropy,
        //    clocks, signals, thread exit). Everything else defaults to EPERM!
        const ALLOW_NRS: &[libc::c_long] = &[
            libc::SYS_read,
            libc::SYS_write,
            libc::SYS_readv,
            libc::SYS_writev,
            libc::SYS_close,
            libc::SYS_fstat,
            libc::SYS_lseek,
            libc::SYS_poll,
            libc::SYS_ppoll,
            libc::SYS_epoll_wait,
            libc::SYS_epoll_pwait,
            libc::SYS_munmap,
            libc::SYS_mremap,
            libc::SYS_madvise,
            libc::SYS_brk,
            libc::SYS_futex,
            libc::SYS_getrandom,
            libc::SYS_clock_gettime,
            libc::SYS_clock_getres,
            libc::SYS_clock_nanosleep,
            libc::SYS_nanosleep,
            libc::SYS_sched_yield,
            libc::SYS_sched_getaffinity,
            libc::SYS_rt_sigaction,
            libc::SYS_rt_sigprocmask,
            libc::SYS_rt_sigreturn,
            libc::SYS_sigaltstack,
            libc::SYS_restart_syscall,
            libc::SYS_rseq,
            libc::SYS_set_robust_list,
            libc::SYS_getpid,
            libc::SYS_gettid,
            libc::SYS_exit,
            libc::SYS_exit_group,
        ];
        for &nr in ALLOW_NRS {
            f.push(bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, nr as u32, 0, 1));
            f.push(bpf_stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW));
        }

        // 7. Default action: EPERM (blocks socket, connect, open, openat, openat2, kill,
        //    prlimit64, setrlimit, ioctl, unshare, setns, fsopen, and future syscalls!).
        f.push(bpf_stmt(
            BPF_RET | BPF_K,
            SECCOMP_RET_ERRNO | (libc::EPERM as u32),
        ));

        let prog = SockFprog {
            len: f.len() as u16,
            filter: f.as_ptr(),
        };
        let ret = unsafe {
            libc::syscall(
                libc::SYS_seccomp,
                SECCOMP_SET_MODE_FILTER,
                SECCOMP_FILTER_FLAG_TSYNC,
                &prog as *const SockFprog,
            )
        };
        // CRITICAL: `TSYNC` returns 0 on success, -1 on error, OR a positive failing TID!
        if ret != 0 {
            return Err(format!(
                "seccomp(SECCOMP_SET_MODE_FILTER, TSYNC) failed: ret={ret}, errno={}",
                std::io::Error::last_os_error()
            ));
        }
        Ok(())
    }
}
