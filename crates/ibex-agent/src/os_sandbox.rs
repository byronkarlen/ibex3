//! Defense-in-depth OS self-sandboxing for `ibex3-agent` (`LLP 0016.005 §2.4`, `LLP 0017.001`).
//!
//! Strict thread-safe 3-stage startup order (zero Rust 2024 `env::remove_var` UB!):
//! - **Stage 1 (single-threaded, BEFORE ANY `thread::spawn`):** close all inherited FDs `>= 3`
//!   (`close_range` / `/proc/self/fd`), scrub inherited environment variables, set `RLIMIT_CORE=0`,
//!   clear `READ_IMPLIES_EXEC`, `PR_SET_DUMPABLE=0`, and `PR_SET_NO_NEW_PRIVS=1`.
//! - **Stage 2 (caller spawns reader/writer threads and blocks on ready barrier).**
//! - **Stage 3 (Linux `x86_64` & `aarch64` post-thread-spawn):** set soft+hard `RLIMIT_NOFILE=0`
//!   and install a label-resolved `SECCOMP_SET_MODE_FILTER` + `SECCOMP_FILTER_FLAG_TSYNC`
//!   (`ret == 0`) **seccomp-bpf ALLOWLIST** blocking x32 ABI (`nr >= 0x4000_0000` on x86_64) and
//!   compat ABIs (via `AUDIT_ARCH` check), `PROT_EXEC` on `mmap`/`mprotect`, `tgkill` outside
//!   `self_tgid`, `personality`, `pkey_mprotect`, `memfd_create`, `shmat`, `execve`, `socket`,
//!   `openat`, `io_uring`, etc.
//!
//! Note: `build_seccomp_filter` is compiled unconditionally on ALL platforms so both `x86_64`
//! and `aarch64` policies are verified on every `cargo test` via the offline cBPF evaluator.
//! Native `aarch64` production strict-mode advertising still requires running
//! `--sandbox-os=strict --selftest` on a native `aarch64` host.
//!
//! @ref LLP 0016.005#24-layered-linux-x86_64-allowlist---sandbox-os-cratesibex-agentsrcos_sandboxrs — layered Linux allowlist --sandbox-os
//! @ref LLP 0017.001#21-label-resolved-cbpf-builder--explicit-per-arch-linux-syscall-tables-os_sandboxrs — label-resolved cBPF builder & x86_64/aarch64 tables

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

/// Target Linux seccomp architecture for pure, platform-independent filter construction.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LinuxSeccompArch {
    X86_64,
    Aarch64,
}

/// Classic BPF instruction (`struct sock_filter`).
#[repr(C)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct SockFilter {
    pub code: u16,
    pub jt: u8,
    pub jf: u8,
    pub k: u32,
}

// Classic BPF opcodes (exact Linux UAPI values).
const BPF_LD: u16 = 0x00;
const BPF_W: u16 = 0x00;
const BPF_ABS: u16 = 0x20;
const BPF_JMP: u16 = 0x05;
const BPF_JEQ: u16 = 0x10;
const BPF_JGE: u16 = 0x30;
const BPF_JSET: u16 = 0x40;
const BPF_K: u16 = 0x00;
const BPF_RET: u16 = 0x06;

// Seccomp return actions (exact Linux UAPI values).
pub const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
pub const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
pub const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;

// Linux errno & protection constants (verified against `libc` on Linux via const asserts below).
pub const LINUX_EPERM: u32 = 1;
pub const LINUX_ENOSYS: u32 = 38;
pub const LINUX_PROT_EXEC: u32 = 4;

// Linux `AUDIT_ARCH_*` constants.
pub const AUDIT_ARCH_X86_64: u32 = 0xc000_003e;
pub const AUDIT_ARCH_AARCH64: u32 = 0xc000_00b7;
pub const X32_SYSCALL_BIT: u32 = 0x4000_0000;

// Offsets into `struct seccomp_data` (little-endian 64-bit Linux: x86_64 & aarch64):
const OFF_NR: u32 = 0;
const OFF_ARCH: u32 = 4;
const OFF_ARG0_LO: u32 = 16; // `tgid` for tgkill(tgid, tid, sig)
const OFF_ARG0_HI: u32 = OFF_ARG0_LO + 4;
const OFF_ARG2_LO: u32 = 16 + 2 * 8; // `prot` for mmap(addr, len, prot, ...) & mprotect(addr, len, prot)
const OFF_ARG2_HI: u32 = OFF_ARG2_LO + 4;

// Explicit Linux x86_64 syscall numbers (`arch/x86/entry/syscalls/syscall_64.tbl`).
mod nr_x86_64 {
    pub const READ: u32 = 0;
    pub const WRITE: u32 = 1;
    pub const CLOSE: u32 = 3;
    pub const FSTAT: u32 = 5;
    pub const POLL: u32 = 7;
    pub const LSEEK: u32 = 8;
    pub const MMAP: u32 = 9;
    pub const MPROTECT: u32 = 10;
    pub const MUNMAP: u32 = 11;
    pub const BRK: u32 = 12;
    pub const RT_SIGACTION: u32 = 13;
    pub const RT_SIGPROCMASK: u32 = 14;
    pub const RT_SIGRETURN: u32 = 15;
    pub const READV: u32 = 19;
    pub const WRITEV: u32 = 20;
    pub const SCHED_YIELD: u32 = 24;
    pub const MREMAP: u32 = 25;
    pub const MADVISE: u32 = 28;
    pub const SHMGET: u32 = 29;
    pub const SHMAT: u32 = 30;
    pub const NANOSLEEP: u32 = 35;
    pub const GETPID: u32 = 39;
    pub const EXECVE: u32 = 59;
    pub const EXIT: u32 = 60;
    pub const PTRACE: u32 = 101;
    pub const SIGALTSTACK: u32 = 131;
    pub const PERSONALITY: u32 = 135;
    pub const GETTID: u32 = 186;
    pub const FUTEX: u32 = 202;
    pub const SCHED_GETAFFINITY: u32 = 204;
    pub const RESTART_SYSCALL: u32 = 219;
    pub const CLOCK_GETTIME: u32 = 228;
    pub const CLOCK_GETRES: u32 = 229;
    pub const CLOCK_NANOSLEEP: u32 = 230;
    pub const EXIT_GROUP: u32 = 231;
    pub const EPOLL_WAIT: u32 = 232;
    pub const TGKILL: u32 = 234;
    pub const PPOLL: u32 = 271;
    pub const SET_ROBUST_LIST: u32 = 273;
    pub const EPOLL_PWAIT: u32 = 281;
    pub const PROCESS_VM_READV: u32 = 310;
    pub const PROCESS_VM_WRITEV: u32 = 311;
    pub const GETRANDOM: u32 = 318;
    pub const MEMFD_CREATE: u32 = 319;
    pub const BPF: u32 = 321;
    pub const EXECVEAT: u32 = 322;
    pub const USERFAULTFD: u32 = 323;
    pub const PKEY_MPROTECT: u32 = 329;
    pub const RSEQ: u32 = 334;
    pub const IO_URING_SETUP: u32 = 425;
    pub const IO_URING_ENTER: u32 = 426;
    pub const IO_URING_REGISTER: u32 = 427;
    pub const CLONE3: u32 = 435;

    pub const KILL: &[u32] = &[
        EXECVE,
        EXECVEAT,
        PTRACE,
        BPF,
        PERSONALITY,
        PKEY_MPROTECT,
        MEMFD_CREATE,
        SHMAT,
        SHMGET,
        USERFAULTFD,
        PROCESS_VM_READV,
        PROCESS_VM_WRITEV,
        IO_URING_SETUP,
        IO_URING_ENTER,
        IO_URING_REGISTER,
    ];

    pub const ALLOW: &[u32] = &[
        READ,
        WRITE,
        READV,
        WRITEV,
        CLOSE,
        FSTAT,
        LSEEK,
        POLL,
        PPOLL,
        EPOLL_WAIT,
        EPOLL_PWAIT,
        MUNMAP,
        MREMAP,
        MADVISE,
        BRK,
        FUTEX,
        GETRANDOM,
        CLOCK_GETTIME,
        CLOCK_GETRES,
        CLOCK_NANOSLEEP,
        NANOSLEEP,
        SCHED_YIELD,
        SCHED_GETAFFINITY,
        RT_SIGACTION,
        RT_SIGPROCMASK,
        RT_SIGRETURN,
        SIGALTSTACK,
        RESTART_SYSCALL,
        RSEQ,
        SET_ROBUST_LIST,
        GETPID,
        GETTID,
        EXIT,
        EXIT_GROUP,
    ];
}

// Explicit Linux aarch64 syscall numbers (`include/uapi/asm-generic/unistd.h`).
mod nr_aarch64 {
    pub const EPOLL_PWAIT: u32 = 22;
    pub const CLOSE: u32 = 57;
    pub const LSEEK: u32 = 62;
    pub const READ: u32 = 63;
    pub const WRITE: u32 = 64;
    pub const READV: u32 = 65;
    pub const WRITEV: u32 = 66;
    pub const PPOLL: u32 = 73;
    pub const FSTAT: u32 = 80;
    pub const PERSONALITY: u32 = 92;
    pub const EXIT: u32 = 93;
    pub const EXIT_GROUP: u32 = 94;
    pub const FUTEX: u32 = 98;
    pub const SET_ROBUST_LIST: u32 = 99;
    pub const NANOSLEEP: u32 = 101;
    pub const CLOCK_GETTIME: u32 = 113;
    pub const CLOCK_GETRES: u32 = 114;
    pub const CLOCK_NANOSLEEP: u32 = 115;
    pub const PTRACE: u32 = 117;
    pub const SCHED_GETAFFINITY: u32 = 123;
    pub const SCHED_YIELD: u32 = 124;
    pub const RESTART_SYSCALL: u32 = 128;
    pub const TGKILL: u32 = 131;
    pub const SIGALTSTACK: u32 = 132;
    pub const RT_SIGACTION: u32 = 134;
    pub const RT_SIGPROCMASK: u32 = 135;
    pub const RT_SIGRETURN: u32 = 139;
    pub const GETPID: u32 = 172;
    pub const GETTID: u32 = 178;
    pub const SHMGET: u32 = 194;
    pub const SHMAT: u32 = 196;
    pub const BRK: u32 = 214;
    pub const MUNMAP: u32 = 215;
    pub const MREMAP: u32 = 216;
    pub const EXECVE: u32 = 221;
    pub const MMAP: u32 = 222;
    pub const MPROTECT: u32 = 226;
    pub const MADVISE: u32 = 233;
    pub const PROCESS_VM_READV: u32 = 270;
    pub const PROCESS_VM_WRITEV: u32 = 271;
    pub const GETRANDOM: u32 = 278;
    pub const MEMFD_CREATE: u32 = 279;
    pub const BPF: u32 = 280;
    pub const EXECVEAT: u32 = 281;
    pub const USERFAULTFD: u32 = 282;
    pub const PKEY_MPROTECT: u32 = 288;
    pub const RSEQ: u32 = 293;
    pub const IO_URING_SETUP: u32 = 425;
    pub const IO_URING_ENTER: u32 = 426;
    pub const IO_URING_REGISTER: u32 = 427;
    pub const CLONE3: u32 = 435;

    pub const KILL: &[u32] = &[
        EXECVE,
        EXECVEAT,
        PTRACE,
        BPF,
        PERSONALITY,
        PKEY_MPROTECT,
        MEMFD_CREATE,
        SHMAT,
        SHMGET,
        USERFAULTFD,
        PROCESS_VM_READV,
        PROCESS_VM_WRITEV,
        IO_URING_SETUP,
        IO_URING_ENTER,
        IO_URING_REGISTER,
    ];

    pub const ALLOW: &[u32] = &[
        READ,
        WRITE,
        READV,
        WRITEV,
        CLOSE,
        FSTAT,
        LSEEK,
        PPOLL,
        EPOLL_PWAIT,
        MUNMAP,
        MREMAP,
        MADVISE,
        BRK,
        FUTEX,
        GETRANDOM,
        CLOCK_GETTIME,
        CLOCK_GETRES,
        CLOCK_NANOSLEEP,
        NANOSLEEP,
        SCHED_YIELD,
        SCHED_GETAFFINITY,
        RT_SIGACTION,
        RT_SIGPROCMASK,
        RT_SIGRETURN,
        SIGALTSTACK,
        RESTART_SYSCALL,
        RSEQ,
        SET_ROBUST_LIST,
        GETPID,
        GETTID,
        EXIT,
        EXIT_GROUP,
    ];
}

// Compile-time pins against `libc::SYS_*` on native Linux targets so a table typo can never build!
#[cfg(target_os = "linux")]
const _: () = {
    assert!(LINUX_EPERM == libc::EPERM as u32);
    assert!(LINUX_ENOSYS == libc::ENOSYS as u32);
    assert!(LINUX_PROT_EXEC == libc::PROT_EXEC as u32);
};

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const _: () = {
    assert!(nr_x86_64::READ == libc::SYS_read as u32);
    assert!(nr_x86_64::WRITE == libc::SYS_write as u32);
    assert!(nr_x86_64::CLOSE == libc::SYS_close as u32);
    assert!(nr_x86_64::FSTAT == libc::SYS_fstat as u32);
    assert!(nr_x86_64::POLL == libc::SYS_poll as u32);
    assert!(nr_x86_64::LSEEK == libc::SYS_lseek as u32);
    assert!(nr_x86_64::MMAP == libc::SYS_mmap as u32);
    assert!(nr_x86_64::MPROTECT == libc::SYS_mprotect as u32);
    assert!(nr_x86_64::MUNMAP == libc::SYS_munmap as u32);
    assert!(nr_x86_64::BRK == libc::SYS_brk as u32);
    assert!(nr_x86_64::RT_SIGACTION == libc::SYS_rt_sigaction as u32);
    assert!(nr_x86_64::RT_SIGPROCMASK == libc::SYS_rt_sigprocmask as u32);
    assert!(nr_x86_64::RT_SIGRETURN == libc::SYS_rt_sigreturn as u32);
    assert!(nr_x86_64::READV == libc::SYS_readv as u32);
    assert!(nr_x86_64::WRITEV == libc::SYS_writev as u32);
    assert!(nr_x86_64::SCHED_YIELD == libc::SYS_sched_yield as u32);
    assert!(nr_x86_64::MREMAP == libc::SYS_mremap as u32);
    assert!(nr_x86_64::MADVISE == libc::SYS_madvise as u32);
    assert!(nr_x86_64::SHMGET == libc::SYS_shmget as u32);
    assert!(nr_x86_64::SHMAT == libc::SYS_shmat as u32);
    assert!(nr_x86_64::NANOSLEEP == libc::SYS_nanosleep as u32);
    assert!(nr_x86_64::GETPID == libc::SYS_getpid as u32);
    assert!(nr_x86_64::EXECVE == libc::SYS_execve as u32);
    assert!(nr_x86_64::EXIT == libc::SYS_exit as u32);
    assert!(nr_x86_64::PTRACE == libc::SYS_ptrace as u32);
    assert!(nr_x86_64::SIGALTSTACK == libc::SYS_sigaltstack as u32);
    assert!(nr_x86_64::PERSONALITY == libc::SYS_personality as u32);
    assert!(nr_x86_64::GETTID == libc::SYS_gettid as u32);
    assert!(nr_x86_64::FUTEX == libc::SYS_futex as u32);
    assert!(nr_x86_64::SCHED_GETAFFINITY == libc::SYS_sched_getaffinity as u32);
    assert!(nr_x86_64::RESTART_SYSCALL == libc::SYS_restart_syscall as u32);
    assert!(nr_x86_64::CLOCK_GETTIME == libc::SYS_clock_gettime as u32);
    assert!(nr_x86_64::CLOCK_GETRES == libc::SYS_clock_getres as u32);
    assert!(nr_x86_64::CLOCK_NANOSLEEP == libc::SYS_clock_nanosleep as u32);
    assert!(nr_x86_64::EXIT_GROUP == libc::SYS_exit_group as u32);
    assert!(nr_x86_64::EPOLL_WAIT == libc::SYS_epoll_wait as u32);
    assert!(nr_x86_64::TGKILL == libc::SYS_tgkill as u32);
    assert!(nr_x86_64::PPOLL == libc::SYS_ppoll as u32);
    assert!(nr_x86_64::SET_ROBUST_LIST == libc::SYS_set_robust_list as u32);
    assert!(nr_x86_64::EPOLL_PWAIT == libc::SYS_epoll_pwait as u32);
    assert!(nr_x86_64::PROCESS_VM_READV == libc::SYS_process_vm_readv as u32);
    assert!(nr_x86_64::PROCESS_VM_WRITEV == libc::SYS_process_vm_writev as u32);
    assert!(nr_x86_64::GETRANDOM == libc::SYS_getrandom as u32);
    assert!(nr_x86_64::MEMFD_CREATE == libc::SYS_memfd_create as u32);
    assert!(nr_x86_64::BPF == libc::SYS_bpf as u32);
    assert!(nr_x86_64::EXECVEAT == libc::SYS_execveat as u32);
    assert!(nr_x86_64::USERFAULTFD == libc::SYS_userfaultfd as u32);
    assert!(nr_x86_64::PKEY_MPROTECT == libc::SYS_pkey_mprotect as u32);
    assert!(nr_x86_64::RSEQ == libc::SYS_rseq as u32);
};

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const _: () = {
    assert!(nr_aarch64::EPOLL_PWAIT == libc::SYS_epoll_pwait as u32);
    assert!(nr_aarch64::CLOSE == libc::SYS_close as u32);
    assert!(nr_aarch64::LSEEK == libc::SYS_lseek as u32);
    assert!(nr_aarch64::READ == libc::SYS_read as u32);
    assert!(nr_aarch64::WRITE == libc::SYS_write as u32);
    assert!(nr_aarch64::READV == libc::SYS_readv as u32);
    assert!(nr_aarch64::WRITEV == libc::SYS_writev as u32);
    assert!(nr_aarch64::PPOLL == libc::SYS_ppoll as u32);
    assert!(nr_aarch64::FSTAT == libc::SYS_fstat as u32);
    assert!(nr_aarch64::PERSONALITY == libc::SYS_personality as u32);
    assert!(nr_aarch64::EXIT == libc::SYS_exit as u32);
    assert!(nr_aarch64::EXIT_GROUP == libc::SYS_exit_group as u32);
    assert!(nr_aarch64::FUTEX == libc::SYS_futex as u32);
    assert!(nr_aarch64::SET_ROBUST_LIST == libc::SYS_set_robust_list as u32);
    assert!(nr_aarch64::NANOSLEEP == libc::SYS_nanosleep as u32);
    assert!(nr_aarch64::CLOCK_GETTIME == libc::SYS_clock_gettime as u32);
    assert!(nr_aarch64::CLOCK_GETRES == libc::SYS_clock_getres as u32);
    assert!(nr_aarch64::CLOCK_NANOSLEEP == libc::SYS_clock_nanosleep as u32);
    assert!(nr_aarch64::PTRACE == libc::SYS_ptrace as u32);
    assert!(nr_aarch64::SCHED_GETAFFINITY == libc::SYS_sched_getaffinity as u32);
    assert!(nr_aarch64::SCHED_YIELD == libc::SYS_sched_yield as u32);
    assert!(nr_aarch64::RESTART_SYSCALL == libc::SYS_restart_syscall as u32);
    assert!(nr_aarch64::TGKILL == libc::SYS_tgkill as u32);
    assert!(nr_aarch64::SIGALTSTACK == libc::SYS_sigaltstack as u32);
    assert!(nr_aarch64::RT_SIGACTION == libc::SYS_rt_sigaction as u32);
    assert!(nr_aarch64::RT_SIGPROCMASK == libc::SYS_rt_sigprocmask as u32);
    assert!(nr_aarch64::RT_SIGRETURN == libc::SYS_rt_sigreturn as u32);
    assert!(nr_aarch64::GETPID == libc::SYS_getpid as u32);
    assert!(nr_aarch64::GETTID == libc::SYS_gettid as u32);
    assert!(nr_aarch64::SHMGET == libc::SYS_shmget as u32);
    assert!(nr_aarch64::SHMAT == libc::SYS_shmat as u32);
    assert!(nr_aarch64::BRK == libc::SYS_brk as u32);
    assert!(nr_aarch64::MUNMAP == libc::SYS_munmap as u32);
    assert!(nr_aarch64::MREMAP == libc::SYS_mremap as u32);
    assert!(nr_aarch64::EXECVE == libc::SYS_execve as u32);
    assert!(nr_aarch64::MMAP == libc::SYS_mmap as u32);
    assert!(nr_aarch64::MPROTECT == libc::SYS_mprotect as u32);
    assert!(nr_aarch64::MADVISE == libc::SYS_madvise as u32);
    assert!(nr_aarch64::PROCESS_VM_READV == libc::SYS_process_vm_readv as u32);
    assert!(nr_aarch64::PROCESS_VM_WRITEV == libc::SYS_process_vm_writev as u32);
    assert!(nr_aarch64::GETRANDOM == libc::SYS_getrandom as u32);
    assert!(nr_aarch64::MEMFD_CREATE == libc::SYS_memfd_create as u32);
    assert!(nr_aarch64::BPF == libc::SYS_bpf as u32);
    assert!(nr_aarch64::EXECVEAT == libc::SYS_execveat as u32);
    assert!(nr_aarch64::USERFAULTFD == libc::SYS_userfaultfd as u32);
    assert!(nr_aarch64::PKEY_MPROTECT == libc::SYS_pkey_mprotect as u32);
    assert!(nr_aarch64::RSEQ == libc::SYS_rseq as u32);
};

#[derive(Copy, Clone)]
struct Label(usize);

#[derive(Copy, Clone)]
enum JumpTarget {
    Next,
    Label(Label),
}

enum BpfInstr {
    Stmt(SockFilter),
    Jump {
        code: u16,
        k: u32,
        jt: JumpTarget,
        jf: JumpTarget,
    },
}

/// Label-resolved forward-only cBPF builder eliminating hand-counted jump offsets.
struct BpfBuilder {
    instrs: Vec<BpfInstr>,
    labels: Vec<Option<usize>>,
}

impl BpfBuilder {
    fn new() -> Self {
        Self {
            instrs: Vec::with_capacity(160),
            labels: Vec::new(),
        }
    }

    fn label(&mut self) -> Label {
        let id = self.labels.len();
        self.labels.push(None);
        Label(id)
    }

    fn bind(&mut self, l: Label) {
        debug_assert!(self.labels[l.0].is_none(), "label bound twice");
        self.labels[l.0] = Some(self.instrs.len());
    }

    fn stmt(&mut self, code: u16, k: u32) {
        self.instrs.push(BpfInstr::Stmt(SockFilter {
            code,
            jt: 0,
            jf: 0,
            k,
        }));
    }

    fn jump_eq_label(&mut self, k: u32, jt: JumpTarget, jf: JumpTarget) {
        self.instrs.push(BpfInstr::Jump {
            code: BPF_JMP | BPF_JEQ | BPF_K,
            k,
            jt,
            jf,
        });
    }

    fn jump_ge_label(&mut self, k: u32, jt: JumpTarget, jf: JumpTarget) {
        self.instrs.push(BpfInstr::Jump {
            code: BPF_JMP | BPF_JGE | BPF_K,
            k,
            jt,
            jf,
        });
    }

    fn jump_set_label(&mut self, k: u32, jt: JumpTarget, jf: JumpTarget) {
        self.instrs.push(BpfInstr::Jump {
            code: BPF_JMP | BPF_JSET | BPF_K,
            k,
            jt,
            jf,
        });
    }

    fn resolve(self) -> Result<Vec<SockFilter>, String> {
        let total = self.instrs.len();
        if total == 0 {
            return Err("empty BPF program".into());
        }
        let mut out = Vec::with_capacity(total);
        for (idx, ins) in self.instrs.into_iter().enumerate() {
            let resolve_target = |t: JumpTarget| -> Result<u8, String> {
                match t {
                    JumpTarget::Next => Ok(0),
                    JumpTarget::Label(l) => {
                        let target = self.labels[l.0]
                            .ok_or_else(|| format!("unbound BPF label {}", l.0))?;
                        if target <= idx {
                            return Err(format!("non-forward BPF jump at {idx} -> {target}"));
                        }
                        let delta = target - (idx + 1);
                        u8::try_from(delta).map_err(|_| {
                            format!("BPF jump delta {delta} at {idx} exceeds u8::MAX")
                        })
                    }
                }
            };
            match ins {
                BpfInstr::Stmt(sf) => out.push(sf),
                BpfInstr::Jump { code, k, jt, jf } => out.push(SockFilter {
                    code,
                    jt: resolve_target(jt)?,
                    jf: resolve_target(jf)?,
                    k,
                }),
            }
        }
        if out.last().map(|s| s.code) != Some(BPF_RET | BPF_K) {
            return Err("BPF program must end with BPF_RET|BPF_K".into());
        }
        Ok(out)
    }
}

/// Build the strict Linux seccomp-bpf ALLOWLIST for `arch`, pinned to `self_tgid`.
///
/// Pure and platform-independent so both `X86_64` and `Aarch64` filters can be built and
/// evaluated on every host during `cargo test`.
pub fn build_seccomp_filter(
    arch: LinuxSeccompArch,
    self_tgid: u32,
) -> Result<Vec<SockFilter>, String> {
    let (audit_arch, kill_x32, kill_nrs, clone3_nr, mmap_nr, mprotect_nr, tgkill_nr, allow_nrs) =
        match arch {
            LinuxSeccompArch::X86_64 => (
                AUDIT_ARCH_X86_64,
                true,
                nr_x86_64::KILL,
                nr_x86_64::CLONE3,
                nr_x86_64::MMAP,
                nr_x86_64::MPROTECT,
                nr_x86_64::TGKILL,
                nr_x86_64::ALLOW,
            ),
            LinuxSeccompArch::Aarch64 => (
                AUDIT_ARCH_AARCH64,
                false,
                nr_aarch64::KILL,
                nr_aarch64::CLONE3,
                nr_aarch64::MMAP,
                nr_aarch64::MPROTECT,
                nr_aarch64::TGKILL,
                nr_aarch64::ALLOW,
            ),
        };

    let mut b = BpfBuilder::new();
    let lbl_kill = b.label();
    let lbl_eperm = b.label();
    let lbl_enosys = b.label();
    let lbl_allow = b.label();

    // 1. Verify AUDIT_ARCH (kills wrong-arch / compat ABI syscalls!).
    b.stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARCH);
    b.jump_eq_label(audit_arch, JumpTarget::Next, JumpTarget::Label(lbl_kill));

    // 2. Load syscall nr; on x86_64 kill any x32 ABI syscall (`nr >= 0x4000_0000`).
    b.stmt(BPF_LD | BPF_W | BPF_ABS, OFF_NR);
    if kill_x32 {
        b.jump_ge_label(
            X32_SYSCALL_BIT,
            JumpTarget::Label(lbl_kill),
            JumpTarget::Next,
        );
    }

    // 3. Loudly kill explicit exploit-class primitives.
    for &nr in kill_nrs {
        b.jump_eq_label(nr, JumpTarget::Label(lbl_kill), JumpTarget::Next);
    }

    // 4. `clone3` -> ENOSYS (clean glibc fallback).
    b.jump_eq_label(clone3_nr, JumpTarget::Label(lbl_enosys), JumpTarget::Next);

    // 5. W^X check on `mmap` & `mprotect`: allow ONLY when `prot_hi == 0 && (prot_lo & PROT_EXEC) == 0`.
    let lbl_wx_check = b.label();
    let lbl_after_wx = b.label();
    b.jump_eq_label(mmap_nr, JumpTarget::Label(lbl_wx_check), JumpTarget::Next);
    b.jump_eq_label(
        mprotect_nr,
        JumpTarget::Label(lbl_wx_check),
        JumpTarget::Label(lbl_after_wx),
    );
    b.bind(lbl_wx_check);
    b.stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG2_HI);
    b.jump_eq_label(0, JumpTarget::Next, JumpTarget::Label(lbl_eperm));
    b.stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG2_LO);
    b.jump_set_label(
        LINUX_PROT_EXEC,
        JumpTarget::Label(lbl_eperm),
        JumpTarget::Label(lbl_allow),
    );
    b.bind(lbl_after_wx);

    // 5b. Pin `tgkill(tgid, tid, sig)` strictly to this worker's own TGID!
    let lbl_after_tgkill = b.label();
    b.jump_eq_label(
        tgkill_nr,
        JumpTarget::Next,
        JumpTarget::Label(lbl_after_tgkill),
    );
    b.stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_HI);
    b.jump_eq_label(0, JumpTarget::Next, JumpTarget::Label(lbl_eperm));
    b.stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_LO);
    b.jump_eq_label(
        self_tgid,
        JumpTarget::Label(lbl_allow),
        JumpTarget::Label(lbl_eperm),
    );
    b.bind(lbl_after_tgkill);

    // 6. Strict minimal worker allowlist (`A` still holds `OFF_NR` because every matching branch
    //    above terminated at `lbl_allow`/`lbl_eperm`/`lbl_enosys`/`lbl_kill`!).
    for &nr in allow_nrs {
        b.jump_eq_label(nr, JumpTarget::Label(lbl_allow), JumpTarget::Next);
    }

    // 7. Default action: EPERM (blocks socket, connect, open, openat, openat2, kill, ioctl, etc.).
    b.bind(lbl_eperm);
    b.stmt(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | LINUX_EPERM);

    b.bind(lbl_enosys);
    b.stmt(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | LINUX_ENOSYS);

    b.bind(lbl_kill);
    b.stmt(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS);

    b.bind(lbl_allow);
    b.stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);

    b.resolve()
}

/// **Stage 1** — MUST be called while the process is **strictly single-threaded** (before
/// spawning stdin reader / stdout writer threads!).
///
/// Closes all inherited FDs `>= 3`, scrubs inherited environment variables safely, disables core
/// dumps (`RLIMIT_CORE=0`), and on Linux clears `READ_IMPLIES_EXEC` + sets `PR_SET_DUMPABLE=0`
/// + `PR_SET_NO_NEW_PRIVS=1`.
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
        unsafe {
            let zero = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            let _ = libc::setrlimit(libc::RLIMIT_CORE, &zero);
        }
        #[cfg(target_os = "linux")]
        unsafe {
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
/// Installs `RLIMIT_NOFILE=0` and the Linux `x86_64`/`aarch64` `seccomp-bpf` allowlist (`TSYNC`).
pub fn apply_stage3_post_threads(mode: OsSandboxMode) -> Result<OsSandboxLevel, String> {
    if mode == OsSandboxMode::Off {
        return Ok(OsSandboxLevel::Off);
    }

    #[cfg(all(
        target_os = "linux",
        target_endian = "little",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    {
        // Pre-warm stdlib HashMap random state & libgcc unwinding TLS before locking down.
        let mut warm = std::collections::HashMap::<u32, u32>::new();
        warm.insert(1, 2);
        drop(warm);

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

        let arch = if cfg!(target_arch = "x86_64") {
            LinuxSeccompArch::X86_64
        } else {
            LinuxSeccompArch::Aarch64
        };
        match linux_install::install_seccomp_allowlist_tsync(arch) {
            Ok(()) => Ok(OsSandboxLevel::LinuxSeccompAllowlist),
            Err(e) if mode == OsSandboxMode::Strict => Err(e),
            Err(_) => Ok(OsSandboxLevel::PosixBasic),
        }
    }

    #[cfg(not(all(
        target_os = "linux",
        target_endian = "little",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )))]
    {
        if mode == OsSandboxMode::Strict {
            Err(
                "--sandbox-os=strict requires Linux x86_64 or aarch64 seccomp-bpf allowlist".into(),
            )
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
/// block `socket()`, `openat()`, `mmap(..., PROT_EXEC)`, and cross-process `tgkill()` with
/// `EPERM`, scrub inherited secret env vars, AND preserve FD-free OS entropy after `RLIMIT_NOFILE=0`!
pub fn run_sandbox_selftest(mode: OsSandboxMode) -> Result<OsSandboxLevel, String> {
    apply_stage1_single_threaded(mode)?;
    let level = apply_stage3_post_threads(mode)?;
    if std::env::var_os("IBEX_TEST_SECRET").is_some() {
        return Err("IBEX_TEST_SECRET was not scrubbed by Stage 1".into());
    }
    // Verify FD-free OS entropy succeeds AFTER `RLIMIT_NOFILE=0` on every Unix platform (`LLP 0017.001 §2.3`).
    let mut entropy = [0u8; 32];
    crate::session::fill_os_random_bytes(&mut entropy)
        .map_err(|e| format!("selftest FAIL: post-sandbox OS entropy failed: {e}"))?;

    #[cfg(all(
        target_os = "linux",
        target_endian = "little",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    if level == OsSandboxLevel::LinuxSeccompAllowlist {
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

        let path = c"/etc/hosts";
        let fd = unsafe {
            libc::syscall(
                libc::SYS_openat,
                libc::AT_FDCWD,
                path.as_ptr(),
                libc::O_RDONLY,
                0,
            )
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

        let self_pid = unsafe { libc::getpid() } as i64;
        let probe_tgid = if self_pid == 1 { 2i64 } else { 1i64 };
        let tg = unsafe { libc::syscall(libc::SYS_tgkill, probe_tgid, probe_tgid, 0i64) };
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

#[cfg(all(
    target_os = "linux",
    target_endian = "little",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod linux_install {
    use super::{LinuxSeccompArch, SockFilter, build_seccomp_filter};

    #[repr(C)]
    struct SockFprog {
        len: u16,
        filter: *const SockFilter,
    }

    const SECCOMP_SET_MODE_FILTER: libc::c_ulong = 1;
    const SECCOMP_FILTER_FLAG_TSYNC: libc::c_ulong = 1;

    pub fn install_seccomp_allowlist_tsync(arch: LinuxSeccompArch) -> Result<(), String> {
        let self_tgid = unsafe { libc::getpid() } as u32;
        let f = build_seccomp_filter(arch, self_tgid)?;
        let len = u16::try_from(f.len())
            .map_err(|_| format!("seccomp BPF program too long ({})", f.len()))?;
        let prog = SockFprog {
            len,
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

#[cfg(test)]
mod tests {
    use super::*;

    /// Pure-Rust representation of Linux `struct seccomp_data` (`LLP 0017.001 §2.2`).
    #[derive(Copy, Clone, Default)]
    struct SeccompData {
        nr: u32,
        arch: u32,
        instruction_pointer: u64,
        args: [u64; 6],
    }

    impl SeccompData {
        fn load_u32(&self, off: u32) -> Result<u32, String> {
            match off {
                0 => Ok(self.nr),
                4 => Ok(self.arch),
                8 => Ok(self.instruction_pointer as u32),
                12 => Ok((self.instruction_pointer >> 32) as u32),
                16..=60 if (off - 16).is_multiple_of(4) => {
                    let idx = ((off - 16) / 8) as usize;
                    let hi = ((off - 16) % 8) == 4;
                    Ok(if hi {
                        (self.args[idx] >> 32) as u32
                    } else {
                        self.args[idx] as u32
                    })
                }
                _ => Err(format!("out-of-bounds seccomp_data offset {off}")),
            }
        }
    }

    /// ~50-line pure-Rust classic BPF verifier & evaluator over our emitted instruction subset.
    ///
    /// @ref LLP 0017.001#22-pure-rust-cbpf-evaluator-unit-test-cfgtest-in-os_sandboxrs — offline cBPF evaluator
    fn eval_cbpf(prog: &[SockFilter], data: &SeccompData) -> Result<u32, String> {
        if prog.is_empty() || prog.len() > 4096 {
            return Err(format!("invalid BPF program length {}", prog.len()));
        }
        // Static structural validation: all jumps strictly forward and in-bounds; ends in RET.
        for (i, ins) in prog.iter().enumerate() {
            match ins.code {
                c if c == (BPF_LD | BPF_W | BPF_ABS) => {
                    if ins.jt != 0 || ins.jf != 0 {
                        return Err(format!("LD at {i} has non-zero jt/jf"));
                    }
                    let _ = data.load_u32(ins.k)?;
                }
                c if c == (BPF_JMP | BPF_JEQ | BPF_K)
                    || c == (BPF_JMP | BPF_JGE | BPF_K)
                    || c == (BPF_JMP | BPF_JSET | BPF_K) =>
                {
                    let t_dst = i + 1 + ins.jt as usize;
                    let f_dst = i + 1 + ins.jf as usize;
                    if t_dst >= prog.len() || f_dst >= prog.len() {
                        return Err(format!("jump out of bounds at {i}: jt={t_dst}, jf={f_dst}"));
                    }
                }
                c if c == (BPF_RET | BPF_K) => {}
                other => return Err(format!("unsupported BPF opcode 0x{other:04x} at {i}")),
            }
        }
        if prog.last().map(|s| s.code) != Some(BPF_RET | BPF_K) {
            return Err("BPF program does not terminate with RET".into());
        }

        let mut pc = 0usize;
        let mut a = 0u32;
        for _ in 0..=prog.len() {
            let ins = prog[pc];
            match ins.code {
                c if c == (BPF_LD | BPF_W | BPF_ABS) => {
                    a = data.load_u32(ins.k)?;
                    pc += 1;
                }
                c if c == (BPF_JMP | BPF_JEQ | BPF_K) => {
                    pc += 1 + if a == ins.k { ins.jt } else { ins.jf } as usize;
                }
                c if c == (BPF_JMP | BPF_JGE | BPF_K) => {
                    pc += 1 + if a >= ins.k { ins.jt } else { ins.jf } as usize;
                }
                c if c == (BPF_JMP | BPF_JSET | BPF_K) => {
                    pc += 1 + if (a & ins.k) != 0 { ins.jt } else { ins.jf } as usize;
                }
                c if c == (BPF_RET | BPF_K) => return Ok(ins.k),
                _ => unreachable!(),
            }
        }
        Err("BPF execution exceeded acyclic step bound".into())
    }

    struct ArchPolicySpec<'a> {
        arch: LinuxSeccompArch,
        audit_arch: u32,
        wrong_arch: u32,
        kill_nrs: &'a [u32],
        allow_nrs: &'a [u32],
        clone3_nr: u32,
        mmap_nr: u32,
        mprotect_nr: u32,
        tgkill_nr: u32,
        denied_unlisted: &'a [u32],
    }

    fn verify_arch_policy(spec: &ArchPolicySpec<'_>) {
        let ArchPolicySpec {
            arch,
            audit_arch,
            wrong_arch,
            kill_nrs,
            allow_nrs,
            clone3_nr,
            mmap_nr,
            mprotect_nr,
            tgkill_nr,
            denied_unlisted,
        } = *spec;
        let self_tgid = 42_424u32;
        let prog = build_seccomp_filter(arch, self_tgid).expect("filter builds cleanly");
        let eperm = SECCOMP_RET_ERRNO | LINUX_EPERM;
        let enosys = SECCOMP_RET_ERRNO | LINUX_ENOSYS;

        // 1. Wrong arch -> KILL
        let d = SeccompData {
            nr: allow_nrs[0],
            arch: wrong_arch,
            ..Default::default()
        };
        assert_eq!(eval_cbpf(&prog, &d).unwrap(), SECCOMP_RET_KILL_PROCESS);

        // 2. x32 ABI check on x86_64 -> KILL
        if arch == LinuxSeccompArch::X86_64 {
            let d = SeccompData {
                nr: X32_SYSCALL_BIT | nr_x86_64::READ,
                arch: audit_arch,
                ..Default::default()
            };
            assert_eq!(eval_cbpf(&prog, &d).unwrap(), SECCOMP_RET_KILL_PROCESS);
        }

        // 3. Every exploit-list syscall -> KILL
        for &nr in kill_nrs {
            let d = SeccompData {
                nr,
                arch: audit_arch,
                ..Default::default()
            };
            assert_eq!(
                eval_cbpf(&prog, &d).unwrap(),
                SECCOMP_RET_KILL_PROCESS,
                "expected KILL for {arch:?} nr={nr}"
            );
        }

        // 4. clone3 -> ENOSYS
        let d = SeccompData {
            nr: clone3_nr,
            arch: audit_arch,
            ..Default::default()
        };
        assert_eq!(eval_cbpf(&prog, &d).unwrap(), enosys);

        // 5. W^X on mmap & mprotect
        for &nr in &[mmap_nr, mprotect_nr] {
            // PROT_READ | PROT_WRITE -> ALLOW
            let ok = SeccompData {
                nr,
                arch: audit_arch,
                args: [0, 4096, 0x3, 0, 0, 0],
                ..Default::default()
            };
            assert_eq!(eval_cbpf(&prog, &ok).unwrap(), SECCOMP_RET_ALLOW);

            // PROT_READ | PROT_EXEC -> EPERM
            let exec = SeccompData {
                nr,
                arch: audit_arch,
                args: [0, 4096, (0x1 | LINUX_PROT_EXEC) as u64, 0, 0, 0],
                ..Default::default()
            };
            assert_eq!(eval_cbpf(&prog, &exec).unwrap(), eperm);

            // Non-zero high 32 bits of prot -> EPERM
            let hi = SeccompData {
                nr,
                arch: audit_arch,
                args: [0, 4096, (1u64 << 32) | 0x3, 0, 0, 0],
                ..Default::default()
            };
            assert_eq!(eval_cbpf(&prog, &hi).unwrap(), eperm);
        }

        // 6. tgkill pinned to self_tgid
        let tg_ok = SeccompData {
            nr: tgkill_nr,
            arch: audit_arch,
            args: [self_tgid as u64, self_tgid as u64, 6, 0, 0, 0],
            ..Default::default()
        };
        assert_eq!(eval_cbpf(&prog, &tg_ok).unwrap(), SECCOMP_RET_ALLOW);

        let tg_foreign = SeccompData {
            nr: tgkill_nr,
            arch: audit_arch,
            args: [1, 1, 9, 0, 0, 0],
            ..Default::default()
        };
        assert_eq!(eval_cbpf(&prog, &tg_foreign).unwrap(), eperm);

        let tg_hi = SeccompData {
            nr: tgkill_nr,
            arch: audit_arch,
            args: [(1u64 << 32) | (self_tgid as u64), self_tgid as u64, 6, 0, 0, 0],
            ..Default::default()
        };
        assert_eq!(eval_cbpf(&prog, &tg_hi).unwrap(), eperm);

        // 7. Every allowlisted syscall -> ALLOW
        for &nr in allow_nrs {
            let d = SeccompData {
                nr,
                arch: audit_arch,
                ..Default::default()
            };
            assert_eq!(
                eval_cbpf(&prog, &d).unwrap(),
                SECCOMP_RET_ALLOW,
                "expected ALLOW for {arch:?} nr={nr}"
            );
        }

        // 8. Unlisted syscalls -> EPERM
        for &nr in denied_unlisted {
            let d = SeccompData {
                nr,
                arch: audit_arch,
                ..Default::default()
            };
            assert_eq!(
                eval_cbpf(&prog, &d).unwrap(),
                eperm,
                "expected EPERM for {arch:?} nr={nr}"
            );
        }
    }

    #[test]
    fn cbpf_evaluator_verifies_x86_64_policy_matrix() {
        // x86_64 denied: socket=41, connect=42, open=2, openat=257, openat2=437, kill=62, ioctl=16, setrlimit=160
        verify_arch_policy(&ArchPolicySpec {
            arch: LinuxSeccompArch::X86_64,
            audit_arch: AUDIT_ARCH_X86_64,
            wrong_arch: AUDIT_ARCH_AARCH64,
            kill_nrs: nr_x86_64::KILL,
            allow_nrs: nr_x86_64::ALLOW,
            clone3_nr: nr_x86_64::CLONE3,
            mmap_nr: nr_x86_64::MMAP,
            mprotect_nr: nr_x86_64::MPROTECT,
            tgkill_nr: nr_x86_64::TGKILL,
            denied_unlisted: &[41, 42, 2, 257, 437, 62, 16, 160],
        });
    }

    #[test]
    fn cbpf_evaluator_verifies_aarch64_policy_matrix() {
        // aarch64 denied: socket=198, connect=203, openat=56, openat2=437, kill=129, ioctl=29, prlimit64=261
        // wrong arch = AUDIT_ARCH_ARM (0x4000_0028, AArch32 compat!)
        verify_arch_policy(&ArchPolicySpec {
            arch: LinuxSeccompArch::Aarch64,
            audit_arch: AUDIT_ARCH_AARCH64,
            wrong_arch: 0x4000_0028,
            kill_nrs: nr_aarch64::KILL,
            allow_nrs: nr_aarch64::ALLOW,
            clone3_nr: nr_aarch64::CLONE3,
            mmap_nr: nr_aarch64::MMAP,
            mprotect_nr: nr_aarch64::MPROTECT,
            tgkill_nr: nr_aarch64::TGKILL,
            denied_unlisted: &[198, 203, 56, 437, 129, 29, 261],
        });
    }
}
