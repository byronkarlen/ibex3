//! Process, stdio, TTY, OS info, and sync/async `child_process` host ops (`LLP 0019`).

use super::event_loop::{ChildControl, HostEvent};
use super::{
    CLI_ARGV, EMBEDDED_CONFIG, EVENT_LOOP, EXPLICIT_EXIT, START_INSTANT, alloc_str_array,
    alloc_str_val, alloc_u8_array, extract_bytes, set_prop, throw_errno, throw_io,
};
use ibex_value::Value;
use ibex_vm::Vm;
use ibex_vm::coerce::to_string_val;
use ibex_vm::object::{alloc_object_with_proto, get_prop_by_atom};
use std::env;
use std::io::{self, IsTerminal, Read, Write};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;

pub const OP_GET_ARGV: u16 = 1;
pub const OP_GET_ENV_PAIRS: u16 = 2;
pub const OP_CWD: u16 = 3;
pub const OP_CHDIR: u16 = 4;
pub const OP_EXIT: u16 = 5;
pub const OP_STDOUT_WRITE: u16 = 6;
pub const OP_STDERR_WRITE: u16 = 7;
pub const OP_IS_TTY: u16 = 8;
pub const OP_READ_STDIN_ALL: u16 = 9;
pub const OP_OS_INFO: u16 = 22;
pub const OP_HR_TIME_NS: u16 = 23;
pub const OP_SPAWN_SYNC: u16 = 24;
pub const OP_PID: u16 = 29;
pub const OP_TTY_SIZE: u16 = 30;
pub const OP_TIMER_SCHEDULE: u16 = 31;
pub const OP_TIMER_CANCEL: u16 = 32;
pub const OP_TIMER_SET_REF: u16 = 33;
pub const OP_STDIN_START: u16 = 34;
pub const OP_STDIN_SET_REF: u16 = 35;
pub const OP_SPAWN_ASYNC: u16 = 36;
pub const OP_CHILD_STDIN_WRITE: u16 = 37;
pub const OP_CHILD_STDIN_END: u16 = 38;
pub const OP_CHILD_KILL: u16 = 39;
pub const OP_SIGNAL_WATCH: u16 = 45;
pub const OP_STDIN_SET_RAW_MODE: u16 = 46;
pub const OP_TUI_INVALIDATE: u16 = 48;

#[cfg(unix)]
static SAVED_TERMIOS: Mutex<Option<libc::termios>> = Mutex::new(None);

/// Restore stdin TTY attributes on exit if raw mode was enabled.
pub fn restore_tty_on_exit() {
    #[cfg(unix)]
    {
        if let Some(orig) = SAVED_TERMIOS.lock().unwrap().take() {
            unsafe {
                libc::tcsetattr(libc::STDIN_FILENO, libc::TCSANOW, &orig);
            }
        }
    }
}

fn read_js_string_array(vm: &mut Vm, val: Value) -> Result<Vec<String>, Value> {
    const MAX_JS_STR_ARRAY: usize = 65_536;
    let mut out = Vec::new();
    if !val.is_object() {
        return Ok(out);
    }
    let a_len = vm.roots.atoms.intern("length");
    let raw_len = get_prop_by_atom(vm, val, a_len).as_f64().unwrap_or(0.0);
    if !raw_len.is_finite() || raw_len < 0.0 || raw_len > MAX_JS_STR_ARRAY as f64 {
        return Err(throw_io(vm, "string array length out of range (0..=65536)"));
    }
    let len = raw_len as usize;
    let r = vm.push_root(val);
    for idx in 0..len {
        let k = vm.roots.atoms.intern(&idx.to_string());
        let elem = get_prop_by_atom(vm, vm.root_at(r), k);
        let s = to_string_val(vm, elem).inspect_err(|_| vm.pop_roots(r))?;
        out.push(s);
    }
    vm.pop_roots(r);
    Ok(out)
}

pub fn dispatch_proc(vm: &mut Vm, args: &[Value], op: u16) -> Result<Value, Value> {
    match op {
        OP_GET_ARGV => {
            let argv = CLI_ARGV.with(|c| c.borrow().clone());
            alloc_str_array(vm, &argv)
        }
        OP_GET_ENV_PAIRS => {
            let mut pairs = Vec::new();
            for (k, v) in env::vars() {
                pairs.push(k);
                pairs.push(v);
            }
            alloc_str_array(vm, &pairs)
        }
        OP_CWD => {
            let cwd = env::current_dir().map_err(|e| throw_errno(vm, &e, "uv_cwd", None))?;
            alloc_str_val(vm, &cwd.to_string_lossy())
        }
        OP_CHDIR => {
            let dir = to_string_val(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            env::set_current_dir(&dir)
                .map_err(|e| throw_errno(vm, &e, "chdir", Some(&dir)))?;
            Ok(Value::UNDEFINED)
        }
        OP_EXIT => {
            let code = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0) as i32;
            EXPLICIT_EXIT.with(|c| *c.borrow_mut() = Some(code));
            let embedded_exit = EMBEDDED_CONFIG.with(|c| {
                c.borrow()
                    .as_ref()
                    .map(|cfg| cfg.on_exit.clone())
            });
            if let Some(hook_opt) = embedded_exit {
                if let Some(hook) = hook_opt {
                    hook(code);
                }
                return Err(throw_io(vm, "__ibex_embedded_exit"));
            }
            restore_tty_on_exit();
            let _ = io::stdout().flush();
            let _ = io::stderr().flush();
            std::process::exit(code);
        }
        OP_STDOUT_WRITE => {
            let bytes = extract_bytes(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            let sink = EMBEDDED_CONFIG.with(|c| {
                c.borrow()
                    .as_ref()
                    .and_then(|cfg| cfg.output_sink.clone())
            });
            if let Some(sink) = sink {
                sink(false, &bytes);
                return Ok(Value::TRUE);
            }
            let mut out = io::stdout().lock();
            match out.write_all(&bytes).and_then(|()| out.flush()) {
                Ok(()) => Ok(Value::TRUE),
                Err(e) if e.kind() == io::ErrorKind::BrokenPipe => std::process::exit(0),
                Err(e) => Err(throw_errno(vm, &e, "write", None)),
            }
        }
        OP_STDERR_WRITE => {
            let bytes = extract_bytes(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            let sink = EMBEDDED_CONFIG.with(|c| {
                c.borrow()
                    .as_ref()
                    .and_then(|cfg| cfg.output_sink.clone())
            });
            if let Some(sink) = sink {
                sink(true, &bytes);
                return Ok(Value::TRUE);
            }
            let mut err = io::stderr().lock();
            let _ = err.write_all(&bytes).and_then(|()| err.flush());
            Ok(Value::TRUE)
        }
        OP_IS_TTY => {
            let fd = args.first().and_then(|v| v.as_f64()).unwrap_or(-1.0) as i32;
            let tty = match fd {
                0 => io::stdin().is_terminal(),
                1 => io::stdout().is_terminal(),
                2 => io::stderr().is_terminal(),
                _ => false,
            };
            Ok(Value::from_bool(tty))
        }
        OP_TTY_SIZE => {
            #[allow(unused_mut)]
            let (mut cols, mut rows) = (80u16, 24u16);
            #[cfg(unix)]
            unsafe {
                let mut ws: libc::winsize = std::mem::zeroed();
                if libc::ioctl(libc::STDOUT_FILENO, libc::TIOCGWINSZ, &mut ws) == 0
                    && ws.ws_col > 0
                    && ws.ws_row > 0
                {
                    cols = ws.ws_col;
                    rows = ws.ws_row;
                }
            }
            let obj = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, 2)
                .map_err(|_| throw_io(vm, "OOM"))?;
            let r_o = vm.push_root(Value::from_object(obj));
            let set_res = (|| -> Result<(), Value> {
                set_prop(vm, r_o, "columns", Value::from_f64(cols as f64))?;
                set_prop(vm, r_o, "rows", Value::from_f64(rows as f64))
            })();
            let out = vm.root_at(r_o);
            vm.pop_roots(r_o);
            set_res?;
            Ok(out)
        }
        OP_READ_STDIN_ALL => {
            let allow = EMBEDDED_CONFIG.with(|c| {
                c.borrow().as_ref().is_none_or(|cfg| cfg.allow_stdin)
            });
            if !allow {
                return alloc_u8_array(vm, Vec::new());
            }
            let mut buf = Vec::new();
            io::stdin()
                .read_to_end(&mut buf)
                .map_err(|e| throw_errno(vm, &e, "read", None))?;
            alloc_u8_array(vm, buf)
        }
        OP_PID => Ok(Value::from_f64(std::process::id() as f64)),
        OP_OS_INFO => {
            let platform = match env::consts::OS {
                "macos" => "darwin",
                "windows" => "win32",
                other => other,
            };
            let arch = match env::consts::ARCH {
                "aarch64" => "arm64",
                "x86_64" => "x64",
                other => other,
            };
            let homedir = env::var("HOME")
                .or_else(|_| env::var("USERPROFILE"))
                .unwrap_or_else(|_| "/".to_string());
            let tmpdir = env::temp_dir().to_string_lossy().into_owned();
            let eol = if cfg!(windows) { "\r\n" } else { "\n" };
            let obj = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, 6)
                .map_err(|_| throw_io(vm, "OOM"))?;
            let r_o = vm.push_root(Value::from_object(obj));
            let set_res = (|| -> Result<(), Value> {
                let s_plat = alloc_str_val(vm, platform)?;
                set_prop(vm, r_o, "platform", s_plat)?;
                let s_arch = alloc_str_val(vm, arch)?;
                set_prop(vm, r_o, "arch", s_arch)?;
                let s_home = alloc_str_val(vm, &homedir)?;
                set_prop(vm, r_o, "homedir", s_home)?;
                let s_tmp = alloc_str_val(vm, &tmpdir)?;
                set_prop(vm, r_o, "tmpdir", s_tmp)?;
                let s_eol = alloc_str_val(vm, eol)?;
                set_prop(vm, r_o, "eol", s_eol)?;
                let s_host = alloc_str_val(vm, "localhost")?;
                set_prop(vm, r_o, "hostname", s_host)
            })();
            let out = vm.root_at(r_o);
            vm.pop_roots(r_o);
            set_res?;
            Ok(out)
        }
        OP_HR_TIME_NS => {
            let ns = START_INSTANT.with(|c| {
                c.borrow()
                    .map(|t| t.elapsed().as_nanos() as f64)
                    .unwrap_or(0.0)
            });
            Ok(Value::from_f64(ns))
        }
        OP_TIMER_SCHEDULE => {
            let ms = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0).max(0.0) as u64;
            let repeat = args.get(1).and_then(|v| v.as_bool()).unwrap_or(false);
            let id = EVENT_LOOP.with(|el| el.borrow_mut().schedule_timer(ms, repeat));
            Ok(Value::from_f64(id as f64))
        }
        OP_TIMER_CANCEL => {
            let id = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0) as u64;
            EVENT_LOOP.with(|el| el.borrow_mut().cancel_timer(id));
            Ok(Value::UNDEFINED)
        }
        OP_TIMER_SET_REF => {
            let id = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0) as u64;
            let refed = args.get(1).and_then(|v| v.as_bool()).unwrap_or(true);
            EVENT_LOOP.with(|el| el.borrow_mut().set_timer_ref(id, refed));
            Ok(Value::UNDEFINED)
        }
        OP_STDIN_START => {
            let allow = EMBEDDED_CONFIG.with(|c| {
                c.borrow().as_ref().is_none_or(|cfg| cfg.allow_stdin)
            });
            if allow {
                EVENT_LOOP.with(|el| el.borrow_mut().start_stdin());
            }
            Ok(Value::UNDEFINED)
        }
        OP_STDIN_SET_REF => {
            let refed = args.first().and_then(|v| v.as_bool()).unwrap_or(true);
            EVENT_LOOP.with(|el| el.borrow_mut().set_stdin_ref(refed));
            Ok(Value::UNDEFINED)
        }
        OP_SPAWN_SYNC => {
            let cmd = to_string_val(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            let cmd_args = read_js_string_array(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
            let cwd = args
                .get(2)
                .copied()
                .map(|v| to_string_val(vm, v))
                .transpose()?
                .unwrap_or_default();
            let inherit = args.get(3).and_then(|v| v.as_bool()).unwrap_or(false);
            let input_bytes = match args.get(4).copied() {
                Some(v) if !v.is_null() && !v.is_undefined() => Some(extract_bytes(vm, v)?),
                _ => None,
            };
            let env_pairs = match args.get(5).copied() {
                Some(v) if v.is_object() => Some(read_js_string_array(vm, v)?),
                _ => None,
            };

            let mut command = Command::new(&cmd);
            command.args(&cmd_args);
            if !cwd.is_empty() {
                command.current_dir(&cwd);
            }
            if let Some(pairs) = env_pairs {
                command.env_clear();
                for pair in pairs.chunks(2) {
                    if pair.len() == 2 {
                        command.env(&pair[0], &pair[1]);
                    }
                }
            }
            if inherit {
                command
                    .stdin(Stdio::inherit())
                    .stdout(Stdio::inherit())
                    .stderr(Stdio::inherit());
            } else {
                command.stdout(Stdio::piped()).stderr(Stdio::piped());
                if input_bytes.is_some() {
                    command.stdin(Stdio::piped());
                } else {
                    command.stdin(Stdio::null());
                }
            }

            let obj = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, 5)
                .map_err(|_| throw_io(vm, "OOM"))?;
            let r_o = vm.push_root(Value::from_object(obj));
            let fill_res = (|| -> Result<(), Value> {
                match command.spawn() {
                    Ok(mut child) => {
                        let pid = child.id();
                        let stdout_h = child.stdout.take().map(|mut r| {
                            thread::spawn(move || {
                                let mut buf = Vec::new();
                                r.read_to_end(&mut buf).map(|_| buf)
                            })
                        });
                        let stderr_h = child.stderr.take().map(|mut r| {
                            thread::spawn(move || {
                                let mut buf = Vec::new();
                                r.read_to_end(&mut buf).map(|_| buf)
                            })
                        });
                        let mut io_err: Option<io::Error> = None;
                        if let Some(inp) = input_bytes
                            && let Some(mut stdin) = child.stdin.take()
                        {
                            if let Err(e) = stdin.write_all(&inp)
                                && e.kind() != io::ErrorKind::BrokenPipe
                            {
                                io_err = Some(e);
                            }
                            // Close stdin EOF explicitly before joining readers / waiting.
                            drop(stdin);
                        }
                        let out_bytes = match stdout_h {
                            Some(h) => match h
                                .join()
                                .unwrap_or_else(|_| Err(io::Error::other("stdout reader panicked")))
                            {
                                Ok(b) => b,
                                Err(e) => {
                                    if io_err.is_none() {
                                        io_err = Some(e);
                                    }
                                    Vec::new()
                                }
                            },
                            None => Vec::new(),
                        };
                        let err_bytes = match stderr_h {
                            Some(h) => match h
                                .join()
                                .unwrap_or_else(|_| Err(io::Error::other("stderr reader panicked")))
                            {
                                Ok(b) => b,
                                Err(e) => {
                                    if io_err.is_none() {
                                        io_err = Some(e);
                                    }
                                    Vec::new()
                                }
                            },
                            None => Vec::new(),
                        };
                        match child.wait() {
                            Ok(st) => {
                                let status = if io_err.is_some() {
                                    -1
                                } else {
                                    st.code().unwrap_or(-1)
                                };
                                let v_out = alloc_u8_array(vm, out_bytes)?;
                                set_prop(vm, r_o, "stdout", v_out)?;
                                let v_err = alloc_u8_array(vm, err_bytes)?;
                                set_prop(vm, r_o, "stderr", v_err)?;
                                set_prop(vm, r_o, "pid", Value::from_f64(pid as f64))?;
                                set_prop(vm, r_o, "status", Value::from_f64(status as f64))?;
                                let v_msg = match io_err {
                                    Some(e) => alloc_str_val(vm, &format!("io {cmd}: {e}"))?,
                                    None => Value::UNDEFINED,
                                };
                                set_prop(vm, r_o, "error", v_msg)
                            }
                            Err(e) => {
                                let v_out = alloc_u8_array(vm, out_bytes)?;
                                set_prop(vm, r_o, "stdout", v_out)?;
                                let v_err = alloc_u8_array(vm, err_bytes)?;
                                set_prop(vm, r_o, "stderr", v_err)?;
                                set_prop(vm, r_o, "pid", Value::from_f64(pid as f64))?;
                                set_prop(vm, r_o, "status", Value::from_f64(-1.0))?;
                                let v_msg = alloc_str_val(vm, &format!("wait {cmd}: {e}"))?;
                                set_prop(vm, r_o, "error", v_msg)
                            }
                        }
                    }
                    Err(e) => {
                        let v_out = alloc_u8_array(vm, Vec::new())?;
                        set_prop(vm, r_o, "stdout", v_out)?;
                        let v_err = alloc_u8_array(vm, Vec::new())?;
                        set_prop(vm, r_o, "stderr", v_err)?;
                        set_prop(vm, r_o, "status", Value::from_f64(-1.0))?;
                        let v_msg = alloc_str_val(vm, &format!("spawn {cmd}: {e}"))?;
                        set_prop(vm, r_o, "error", v_msg)
                    }
                }
            })();
            let out = vm.root_at(r_o);
            vm.pop_roots(r_o);
            fill_res?;
            Ok(out)
        }
        OP_SPAWN_ASYNC => {
            let cmd = to_string_val(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            let cmd_args = read_js_string_array(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
            let cwd = args
                .get(2)
                .copied()
                .map(|v| to_string_val(vm, v))
                .transpose()?
                .unwrap_or_default();
            let inherit = args.get(3).and_then(|v| v.as_bool()).unwrap_or(false);
            let env_pairs = match args.get(4).copied() {
                Some(v) if v.is_object() => Some(read_js_string_array(vm, v)?),
                _ => None,
            };

            let mut command = Command::new(&cmd);
            command.args(&cmd_args);
            if !cwd.is_empty() {
                command.current_dir(&cwd);
            }
            if let Some(pairs) = env_pairs {
                command.env_clear();
                for pair in pairs.chunks(2) {
                    if pair.len() == 2 {
                        command.env(&pair[0], &pair[1]);
                    }
                }
            }
            if inherit {
                command
                    .stdin(Stdio::inherit())
                    .stdout(Stdio::inherit())
                    .stderr(Stdio::inherit());
            } else {
                command
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped());
            }

            let (id, tx) = EVENT_LOOP.with(|el| {
                let mut el = el.borrow_mut();
                (el.alloc_child_id(), el.sender())
            });

            let pid = match command.spawn() {
                Ok(mut child) => {
                    let pid = child.id();
                    let stdin = child.stdin.take();
                    let stdout = child.stdout.take();
                    let stderr = child.stderr.take();
                    #[cfg(unix)]
                    let reaped = Arc::new(Mutex::new(false));
                    #[cfg(not(unix))]
                    let child_arc = Arc::new(Mutex::new(Some(child)));
                    EVENT_LOOP.with(|el| {
                        el.borrow_mut().children.insert(
                            id,
                            ChildControl {
                                stdin,
                                #[cfg(unix)]
                                pid,
                                #[cfg(unix)]
                                reaped: reaped.clone(),
                                #[cfg(not(unix))]
                                child: child_arc.clone(),
                            },
                        );
                    });

                    // Drain stdout and stderr concurrently, then wait for child exit.
                    let t_out = stdout.map(|mut r| {
                        let tx = tx.clone();
                        thread::spawn(move || {
                            let mut buf = [0u8; 4096];
                            while let Ok(n) = r.read(&mut buf) {
                                if n == 0 {
                                    break;
                                }
                                if tx.send(HostEvent::ChildStdout(id, buf[..n].to_vec())).is_err() {
                                    break;
                                }
                            }
                        })
                    });
                    let t_err = stderr.map(|mut r| {
                        let tx = tx.clone();
                        thread::spawn(move || {
                            let mut buf = [0u8; 4096];
                            while let Ok(n) = r.read(&mut buf) {
                                if n == 0 {
                                    break;
                                }
                                if tx.send(HostEvent::ChildStderr(id, buf[..n].to_vec())).is_err() {
                                    break;
                                }
                            }
                        })
                    });
                    thread::spawn(move || {
                        if let Some(h) = t_out {
                            let _ = h.join();
                        }
                        if let Some(h) = t_err {
                            let _ = h.join();
                        }
                        #[cfg(unix)]
                        let code = {
                            // Wait WITHOUT reaping (`WNOWAIT`) and WITHOUT holding any lock so
                            // `OP_CHILD_KILL` can signal immediately while PID reuse stays blocked.
                            loop {
                                let mut si: libc::siginfo_t = unsafe { std::mem::zeroed() };
                                let rc = unsafe {
                                    libc::waitid(
                                        libc::P_PID,
                                        pid as libc::id_t,
                                        &mut si,
                                        libc::WEXITED | libc::WNOWAIT,
                                    )
                                };
                                if rc == 0 {
                                    break;
                                }
                                if io::Error::last_os_error().kind()
                                    != io::ErrorKind::Interrupted
                                {
                                    break;
                                }
                            }
                            let mut guard = reaped.lock().unwrap();
                            *guard = true;
                            child.wait().ok().and_then(|s| s.code()).unwrap_or(-1)
                        };
                        #[cfg(not(unix))]
                        let code = child_arc
                            .lock()
                            .unwrap()
                            .as_mut()
                            .and_then(|c| c.wait().ok())
                            .and_then(|s| s.code())
                            .unwrap_or(-1);
                        let _ = tx.send(HostEvent::ChildExit(id, code));
                    });
                    pid
                }
                Err(e) => {
                    let _ = tx.send(HostEvent::ChildError(id, format!("spawn {cmd}: {e}")));
                    0
                }
            };

            let obj = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, 2)
                .map_err(|_| throw_io(vm, "OOM"))?;
            let r_o = vm.push_root(Value::from_object(obj));
            let set_res = (|| -> Result<(), Value> {
                set_prop(vm, r_o, "id", Value::from_f64(id as f64))?;
                set_prop(vm, r_o, "pid", Value::from_f64(pid as f64))
            })();
            let out = vm.root_at(r_o);
            vm.pop_roots(r_o);
            set_res?;
            Ok(out)
        }
        OP_CHILD_STDIN_WRITE => {
            let id = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0) as u64;
            let bytes = extract_bytes(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
            EVENT_LOOP.with(|el| {
                if let Some(ctrl) = el.borrow_mut().children.get_mut(&id)
                    && let Some(ref mut stdin) = ctrl.stdin
                {
                    let _ = stdin.write_all(&bytes);
                    let _ = stdin.flush();
                }
            });
            Ok(Value::TRUE)
        }
        OP_CHILD_STDIN_END => {
            let id = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0) as u64;
            EVENT_LOOP.with(|el| {
                if let Some(ctrl) = el.borrow_mut().children.get_mut(&id) {
                    ctrl.stdin = None;
                }
            });
            Ok(Value::UNDEFINED)
        }
        OP_CHILD_KILL => {
            let id = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0) as u64;
            let killed = EVENT_LOOP.with(|el| {
                if let Some(ctrl) = el.borrow().children.get(&id) {
                    #[cfg(unix)]
                    {
                        let guard = ctrl.reaped.lock().unwrap();
                        if !*guard {
                            return unsafe { libc::kill(ctrl.pid as libc::pid_t, libc::SIGKILL) }
                                == 0;
                        }
                    }
                    #[cfg(not(unix))]
                    {
                        if let Some(ref mut ch) = *ctrl.child.lock().unwrap() {
                            return ch.kill().is_ok();
                        }
                    }
                }
                false
            });
            Ok(Value::from_bool(killed))
        }
        OP_SIGNAL_WATCH => {
            let allow = EMBEDDED_CONFIG.with(|c| {
                c.borrow()
                    .as_ref()
                    .is_none_or(|cfg| cfg.install_signal_bridge)
            });
            if allow {
                let sig = to_string_val(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
                let active = args.get(1).and_then(|v| v.as_bool()).unwrap_or(false);
                EVENT_LOOP.with(|el| el.borrow_mut().set_signal_watch(&sig, active));
            }
            Ok(Value::UNDEFINED)
        }
        OP_STDIN_SET_RAW_MODE => {
            let allow = EMBEDDED_CONFIG.with(|c| {
                c.borrow().as_ref().is_none_or(|cfg| cfg.allow_raw_mode)
            });
            if !allow {
                return Ok(Value::FALSE);
            }
            let raw = args.first().and_then(|v| v.as_bool()).unwrap_or(false);
            #[cfg(unix)]
            {
                if io::stdin().is_terminal() {
                    let mut guard = SAVED_TERMIOS.lock().unwrap();
                    if raw {
                        if guard.is_none() {
                            let mut orig: libc::termios = unsafe { std::mem::zeroed() };
                            if unsafe { libc::tcgetattr(libc::STDIN_FILENO, &mut orig) } == 0 {
                                *guard = Some(orig);
                            }
                        }
                        if let Some(orig) = *guard {
                            let mut mode = orig;
                            unsafe {
                                libc::cfmakeraw(&mut mode);
                                libc::tcsetattr(libc::STDIN_FILENO, libc::TCSANOW, &mode);
                            }
                        }
                    } else if let Some(orig) = guard.take() {
                        unsafe {
                            libc::tcsetattr(libc::STDIN_FILENO, libc::TCSANOW, &orig);
                        }
                    }
                }
            }
            #[cfg(not(unix))]
            let _ = raw;
            Ok(Value::from_bool(raw))
        }
        OP_TUI_INVALIDATE => {
            let src = match args.first().copied() {
                Some(v) if !v.is_undefined() && !v.is_null() => Some(to_string_val(vm, v)?),
                _ => None,
            };
            let hook = EMBEDDED_CONFIG.with(|c| {
                c.borrow()
                    .as_ref()
                    .and_then(|cfg| cfg.on_invalidate.clone())
            });
            if let Some(hook) = hook {
                hook(src.as_deref());
            }
            Ok(Value::UNDEFINED)
        }
        _ => Ok(Value::UNDEFINED),
    }
}
