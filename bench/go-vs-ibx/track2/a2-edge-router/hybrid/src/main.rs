#[allow(dead_code, unused_imports, clippy::all)]
mod kernel_ffi {
    include!(concat!(env!("OUT_DIR"), "/kernel_ffi.rs"));
}

use ibex_seam::serde_bridge::from_js;
use ibex_value::Value;
use ibex_vm::abi::{IBEX_AOT_ABI_VERSION, IbexAotFn};
use ibex_vm::{Vm, VmConfig};
use std::collections::VecDeque;
use std::io::{self, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::Duration;

unsafe extern "C" {
    static app_aot_fns: Option<IbexAotFn>;
    static app_aot_num_fns: usize;
    static app_aot_ibc_hash: u64;
}

const APP_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/app.ibc"));

const POLICY_FUEL: u64 = 100_000;
const TENANT_LIMITS: [u64; 4] = [1_000_000, 1_000_000, 1_000_000, 3];
const INITIAL_WORKERS: usize = 8;
const MAX_WORKERS: usize = 256;
const MAX_HEADER_BYTES: usize = 64 * 1024;
const MAX_BODY_BYTES: usize = 16 * 1024 * 1024;

#[repr(align(64))]
struct PaddedCounter(AtomicU64);

struct AppState {
    secret: Vec<u8>,
    use_aot: bool,
    counters: [PaddedCounter; 4],
}

struct PoolInner {
    queue: VecDeque<TcpStream>,
    idle: usize,
    total: usize,
}

struct WorkerPool {
    inner: Mutex<PoolInner>,
    cvar: Condvar,
    state: Arc<AppState>,
}

fn init_vm(use_aot: bool, fuel: u64) -> Vm {
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        fuel_budget: fuel,
        ..VmConfig::default()
    })
    .expect("create ibex-vm");
    vm.load_module(APP_IBC.to_vec()).expect("load app.ibc");
    if use_aot {
        unsafe {
            let slice = core::slice::from_raw_parts(
                core::ptr::addr_of!(app_aot_fns),
                app_aot_num_fns,
            );
            vm.register_aot_functions(app_aot_ibc_hash, IBEX_AOT_ABI_VERSION, slice)
                .expect("register AOT functions");
        }
    }
    vm.run_loaded_module_stepped()
        .expect("initialize app.ts module");
    vm
}

#[inline]
fn try_acquire_rate_limit(counter: &AtomicU64, limit: u64) -> bool {
    let mut cur = counter.load(Ordering::Relaxed);
    loop {
        if cur >= limit {
            return false;
        }
        match counter.compare_exchange_weak(cur, cur + 1, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => return true,
            Err(next) => cur = next,
        }
    }
}

struct ConnBuf {
    buf: Vec<u8>,
    pos: usize,
    filled: usize,
}

impl ConnBuf {
    fn new() -> Self {
        Self {
            buf: vec![0u8; 16 * 1024],
            pos: 0,
            filled: 0,
        }
    }

    fn reset(&mut self) {
        self.pos = 0;
        self.filled = 0;
        if self.buf.len() > 256 * 1024 {
            self.buf.resize(16 * 1024, 0);
            self.buf.shrink_to_fit();
        }
    }

    #[inline]
    fn compact_if_empty(&mut self) {
        if self.pos == self.filled {
            self.pos = 0;
            self.filled = 0;
        }
    }

    fn compact(&mut self) {
        if self.pos > 0 {
            let rem = self.filled - self.pos;
            if rem > 0 {
                self.buf.copy_within(self.pos..self.filled, 0);
            }
            self.pos = 0;
            self.filled = rem;
        }
    }

    fn read_more(&mut self, stream: &mut TcpStream) -> io::Result<usize> {
        if self.filled == self.buf.len() {
            if self.pos > 0 {
                self.compact();
            } else {
                let new_len = (self.buf.len() * 2).min(MAX_BODY_BYTES + MAX_HEADER_BYTES + 1024);
                if new_len <= self.buf.len() {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "buffer limit"));
                }
                self.buf.resize(new_len, 0);
            }
        }
        loop {
            match stream.read(&mut self.buf[self.filled..]) {
                Ok(n) => {
                    self.filled += n;
                    return Ok(n);
                }
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            }
        }
    }

    fn ensure_bytes(&mut self, stream: &mut TcpStream, need: usize) -> io::Result<bool> {
        if self.filled - self.pos >= need {
            return Ok(true);
        }
        if self.buf.len() - self.pos < need {
            self.compact();
            if self.buf.len() < need {
                self.buf.resize(need, 0);
            }
        }
        while self.filled - self.pos < need {
            let n = self.read_more(stream)?;
            if n == 0 {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn read_until_crlf(&mut self, stream: &mut TcpStream, max_len: usize) -> io::Result<Option<usize>> {
        let mut scan_off: usize = 0;
        loop {
            let avail = self.filled - self.pos;
            if avail >= scan_off + 2 {
                let start = self.pos + scan_off;
                if let Some(rel) = find_crlf(&self.buf[start..self.filled]) {
                    return Ok(Some(start + rel));
                }
                scan_off = avail - 1;
            }
            if avail > max_len {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "line too long"));
            }
            let n = self.read_more(stream)?;
            if n == 0 {
                return Ok(None);
            }
        }
    }
}

#[inline]
fn find_crlf(s: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i + 1 < s.len() {
        if s[i] == b'\r' && s[i + 1] == b'\n' {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[inline]
fn find_header_end(s: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i + 3 < s.len() {
        if s[i] == b'\r' && s[i + 1] == b'\n' && s[i + 2] == b'\r' && s[i + 3] == b'\n' {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[inline]
fn trim_ows(mut s: &[u8]) -> &[u8] {
    while let Some(&b) = s.first() {
        if b == b' ' || b == b'\t' {
            s = &s[1..];
        } else {
            break;
        }
    }
    while let Some(&b) = s.last() {
        if b == b' ' || b == b'\t' {
            s = &s[..s.len() - 1];
        } else {
            break;
        }
    }
    s
}

fn contains_token_ci(header_val: &[u8], token: &[u8]) -> bool {
    for part in header_val.split(|&b| b == b',') {
        if trim_ows(part).eq_ignore_ascii_case(token) {
            return true;
        }
    }
    false
}

fn parse_usize_ascii(s: &[u8]) -> Option<usize> {
    if s.is_empty() {
        return None;
    }
    let mut acc: usize = 0;
    for &b in s {
        if !b.is_ascii_digit() {
            return None;
        }
        acc = acc.checked_mul(10)?.checked_add((b - b'0') as usize)?;
    }
    Some(acc)
}

fn read_chunked_body(
    conn: &mut ConnBuf,
    stream: &mut TcpStream,
    out: &mut Vec<u8>,
) -> io::Result<bool> {
    out.clear();
    loop {
        let Some(crlf) = conn.read_until_crlf(stream, 1024)? else {
            return Ok(false);
        };
        let line = &conn.buf[conn.pos..crlf];
        let hex_part = match line.iter().position(|&b| b == b';') {
            Some(semi) => trim_ows(&line[..semi]),
            None => trim_ows(line),
        };
        let hex_str = std::str::from_utf8(hex_part)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "bad chunk size"))?;
        let chunk_len = usize::from_str_radix(hex_str, 16)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "bad chunk size"))?;
        conn.pos = crlf + 2;

        if chunk_len == 0 {
            loop {
                let Some(trailer_crlf) = conn.read_until_crlf(stream, 8192)? else {
                    return Ok(false);
                };
                let is_empty = trailer_crlf == conn.pos;
                conn.pos = trailer_crlf + 2;
                if is_empty {
                    return Ok(true);
                }
            }
        }

        if out.len().saturating_add(chunk_len) > MAX_BODY_BYTES {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "body too large"));
        }
        if !conn.ensure_bytes(stream, chunk_len + 2)? {
            return Ok(false);
        }
        if conn.buf[conn.pos + chunk_len] != b'\r' || conn.buf[conn.pos + chunk_len + 1] != b'\n' {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "bad chunk crlf"));
        }
        out.extend_from_slice(&conn.buf[conn.pos..conn.pos + chunk_len]);
        conn.pos += chunk_len + 2;
    }
}

fn write_http_response(
    resp_buf: &mut Vec<u8>,
    status: &str,
    body: &[u8],
    keep_alive: bool,
) {
    resp_buf.clear();
    resp_buf.extend_from_slice(b"HTTP/1.1 ");
    resp_buf.extend_from_slice(status.as_bytes());
    resp_buf.extend_from_slice(b"\r\nContent-Type: application/json\r\nContent-Length: ");
    // Fast stack decimal formatting for Content-Length
    let mut len_digits = [0u8; 20];
    let mut n = body.len();
    let mut idx = len_digits.len();
    if n == 0 {
        idx -= 1;
        len_digits[idx] = b'0';
    } else {
        while n > 0 {
            idx -= 1;
            len_digits[idx] = b'0' + (n % 10) as u8;
            n /= 10;
        }
    }
    resp_buf.extend_from_slice(&len_digits[idx..]);
    if keep_alive {
        resp_buf.extend_from_slice(b"\r\nConnection: keep-alive\r\n\r\n");
    } else {
        resp_buf.extend_from_slice(b"\r\nConnection: close\r\n\r\n");
    }
    resp_buf.extend_from_slice(body);
}

struct WorkerCtx {
    vm: Vm,
    eval_policy_fn: Value,
    conn: ConnBuf,
    body_scratch: Vec<u8>,
    resp_buf: Vec<u8>,
    json_buf: [u8; 1024],
    user_buf: [u8; 128],
    fields: [i32; 3],
}

impl WorkerCtx {
    fn new(use_aot: bool) -> Self {
        let mut vm = init_vm(use_aot, POLICY_FUEL);
        let eval_policy_fn = vm.get_global("evalPolicy");
        Self {
            vm,
            eval_policy_fn,
            conn: ConnBuf::new(),
            body_scratch: Vec::with_capacity(4096),
            resp_buf: Vec::with_capacity(2048),
            json_buf: [0u8; 1024],
            user_buf: [0u8; 128],
            fields: [0i32; 3],
        }
    }

    #[inline]
    fn eval_policy(&mut self, tenant_id: i32, event_code: i32, amount: i32) -> (bool, i32) {
        self.vm.set_fuel_budget(POLICY_FUEL);
        let val = self
            .vm
            .call_value(
                self.eval_policy_fn,
                Value::UNDEFINED,
                &[
                    Value::from_i32(tenant_id),
                    Value::from_i32(event_code),
                    Value::from_i32(amount),
                ],
            )
            .expect("evalPolicy call failed");
        let packed: i32 = from_js::<i32>(&self.vm, val).unwrap_or(0);
        ((packed & 1) != 0, packed >> 1)
    }
}

fn handle_connection(mut stream: TcpStream, state: &AppState, ctx: &mut WorkerCtx) {
    ctx.conn.reset();

    loop {
        ctx.conn.compact_if_empty();

        // 1. Read until `\r\n\r\n`
        let mut scan_off: usize = 0;
        let header_end = loop {
            let avail = ctx.conn.filled - ctx.conn.pos;
            if avail >= scan_off + 4 {
                let start = ctx.conn.pos + scan_off;
                if let Some(rel) = find_header_end(&ctx.conn.buf[start..ctx.conn.filled]) {
                    break start + rel;
                }
                scan_off = avail - 3;
            }
            if avail > MAX_HEADER_BYTES {
                return;
            }
            match ctx.conn.read_more(&mut stream) {
                Ok(0) => return,
                Ok(_) => continue,
                Err(_) => return,
            }
        };

        // 2. Parse request line + headers
        let header_block = &ctx.conn.buf[ctx.conn.pos..header_end];
        let first_crlf = find_crlf(header_block).unwrap_or(header_block.len());
        let req_line = &header_block[..first_crlf];

        let Some(sp1) = req_line.iter().position(|&b| b == b' ') else {
            return;
        };
        let method = &req_line[..sp1];
        let rest = &req_line[sp1 + 1..];
        let Some(sp2) = rest.iter().position(|&b| b == b' ') else {
            return;
        };
        let raw_target = &rest[..sp2];
        let version = &rest[sp2 + 1..];
        let path = match raw_target.iter().position(|&b| b == b'?') {
            Some(q) => &raw_target[..q],
            None => raw_target,
        };

        let route = kernel_ffi::match_route(method, path).unwrap_or(-1);

        let is_http_10 = version == b"HTTP/1.0";
        let mut conn_close = false;
        let mut conn_keep_alive = false;
        let mut content_length: usize = 0;
        let mut is_chunked = false;
        let mut expect_continue = false;
        let mut sig_buf = [0u8; 64];
        let mut sig_ok_len = false;

        let mut hpos = if first_crlf + 2 <= header_block.len() {
            first_crlf + 2
        } else {
            header_block.len()
        };
        while hpos < header_block.len() {
            let line_end = match find_crlf(&header_block[hpos..]) {
                Some(rel) => hpos + rel,
                None => header_block.len(),
            };
            let line = &header_block[hpos..line_end];
            hpos = if line_end + 2 <= header_block.len() {
                line_end + 2
            } else {
                header_block.len()
            };
            if let Some(colon) = line.iter().position(|&b| b == b':') {
                let name = trim_ows(&line[..colon]);
                let val = trim_ows(&line[colon + 1..]);
                if name.eq_ignore_ascii_case(b"content-length") {
                    match parse_usize_ascii(val) {
                        Some(n) if n <= MAX_BODY_BYTES => content_length = n,
                        _ => return,
                    }
                } else if name.eq_ignore_ascii_case(b"x-signature") {
                    if val.len() == 64 {
                        sig_buf.copy_from_slice(val);
                        sig_ok_len = true;
                    } else {
                        sig_ok_len = false;
                    }
                } else if name.eq_ignore_ascii_case(b"connection") {
                    if contains_token_ci(val, b"close") {
                        conn_close = true;
                    }
                    if contains_token_ci(val, b"keep-alive") {
                        conn_keep_alive = true;
                    }
                } else if name.eq_ignore_ascii_case(b"transfer-encoding") {
                    if contains_token_ci(val, b"chunked") {
                        is_chunked = true;
                    }
                } else if name.eq_ignore_ascii_case(b"expect") {
                    if val.eq_ignore_ascii_case(b"100-continue") {
                        expect_continue = true;
                    }
                }
            }
        }

        let keep_alive = if route == 11 {
            false
        } else if is_http_10 {
            conn_keep_alive && !conn_close
        } else {
            !conn_close
        };

        // Advance past `\r\n\r\n`
        ctx.conn.pos = header_end + 4;

        if expect_continue && (is_chunked || content_length > 0) {
            if stream.write_all(b"HTTP/1.1 100 Continue\r\n\r\n").is_err() {
                return;
            }
        }

        // 3. Read request body completely (preserving keep-alive framing)
        let body_range = if is_chunked {
            match read_chunked_body(&mut ctx.conn, &mut stream, &mut ctx.body_scratch) {
                Ok(true) => None, // use ctx.body_scratch
                _ => return,
            }
        } else {
            if content_length > 0 {
                match ctx.conn.ensure_bytes(&mut stream, content_length) {
                    Ok(true) => {}
                    _ => return,
                }
            }
            let start = ctx.conn.pos;
            ctx.conn.pos += content_length;
            Some((start, start + content_length))
        };

        let body: &[u8] = match body_range {
            Some((s, e)) => &ctx.conn.buf[s..e],
            None => &ctx.body_scratch[..],
        };

        // 4. Dispatch route
        match route {
            10 => {
                // GET /health
                write_http_response(&mut ctx.resp_buf, "200 OK", br#"{"ok":true}"#, keep_alive);
            }
            11 => {
                // POST /__shutdown
                write_http_response(&mut ctx.resp_buf, "200 OK", br#"{"ok":true}"#, false);
                let _ = stream.write_all(&ctx.resp_buf);
                let _ = stream.flush();
                let _ = stream.shutdown(Shutdown::Write);
                let _ = stream.set_read_timeout(Some(Duration::from_millis(25)));
                let mut drain = [0u8; 16];
                let _ = stream.read(&mut drain);
                std::process::exit(0);
            }
            0..=3 => {
                let tenant_id = route;
                let sig_slice: &[u8] = if sig_ok_len { &sig_buf[..] } else { b"" };
                let sig_valid = kernel_ffi::verify_signature(&state.secret, body, sig_slice)
                    .unwrap_or(0);
                if sig_valid != 1 {
                    write_http_response(
                        &mut ctx.resp_buf,
                        "401 Unauthorized",
                        br#"{"ok":false,"err":"bad_sig"}"#,
                        keep_alive,
                    );
                } else {
                    let parsed_ok = kernel_ffi::parse_webhook_body(
                        body,
                        &mut ctx.user_buf,
                        &mut ctx.fields,
                    )
                    .unwrap_or(0);
                    if parsed_ok != 1 {
                        write_http_response(
                            &mut ctx.resp_buf,
                            "400 Bad Request",
                            br#"{"ok":false,"err":"bad_json"}"#,
                            keep_alive,
                        );
                    } else {
                        let tidx = tenant_id as usize;
                        if !try_acquire_rate_limit(&state.counters[tidx].0, TENANT_LIMITS[tidx]) {
                            write_http_response(
                                &mut ctx.resp_buf,
                                "429 Too Many Requests",
                                br#"{"ok":false,"err":"rate_limited"}"#,
                                keep_alive,
                            );
                        } else {
                            let event_code = ctx.fields[0];
                            let amount = ctx.fields[1];
                            let user_len = (ctx.fields[2] as usize).min(128);
                            let (allow, fee) = ctx.eval_policy(tenant_id, event_code, amount);
                            let n = kernel_ffi::format_webhook_resp(
                                &mut ctx.json_buf,
                                tenant_id,
                                allow,
                                fee,
                                &ctx.user_buf[..user_len],
                            )
                            .expect("format_webhook_resp") as usize;
                            write_http_response(
                                &mut ctx.resp_buf,
                                "200 OK",
                                &ctx.json_buf[..n],
                                keep_alive,
                            );
                        }
                    }
                }
            }
            _ => {
                write_http_response(
                    &mut ctx.resp_buf,
                    "404 Not Found",
                    br#"{"ok":false,"err":"not_found"}"#,
                    keep_alive,
                );
            }
        }

        // 5. Send complete response in one write_all
        if stream.write_all(&ctx.resp_buf).is_err() {
            return;
        }
        if !keep_alive {
            return;
        }
    }
}

fn spawn_worker(pool: Arc<WorkerPool>, ready_tx: Option<std::sync::mpsc::Sender<()>>) {
    thread::spawn(move || {
        let mut ctx = WorkerCtx::new(pool.state.use_aot);
        if let Some(tx) = ready_tx {
            let _ = tx.send(());
        }
        loop {
            let stream = {
                let mut guard = pool.inner.lock().unwrap();
                guard.idle += 1;
                while guard.queue.is_empty() {
                    guard = pool.cvar.wait(guard).unwrap();
                }
                guard.idle -= 1;
                guard.queue.pop_front().unwrap()
            };
            handle_connection(stream, &pool.state, &mut ctx);
        }
    });
}

fn parse_args() -> (bool, u16, Vec<u8>) {
    let mut use_aot = false;
    let mut port: u16 = 0;
    let mut secret: Vec<u8> = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--mode" {
            let v = args.next().expect("missing --mode value");
            use_aot = match v.as_str() {
                "aot" => true,
                "interp" => false,
                other => panic!("unknown --mode: {other}"),
            };
        } else if let Some(v) = arg.strip_prefix("--mode=") {
            use_aot = match v {
                "aot" => true,
                "interp" => false,
                other => panic!("unknown --mode: {other}"),
            };
        } else if arg == "--port" {
            let v = args.next().expect("missing --port value");
            port = v.parse::<u16>().expect("invalid --port");
        } else if let Some(v) = arg.strip_prefix("--port=") {
            port = v.parse::<u16>().expect("invalid --port");
        } else if arg == "--secret" {
            let v = args.next().expect("missing --secret value");
            secret = v.into_bytes();
        } else if let Some(v) = arg.strip_prefix("--secret=") {
            secret = v.as_bytes().to_vec();
        } else {
            panic!("unknown argument: {arg}");
        }
    }
    (use_aot, port, secret)
}

fn main() {
    let (use_aot, port, secret) = parse_args();

    // Warm up kernel globals on main thread before multithreading.
    let _ = kernel_ffi::match_route(b"GET", b"/health");
    let _ = kernel_ffi::verify_signature(&secret, b"", b"");

    let state = Arc::new(AppState {
        secret,
        use_aot,
        counters: [
            PaddedCounter(AtomicU64::new(0)),
            PaddedCounter(AtomicU64::new(0)),
            PaddedCounter(AtomicU64::new(0)),
            PaddedCounter(AtomicU64::new(0)),
        ],
    });

    let pool = Arc::new(WorkerPool {
        inner: Mutex::new(PoolInner {
            queue: VecDeque::new(),
            idle: 0,
            total: INITIAL_WORKERS,
        }),
        cvar: Condvar::new(),
        state,
    });

    // Spawn warm worker pool and wait until VMs are initialized.
    let (ready_tx, ready_rx) = std::sync::mpsc::channel();
    for _ in 0..INITIAL_WORKERS {
        spawn_worker(Arc::clone(&pool), Some(ready_tx.clone()));
    }
    drop(ready_tx);
    for _ in 0..INITIAL_WORKERS {
        let _ = ready_rx.recv();
    }

    let listener = TcpListener::bind(("127.0.0.1", port)).expect("bind TcpListener");
    let actual_port = listener.local_addr().expect("local_addr").port();

    {
        let mut stdout = io::stdout().lock();
        writeln!(stdout, "READY {actual_port}").expect("write READY");
        stdout.flush().expect("flush READY");
    }

    for incoming in listener.incoming() {
        let Ok(stream) = incoming else { continue };
        let _ = stream.set_nodelay(true);
        let spawn_more = {
            let mut guard = pool.inner.lock().unwrap();
            guard.queue.push_back(stream);
            let need = guard.idle == 0 && guard.total < MAX_WORKERS;
            if need {
                guard.total += 1;
            }
            pool.cvar.notify_one();
            need
        };
        if spawn_more {
            spawn_worker(Arc::clone(&pool), None);
        }
    }
}
