//! Feature-gated `+net` outbound `fetch()` transport (`LLP 0019`, Panel Choice `B1-tokio/hyper`).
//!
//! Architecture:
//! - Lazily spawns ONE dedicated background `tokio` (`current_thread`) I/O thread on first
//!   `fetch()` call so non-network runs pay **0 ms** reactor startup.
//! - Uses `hyper` HTTP/1.1 client + `tokio_rustls` (`ring` backend) + `rustls_platform_verifier`
//!   (native OS CA store on macOS Security.framework / Windows CryptoAPI / Linux system bundle).
//! - Honors `HTTP_PROXY`, `HTTPS_PROXY`, `ALL_PROXY`, and `NO_PROXY` env vars (including HTTP
//!   `CONNECT` tunneling for HTTPS through HTTP proxies).
//! - Implements single-hop WHATWG Fetch redirects (`follow`/`manual`/`error`, max 20 hops),
//!   `AbortSignal` mid-flight cancellation, gzip/deflate `Content-Encoding` decoding over
//!   already-linked `flate2`, and wire-level streaming `Response.body` via `ibex-web-core`'s
//!   `make_streaming_fetch_response` + `http_stream_deliver_*` bridge!

use super::EVENT_LOOP;
use super::event_loop::HostEvent;
use flate2::read::{GzDecoder, ZlibDecoder};
use http::Uri;
use http_body_util::{BodyExt, Full};
use hyper::body::Bytes;
use hyper_util::rt::TokioIo;
use ibex_value::Value;
use ibex_vm::object::put_own_prop_unchecked;
use ibex_vm::{HostPromise, HostRoot, Vm, VmError, alloc_external_native_fn};
use ibex_web_core::{
    HttpStreamHostActions, extract_fetch_request, http_stream_deliver_chunk,
    http_stream_deliver_close, http_stream_deliver_error, is_signal_aborted,
    make_streaming_fetch_response, register_abort_hook, set_http_stream_host,
};
use ibex_web_data::{Headers, HttpMethod, HttpRequest, HttpResponse, RedirectMode};
use rustls::ClientConfig;
use rustls_pki_types::ServerName;
use rustls_platform_verifier::BuilderVerifierExt;
use std::cell::RefCell;
use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::future::Future;
use std::io::{BufReader as StdBufReader, Read};
use std::pin::Pin;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tokio::net::TcpStream;
use tokio::sync::{mpsc as tokio_mpsc, oneshot};
use tokio_rustls::TlsConnector;

pub const OP_GLOBAL_FETCH: u16 = 80;
const MAX_REDIRECTS: usize = 20;
const MAX_COMPRESSED_FETCH_BYTES: usize = 64 * 1024 * 1024;
const MAX_DECOMPRESSED_FETCH_BYTES: usize = 128 * 1024 * 1024;
const MAX_PROXY_CONNECT_HEADER_LINES: usize = 128;
const MAX_PROXY_CONNECT_HEADER_BYTES: usize = 64 * 1024;

/// Events delivered from the dedicated Tokio network thread to the single-threaded VM EventLoop.
pub enum NetEvent {
    Headers {
        id: u64,
        head: HttpResponse,
        has_body: bool,
    },
    Chunk {
        id: u64,
        bytes: Vec<u8>,
    },
    Close {
        id: u64,
    },
    Error {
        id: u64,
        message: String,
    },
}

struct NetTaskCmd {
    id: u64,
    req: HttpRequest,
    cancel_rx: oneshot::Receiver<()>,
    event_tx: std::sync::mpsc::Sender<HostEvent>,
}

struct PendingFetch {
    promise: Option<HostPromise>,
    signal_root: Option<HostRoot>,
    streaming: bool,
}

thread_local! {
    static PENDING_FETCHES: RefCell<HashMap<u64, PendingFetch>> = RefCell::new(HashMap::new());
}

enum NetWorkerMsg {
    Fetch(NetTaskCmd),
    Spawn(Pin<Box<dyn Future<Output = ()> + Send + 'static>>),
}

static NEXT_FETCH_ID: AtomicU64 = AtomicU64::new(1);
static NET_CMD_TX: OnceLock<tokio_mpsc::UnboundedSender<NetWorkerMsg>> = OnceLock::new();
static CANCEL_MAP: OnceLock<Mutex<HashMap<u64, oneshot::Sender<()>>>> = OnceLock::new();
static TLS_CONFIG: OnceLock<Arc<ClientConfig>> = OnceLock::new();

fn cancel_map() -> &'static Mutex<HashMap<u64, oneshot::Sender<()>>> {
    CANCEL_MAP.get_or_init(|| Mutex::new(HashMap::new()))
}

fn trigger_cancel(id: u64) {
    if let Some(tx) = cancel_map().lock().unwrap().remove(&id) {
        let _ = tx.send(());
    }
}

pub(crate) fn tls_config() -> Result<Arc<ClientConfig>, String> {
    if let Some(cfg) = TLS_CONFIG.get() {
        return Ok(cfg.clone());
    }
    #[allow(deprecated)]
    let provider = Arc::new(rustls::crypto::ring::default_provider());

    // Honor SSL_CERT_FILE / NODE_EXTRA_CA_CERTS custom PEM bundles when configured.
    let extra_ca_path = env::var("NODE_EXTRA_CA_CERTS")
        .or_else(|_| env::var("SSL_CERT_FILE"))
        .ok()
        .filter(|s| !s.trim().is_empty());

    let cfg = if let Some(ca_path) = extra_ca_path {
        use rustls_pki_types::{CertificateDer, pem::PemObject};
        let f = File::open(&ca_path).map_err(|e| format!("open CA bundle {ca_path}: {e}"))?;
        let mut rd = StdBufReader::new(f);
        let mut store = rustls::RootCertStore::empty();
        for cert in CertificateDer::pem_reader_iter(&mut rd) {
            let der = cert.map_err(|e| format!("parse CA PEM {ca_path}: {e}"))?;
            let _ = store.add(der);
        }
        ClientConfig::builder_with_provider(provider)
            .with_safe_default_protocol_versions()
            .map_err(|e| format!("TLS protocol versions error: {e}"))?
            .with_root_certificates(store)
            .with_no_client_auth()
    } else {
        ClientConfig::builder_with_provider(provider)
            .with_safe_default_protocol_versions()
            .map_err(|e| format!("TLS protocol versions error: {e}"))?
            .with_platform_verifier()
            .map_err(|e| format!("platform TLS verifier init error: {e}"))?
            .with_no_client_auth()
    };
    let arc = Arc::new(cfg);
    let _ = TLS_CONFIG.set(arc.clone());
    Ok(arc)
}

fn net_worker_tx() -> &'static tokio_mpsc::UnboundedSender<NetWorkerMsg> {
    NET_CMD_TX.get_or_init(|| {
        let (tx, mut rx) = tokio_mpsc::unbounded_channel::<NetWorkerMsg>();
        thread::spawn(move || {
            let rt = tokio::runtime::Builder::new_current_thread()
                .enable_io()
                .enable_time()
                .build()
                .expect("failed to build ibex-standalone tokio current_thread runtime");
            rt.block_on(async move {
                let local = tokio::task::LocalSet::new();
                local
                    .run_until(async move {
                        while let Some(msg) = rx.recv().await {
                            match msg {
                                NetWorkerMsg::Fetch(cmd) => {
                                    tokio::task::spawn_local(async move {
                                        run_fetch_task(cmd).await;
                                    });
                                }
                                NetWorkerMsg::Spawn(fut) => {
                                    tokio::task::spawn_local(fut);
                                }
                            }
                        }
                    })
                    .await;
            });
        });
        tx
    })
}

pub(crate) fn net_runtime_spawn<F>(fut: F)
where
    F: Future<Output = ()> + Send + 'static,
{
    let _ = net_worker_tx().send(NetWorkerMsg::Spawn(Box::pin(fut)));
}

struct StandaloneStreamActions;
impl HttpStreamHostActions for StandaloneStreamActions {
    fn on_pull(&mut self, _stream_id: u64, _max_bytes: usize) {
        // Streaming chunks are pushed directly from hyper frames into the EventLoop channel.
    }
    fn on_cancel(&mut self, stream_id: u64, _reason: String) {
        trigger_cancel(stream_id);
    }
}

/// Install `globalThis.fetch` and register the streaming body host sink on `vm`.
pub fn install_net_fetch(vm: &mut Vm, mod_id: u16) -> Result<(), VmError> {
    PENDING_FETCHES.with(|m| m.borrow_mut().clear());
    set_http_stream_host(vm, Some(Box::new(StandaloneStreamActions)));
    let fn_ptr =
        alloc_external_native_fn(vm, "fetch", mod_id, OP_GLOBAL_FETCH).map_err(|_| VmError::OutOfMemory)?;
    let atom = vm.roots.atoms.intern("fetch");
    let g = vm.roots.intrinsics.global_obj;
    put_own_prop_unchecked(vm, g, atom, Value::from_object(fn_ptr)).map_err(|_| VmError::OutOfMemory)?;
    Ok(())
}

pub fn dispatch_net(vm: &mut Vm, args: &[Value], op: u16) -> Result<Value, Value> {
    if op != OP_GLOBAL_FETCH {
        return Ok(Value::UNDEFINED);
    }
    let (req, signal_opt) = extract_fetch_request(vm, args)?;
    let (promise_val, host_promise) = vm
        .create_host_promise(0)
        .map_err(|_| vm.make_type_error("OOM creating fetch Promise"))?;
    let r_p = vm.push_root(promise_val);

    let id = NEXT_FETCH_ID.fetch_add(1, Ordering::Relaxed);

    // Pre-aborted AbortSignal rejects on the next quiescent EventLoop turn without touching the network.
    if let Some(sig) = signal_opt
        && is_signal_aborted(vm, sig)
    {
        PENDING_FETCHES.with(|m| {
            m.borrow_mut().insert(
                id,
                PendingFetch {
                    promise: Some(host_promise),
                    signal_root: None,
                    streaming: false,
                },
            );
        });
        let event_tx = EVENT_LOOP.with(|el| {
            let mut el = el.borrow_mut();
            el.inc_net();
            el.sender()
        });
        let _ = event_tx.send(HostEvent::Net(NetEvent::Error {
            id,
            message: "The operation was aborted".to_string(),
        }));
        let out = vm.root_at(r_p);
        vm.pop_roots(r_p);
        return Ok(out);
    }

    let (cancel_tx, cancel_rx) = oneshot::channel();
    cancel_map().lock().unwrap().insert(id, cancel_tx);

    let signal_root = if let Some(sig) = signal_opt {
        let _ = register_abort_hook(vm, sig, Box::new(move || trigger_cancel(id)));
        Some(vm.pin_host_root(sig, 0))
    } else {
        None
    };

    PENDING_FETCHES.with(|m| {
        m.borrow_mut().insert(
            id,
            PendingFetch {
                promise: Some(host_promise),
                signal_root,
                streaming: false,
            },
        );
    });

    let event_tx = EVENT_LOOP.with(|el| {
        let mut el = el.borrow_mut();
        el.inc_net();
        el.sender()
    });

    let _ = net_worker_tx().send(NetWorkerMsg::Fetch(NetTaskCmd {
        id,
        req,
        cancel_rx,
        event_tx,
    }));

    let out = vm.root_at(r_p);
    vm.pop_roots(r_p);
    Ok(out)
}

/// Apply one `NetEvent` on the VM thread inside `EventLoop::run_until_idle`.
pub fn handle_net_event(vm: &mut Vm, ev: NetEvent) -> Result<(), VmError> {
    match ev {
        NetEvent::Headers { id, head, has_body } => {
            let (hp_opt, sig_root) = PENDING_FETCHES.with(|m| {
                let mut map = m.borrow_mut();
                if let Some(pf) = map.get_mut(&id) {
                    pf.streaming = has_body;
                    let sig = pf.signal_root.take();
                    let hp = pf.promise.take();
                    if !has_body {
                        map.remove(&id);
                    }
                    (hp, sig)
                } else {
                    (None, None)
                }
            });
            let sig_val = sig_root.and_then(|hr| {
                let v = vm.read_host_root(&hr);
                vm.unpin_host_root(hr);
                v
            });
            if !has_body {
                EVENT_LOOP.with(|el| el.borrow_mut().dec_net());
                cancel_map().lock().unwrap().remove(&id);
            }
            if let Some(hp) = hp_opt {
                let resp_val = if has_body {
                    make_streaming_fetch_response(vm, id, &head, sig_val)?
                } else {
                    ibex_web_core::make_fetch_response(vm, &head)?
                };
                vm.resolve_host_promise(&hp, resp_val)?;
            }
        }
        NetEvent::Chunk { id, bytes } => {
            let _ = http_stream_deliver_chunk(vm, id, &bytes);
        }
        NetEvent::Close { id } => {
            PENDING_FETCHES.with(|m| m.borrow_mut().remove(&id));
            cancel_map().lock().unwrap().remove(&id);
            EVENT_LOOP.with(|el| el.borrow_mut().dec_net());
            let _ = http_stream_deliver_close(vm, id);
        }
        NetEvent::Error { id, message } => {
            let pf_opt = PENDING_FETCHES.with(|m| m.borrow_mut().remove(&id));
            cancel_map().lock().unwrap().remove(&id);
            EVENT_LOOP.with(|el| el.borrow_mut().dec_net());
            if let Some(pf) = pf_opt {
                if let Some(hr) = pf.signal_root {
                    vm.unpin_host_root(hr);
                }
                if let Some(hp) = pf.promise {
                    let err = if message.contains("aborted") {
                        ibex_web_core::make_dom_exception(vm, &message, "AbortError")
                            .unwrap_or_else(|_| vm.make_type_error(&message))
                    } else {
                        vm.make_type_error(&message)
                    };
                    let _ = vm.reject_host_promise(&hp, err);
                } else if pf.streaming {
                    let err = vm.make_type_error(&message);
                    let _ = http_stream_deliver_error(vm, id, err);
                }
            }
        }
    }
    Ok(())
}

fn should_bypass_proxy(host: &str) -> bool {
    let no_proxy = env::var("NO_PROXY")
        .or_else(|_| env::var("no_proxy"))
        .unwrap_or_default();
    if no_proxy.trim().is_empty() {
        return false;
    }
    let h = host.to_ascii_lowercase();
    for entry in no_proxy.split(',') {
        let e = entry.trim().to_ascii_lowercase();
        if e.is_empty() {
            continue;
        }
        if e == "*" {
            return true;
        }
        let pat = e.trim_start_matches('.');
        if h == pat || h.ends_with(&format!(".{pat}")) {
            return true;
        }
    }
    false
}

fn proxy_for_scheme(scheme: &str, host: &str) -> Option<String> {
    if should_bypass_proxy(host) {
        return None;
    }
    let var = if scheme == "https" {
        env::var("HTTPS_PROXY")
            .or_else(|_| env::var("https_proxy"))
            .or_else(|_| env::var("ALL_PROXY"))
            .or_else(|_| env::var("all_proxy"))
    } else {
        env::var("HTTP_PROXY")
            .or_else(|_| env::var("http_proxy"))
            .or_else(|_| env::var("ALL_PROXY"))
            .or_else(|_| env::var("all_proxy"))
    };
    var.ok().filter(|s| !s.trim().is_empty())
}

async fn connect_via_http_proxy(proxy_url: &str, target_host: &str, target_port: u16) -> Result<TcpStream, String> {
    let puri: Uri = proxy_url
        .parse()
        .map_err(|e| format!("invalid proxy URL {proxy_url}: {e}"))?;
    let phost = puri.host().ok_or_else(|| "proxy URL missing host".to_string())?;
    let pport = puri.port_u16().unwrap_or(8080);
    let mut stream = TcpStream::connect((phost, pport))
        .await
        .map_err(|e| format!("proxy connect {phost}:{pport}: {e}"))?;
    let req = format!(
        "CONNECT {target_host}:{target_port} HTTP/1.1\r\nHost: {target_host}:{target_port}\r\n\r\n"
    );
    stream
        .write_all(req.as_bytes())
        .await
        .map_err(|e| format!("proxy CONNECT write: {e}"))?;
    let mut reader = BufReader::new(&mut stream);
    let mut status_line = String::new();
    let mut total_bytes = 0usize;
    let n = reader
        .read_line(&mut status_line)
        .await
        .map_err(|e| format!("proxy CONNECT read: {e}"))?;
    total_bytes += n;
    if total_bytes > MAX_PROXY_CONNECT_HEADER_BYTES {
        return Err("proxy CONNECT response header too large".to_string());
    }
    let mut parts = status_line.split_ascii_whitespace();
    let proto_ok = parts
        .next()
        .is_some_and(|p| p.eq_ignore_ascii_case("HTTP/1.1") || p.eq_ignore_ascii_case("HTTP/1.0"));
    let code_ok = parts.next() == Some("200");
    if !proto_ok || !code_ok {
        return Err(format!("proxy CONNECT rejected: {}", status_line.trim()));
    }
    for _ in 0..MAX_PROXY_CONNECT_HEADER_LINES {
        let mut line = String::new();
        let n = reader
            .read_line(&mut line)
            .await
            .map_err(|e| format!("proxy CONNECT headers: {e}"))?;
        total_bytes += n;
        if total_bytes > MAX_PROXY_CONNECT_HEADER_BYTES {
            return Err("proxy CONNECT response headers too large".to_string());
        }
        if line == "\r\n" || line == "\n" || line.is_empty() {
            return Ok(stream);
        }
    }
    Err("proxy CONNECT response exceeded header limit".to_string())
}

async fn send_single_hop(
    method: &str,
    url: &str,
    req_headers: &Headers,
    body_bytes: Option<Bytes>,
) -> Result<(u16, String, Headers, hyper::body::Incoming), String> {
    let uri: Uri = url
        .parse()
        .map_err(|e| format!("TypeError: invalid URL {url}: {e}"))?;
    let scheme = uri.scheme_str().unwrap_or("http");
    if scheme != "http" && scheme != "https" {
        return Err(format!("unsupported URL scheme: {scheme}"));
    }
    let host = uri
        .host()
        .ok_or_else(|| format!("URL missing host: {url}"))?
        .to_string();
    let default_port = if scheme == "https" { 443 } else { 80 };
    let port = uri.port_u16().unwrap_or(default_port);
    let host_header = if uri.port_u16().is_some() {
        format!("{host}:{port}")
    } else {
        host.clone()
    };

    let proxy = proxy_for_scheme(scheme, &host);
    let path_and_query = uri
        .path_and_query()
        .map(|pq| pq.as_str())
        .unwrap_or("/");
    let req_target = if scheme == "http" && proxy.is_some() {
        url.to_string()
    } else {
        path_and_query.to_string()
    };

    let mut builder = hyper::Request::builder()
        .method(method)
        .uri(&req_target)
        .header("host", &host_header)
        .header("accept-encoding", "gzip, deflate")
        .header("user-agent", "ibex-standalone/0.1");

    for (k, v) in req_headers.raw_entries() {
        if k.eq_ignore_ascii_case("host") || k.eq_ignore_ascii_case("accept-encoding") {
            continue;
        }
        builder = builder.header(k.as_str(), v.as_str());
    }

    let hreq = builder
        .body(Full::new(body_bytes.unwrap_or_default()))
        .map_err(|e| format!("failed to build HTTP request: {e}"))?;

    let resp = if scheme == "https" {
        let tcp = if let Some(ref px) = proxy {
            connect_via_http_proxy(px, &host, port).await?
        } else {
            TcpStream::connect((host.as_str(), port))
                .await
                .map_err(|e| format!("TCP connect {host}:{port}: {e}"))?
        };
        let tls_cfg = tls_config()?;
        let connector = TlsConnector::from(tls_cfg);
        let server_name = ServerName::try_from(host.clone())
            .map_err(|_| format!("invalid TLS server name: {host}"))?;
        let tls_stream = connector
            .connect(server_name, tcp)
            .await
            .map_err(|e| format!("TLS handshake {host}: {e}"))?;
        let io = TokioIo::new(tls_stream);
        let (mut sender, conn) = hyper::client::conn::http1::handshake(io)
            .await
            .map_err(|e| format!("HTTP/1.1 handshake: {e}"))?;
        tokio::task::spawn_local(async move {
            let _ = conn.await;
        });
        sender
            .send_request(hreq)
            .await
            .map_err(|e| format!("HTTP request failed: {e}"))?
    } else {
        let tcp = if let Some(ref px) = proxy {
            let puri: Uri = px.parse().map_err(|e| format!("invalid proxy URL: {e}"))?;
            let phost = puri.host().ok_or_else(|| "proxy missing host".to_string())?;
            let pport = puri.port_u16().unwrap_or(8080);
            TcpStream::connect((phost, pport))
                .await
                .map_err(|e| format!("proxy connect {phost}:{pport}: {e}"))?
        } else {
            TcpStream::connect((host.as_str(), port))
                .await
                .map_err(|e| format!("TCP connect {host}:{port}: {e}"))?
        };
        let io = TokioIo::new(tcp);
        let (mut sender, conn) = hyper::client::conn::http1::handshake(io)
            .await
            .map_err(|e| format!("HTTP/1.1 handshake: {e}"))?;
        tokio::task::spawn_local(async move {
            let _ = conn.await;
        });
        sender
            .send_request(hreq)
            .await
            .map_err(|e| format!("HTTP request failed: {e}"))?
    };

    let status = resp.status().as_u16();
    let status_text = resp.status().canonical_reason().unwrap_or("").to_string();
    let mut out_headers = Headers::new();
    for (k, v) in resp.headers() {
        if let Ok(vs) = v.to_str() {
            let _ = out_headers.append(k.as_str(), vs);
        }
    }
    Ok((status, status_text, out_headers, resp.into_body()))
}

fn url_origin(url: &str) -> Option<(String, String, u16)> {
    let uri: Uri = url.parse().ok()?;
    let scheme = uri.scheme_str()?.to_ascii_lowercase();
    let host = uri.host()?.to_ascii_lowercase();
    let default_port = if scheme == "https" { 443 } else { 80 };
    let port = uri.port_u16().unwrap_or(default_port);
    Some((scheme, host, port))
}

fn resolve_redirect_url(base: &str, location: &str) -> Result<String, String> {
    if location.starts_with("http://") || location.starts_with("https://") {
        return Ok(location.to_string());
    }
    let bu: Uri = base
        .parse()
        .map_err(|e| format!("invalid base URL {base}: {e}"))?;
    let scheme = bu.scheme_str().unwrap_or("http");
    let auth = bu
        .authority()
        .ok_or_else(|| "base URL missing authority".to_string())?;
    if location.starts_with("//") {
        return Ok(format!("{scheme}:{location}"));
    }
    if location.starts_with('/') {
        return Ok(format!("{scheme}://{auth}{location}"));
    }
    let base_path = bu.path();
    let dir = match base_path.rfind('/') {
        Some(idx) => &base_path[..=idx],
        None => "/",
    };
    Ok(format!("{scheme}://{auth}{dir}{location}"))
}

async fn run_fetch_task(cmd: NetTaskCmd) {
    let NetTaskCmd {
        id,
        req,
        mut cancel_rx,
        event_tx,
    } = cmd;

    let mut cur_url = req.url.clone();
    let mut cur_method = req.method.as_str().to_string();
    let mut cur_headers = req.headers.clone();
    let mut cur_body = req.body.as_ref().map(|b| Bytes::copy_from_slice(b.as_slice()));
    let mut redirected = false;
    let mut hops = 0usize;

    let res = loop {
        let hop_fut = send_single_hop(&cur_method, &cur_url, &cur_headers, cur_body.clone());
        let hop = tokio::select! {
            _ = &mut cancel_rx => {
                let _ = event_tx.send(HostEvent::Net(NetEvent::Error {
                    id,
                    message: "The operation was aborted".to_string(),
                }));
                return;
            }
            r = hop_fut => r,
        };

        let (status, status_text, headers, body) = match hop {
            Ok(v) => v,
            Err(e) => {
                let _ = event_tx.send(HostEvent::Net(NetEvent::Error { id, message: e }));
                return;
            }
        };

        let is_redirect = matches!(status, 301 | 302 | 303 | 307 | 308);
        if is_redirect {
            let loc = headers.get("location").ok().flatten();
            if let Some(loc_str) = loc {
                match req.redirect {
                    RedirectMode::Error => {
                        let _ = event_tx.send(HostEvent::Net(NetEvent::Error {
                            id,
                            message: "fetch failed: redirect mode is error".to_string(),
                        }));
                        return;
                    }
                    RedirectMode::Manual => break (status, status_text, headers, body),
                    RedirectMode::Follow => {
                        hops += 1;
                        if hops > MAX_REDIRECTS {
                            let _ = event_tx.send(HostEvent::Net(NetEvent::Error {
                                id,
                                message: "fetch failed: too many redirects".to_string(),
                            }));
                            return;
                        }
                        let next_url = match resolve_redirect_url(&cur_url, &loc_str) {
                            Ok(u) => u,
                            Err(e) => {
                                let _ = event_tx
                                    .send(HostEvent::Net(NetEvent::Error { id, message: e }));
                                return;
                            }
                        };
                        let cross_origin = url_origin(&cur_url) != url_origin(&next_url);
                        cur_url = next_url;
                        redirected = true;
                        if status == 303 || ((status == 301 || status == 302) && cur_method == "POST") {
                            cur_method = HttpMethod::get().as_str().to_string();
                            cur_body = None;
                        }
                        if cross_origin {
                            let _ = cur_headers.delete("authorization");
                            let _ = cur_headers.delete("cookie");
                            let _ = cur_headers.delete("proxy-authorization");
                        }
                        continue;
                    }
                }
            }
        }
        break (status, status_text, headers, body);
    };

    let (status, status_text, mut headers, mut body) = res;
    let content_enc = headers
        .get("content-encoding")
        .ok()
        .flatten()
        .map(|s| s.to_ascii_lowercase());
    let is_compressed = matches!(content_enc.as_deref(), Some("gzip") | Some("deflate"));
    if is_compressed {
        let _ = headers.delete("content-encoding");
        let _ = headers.delete("content-length");
    }

    let is_head = cur_method.eq_ignore_ascii_case("HEAD");
    let has_body = !is_head && !ibex_web_data::is_null_body_status(status);
    let head = HttpResponse {
        status,
        status_text,
        url: cur_url,
        redirected,
        headers,
        body: None,
    };

    if event_tx
        .send(HostEvent::Net(NetEvent::Headers { id, head, has_body }))
        .is_err()
    {
        return;
    }

    if !has_body {
        return;
    }

    if is_compressed {
        let mut raw_all = Vec::new();
        loop {
            let next_frame = tokio::select! {
                _ = &mut cancel_rx => {
                    let _ = event_tx.send(HostEvent::Net(NetEvent::Error {
                        id,
                        message: "The operation was aborted".to_string(),
                    }));
                    return;
                }
                f = body.frame() => f,
            };
            match next_frame {
                Some(Ok(frame)) => {
                    if let Some(data) = frame.data_ref() {
                        if raw_all.len().saturating_add(data.len()) > MAX_COMPRESSED_FETCH_BYTES {
                            let _ = event_tx.send(HostEvent::Net(NetEvent::Error {
                                id,
                                message: format!(
                                    "HTTP compressed response exceeded {MAX_COMPRESSED_FETCH_BYTES} byte limit"
                                ),
                            }));
                            return;
                        }
                        raw_all.extend_from_slice(data);
                    }
                }
                Some(Err(e)) => {
                    let _ = event_tx.send(HostEvent::Net(NetEvent::Error {
                        id,
                        message: format!("HTTP body read error: {e}"),
                    }));
                    return;
                }
                None => break,
            }
        }
        let decoded = match content_enc.as_deref() {
            Some("gzip") => {
                let dec = GzDecoder::new(&raw_all[..]);
                let mut out = Vec::new();
                dec.take((MAX_DECOMPRESSED_FETCH_BYTES + 1) as u64)
                    .read_to_end(&mut out)
                    .and_then(|_| {
                        if out.len() > MAX_DECOMPRESSED_FETCH_BYTES {
                            Err(std::io::Error::new(
                                std::io::ErrorKind::InvalidData,
                                "decompressed HTTP body exceeded 128 MiB limit",
                            ))
                        } else {
                            Ok(out)
                        }
                    })
            }
            Some("deflate") => {
                let dec = ZlibDecoder::new(&raw_all[..]);
                let mut out = Vec::new();
                dec.take((MAX_DECOMPRESSED_FETCH_BYTES + 1) as u64)
                    .read_to_end(&mut out)
                    .and_then(|_| {
                        if out.len() > MAX_DECOMPRESSED_FETCH_BYTES {
                            Err(std::io::Error::new(
                                std::io::ErrorKind::InvalidData,
                                "decompressed HTTP body exceeded 128 MiB limit",
                            ))
                        } else {
                            Ok(out)
                        }
                    })
            }
            _ => Ok(raw_all),
        };
        match decoded {
            Ok(bytes) => {
                if !bytes.is_empty() {
                    let _ = event_tx.send(HostEvent::Net(NetEvent::Chunk { id, bytes }));
                }
                let _ = event_tx.send(HostEvent::Net(NetEvent::Close { id }));
            }
            Err(e) => {
                let _ = event_tx.send(HostEvent::Net(NetEvent::Error {
                    id,
                    message: format!("HTTP decompression failed: {e}"),
                }));
            }
        }
        return;
    }

    // Uncompressed wire-level streaming: deliver each hyper frame immediately!
    loop {
        let next_frame = tokio::select! {
            _ = &mut cancel_rx => {
                let _ = event_tx.send(HostEvent::Net(NetEvent::Error {
                    id,
                    message: "The operation was aborted".to_string(),
                }));
                return;
            }
            f = body.frame() => f,
        };
        match next_frame {
            Some(Ok(frame)) => {
                if let Some(data) = frame.data_ref()
                    && !data.is_empty()
                    && event_tx
                        .send(HostEvent::Net(NetEvent::Chunk {
                            id,
                            bytes: data.to_vec(),
                        }))
                        .is_err()
                {
                    return;
                }
            }
            Some(Err(e)) => {
                let _ = event_tx.send(HostEvent::Net(NetEvent::Error {
                    id,
                    message: format!("HTTP body read error: {e}"),
                }));
                return;
            }
            None => {
                let _ = event_tx.send(HostEvent::Net(NetEvent::Close { id }));
                return;
            }
        }
    }
}
