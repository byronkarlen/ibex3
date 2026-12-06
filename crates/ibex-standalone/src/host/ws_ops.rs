//! Feature-gated `+net` WebSocket client wired to `ibex-web-core/websocket` (`LLP 0019`).
//!
//! Runs on the same lazily-spawned `tokio` (`current_thread`) network thread as `fetch()`,
//! posting `WsEvent`s into the single-threaded VM `EventLoop`.

use super::EVENT_LOOP;
use super::event_loop::HostEvent;
use super::net_ops::{net_runtime_spawn, tls_config};
use futures_util::{SinkExt, StreamExt};
use ibex_vm::{Vm, VmError};
use ibex_web_core::{
    install_websocket, set_websocket_host, ws_deliver_binary, ws_deliver_close,
    ws_deliver_error, ws_deliver_open, ws_deliver_text, WsHostActions,
};
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};
use tokio::sync::mpsc as tokio_mpsc;
use tokio_tungstenite::tungstenite::Message;
use tokio_tungstenite::tungstenite::protocol::CloseFrame;
use tokio_tungstenite::tungstenite::protocol::frame::coding::CloseCode;
use tokio_tungstenite::{Connector, connect_async_tls_with_config};

pub enum WsEvent {
    Open { id: u64, protocol: String },
    Text { id: u64, text: String },
    Binary { id: u64, bytes: Vec<u8> },
    Close { id: u64, code: u16, reason: String, was_clean: bool },
    Error { id: u64, message: String },
}

enum WsOutCmd {
    Text(String),
    Binary(Vec<u8>),
    Close(u16, String),
}

static WS_OUT_TX: OnceLock<Mutex<HashMap<u64, tokio_mpsc::UnboundedSender<WsOutCmd>>>> =
    OnceLock::new();

fn ws_out_map() -> &'static Mutex<HashMap<u64, tokio_mpsc::UnboundedSender<WsOutCmd>>> {
    WS_OUT_TX.get_or_init(|| Mutex::new(HashMap::new()))
}

struct StandaloneWsActions;

impl WsHostActions for StandaloneWsActions {
    fn on_open(&mut self, ws_id: u64, url: String, _protocols: Vec<String>) {
        let (out_tx, mut out_rx) = tokio_mpsc::unbounded_channel::<WsOutCmd>();
        ws_out_map().lock().unwrap().insert(ws_id, out_tx);
        let event_tx = EVENT_LOOP.with(|el| {
            let mut el = el.borrow_mut();
            el.inc_net();
            el.sender()
        });

        net_runtime_spawn(async move {
            let connector = match tls_config() {
                Ok(cfg) => Some(Connector::Rustls(cfg)),
                Err(e) => {
                    let _ = event_tx.send(HostEvent::Ws(WsEvent::Error { id: ws_id, message: e }));
                    let _ = event_tx.send(HostEvent::Ws(WsEvent::Close {
                        id: ws_id,
                        code: 1006,
                        reason: String::new(),
                        was_clean: false,
                    }));
                    return;
                }
            };
            let conn = connect_async_tls_with_config(&url, None, false, connector).await;
            let (ws_stream, resp) = match conn {
                Ok(v) => v,
                Err(e) => {
                    let _ = event_tx.send(HostEvent::Ws(WsEvent::Error {
                        id: ws_id,
                        message: format!("WebSocket connect failed: {e}"),
                    }));
                    let _ = event_tx.send(HostEvent::Ws(WsEvent::Close {
                        id: ws_id,
                        code: 1006,
                        reason: String::new(),
                        was_clean: false,
                    }));
                    return;
                }
            };
            let protocol = resp
                .headers()
                .get("sec-websocket-protocol")
                .and_then(|v| v.to_str().ok())
                .unwrap_or("")
                .to_string();
            if event_tx
                .send(HostEvent::Ws(WsEvent::Open { id: ws_id, protocol }))
                .is_err()
            {
                return;
            }

            let (mut write, mut read) = ws_stream.split();
            loop {
                tokio::select! {
                    cmd = out_rx.recv() => {
                        match cmd {
                            Some(WsOutCmd::Text(t)) => {
                                if write.send(Message::Text(t.into())).await.is_err() {
                                    break;
                                }
                            }
                            Some(WsOutCmd::Binary(b)) => {
                                if write.send(Message::Binary(b.into())).await.is_err() {
                                    break;
                                }
                            }
                            Some(WsOutCmd::Close(code, reason)) => {
                                let frame = CloseFrame {
                                    code: CloseCode::from(code),
                                    reason: reason.into(),
                                };
                                let _ = write.send(Message::Close(Some(frame))).await;
                                let _ = write.close().await;
                                let _ = event_tx.send(HostEvent::Ws(WsEvent::Close {
                                    id: ws_id,
                                    code,
                                    reason: String::new(),
                                    was_clean: true,
                                }));
                                return;
                            }
                            None => break,
                        }
                    }
                    msg = read.next() => {
                        match msg {
                            Some(Ok(Message::Text(t))) => {
                                if event_tx.send(HostEvent::Ws(WsEvent::Text { id: ws_id, text: t.to_string() })).is_err() {
                                    break;
                                }
                            }
                            Some(Ok(Message::Binary(b))) => {
                                if event_tx.send(HostEvent::Ws(WsEvent::Binary { id: ws_id, bytes: b.to_vec() })).is_err() {
                                    break;
                                }
                            }
                            Some(Ok(Message::Ping(p))) => {
                                let _ = write.send(Message::Pong(p)).await;
                            }
                            Some(Ok(Message::Close(cf))) => {
                                let (code, reason) = cf
                                    .map(|f| (u16::from(f.code), f.reason.to_string()))
                                    .unwrap_or((1000, String::new()));
                                let _ = event_tx.send(HostEvent::Ws(WsEvent::Close {
                                    id: ws_id,
                                    code,
                                    reason,
                                    was_clean: true,
                                }));
                                return;
                            }
                            Some(Ok(_)) => {}
                            Some(Err(e)) => {
                                let _ = event_tx.send(HostEvent::Ws(WsEvent::Error {
                                    id: ws_id,
                                    message: format!("WebSocket read error: {e}"),
                                }));
                                break;
                            }
                            None => break,
                        }
                    }
                }
            }
            let _ = event_tx.send(HostEvent::Ws(WsEvent::Close {
                id: ws_id,
                code: 1006,
                reason: String::new(),
                was_clean: false,
            }));
        });
    }

    fn on_send_text(&mut self, ws_id: u64, text: String) {
        if let Some(tx) = ws_out_map().lock().unwrap().get(&ws_id) {
            let _ = tx.send(WsOutCmd::Text(text));
        }
    }

    fn on_send_binary(&mut self, ws_id: u64, bytes: Vec<u8>) {
        if let Some(tx) = ws_out_map().lock().unwrap().get(&ws_id) {
            let _ = tx.send(WsOutCmd::Binary(bytes));
        }
    }

    fn on_close(&mut self, ws_id: u64, code: u16, reason: String) {
        if let Some(tx) = ws_out_map().lock().unwrap().get(&ws_id) {
            let _ = tx.send(WsOutCmd::Close(code, reason));
        }
    }
}

/// Install `globalThis.WebSocket` and attach the `tokio-tungstenite` host sink.
pub fn install_net_websocket(vm: &mut Vm) -> Result<(), VmError> {
    install_websocket(vm, Some(Box::new(StandaloneWsActions)))
}

/// Re-attach only the `tokio-tungstenite` host sink onto a snapshot-restored VM.
pub fn attach_net_websocket(vm: &Vm) {
    set_websocket_host(vm, Some(Box::new(StandaloneWsActions)));
}

pub fn handle_ws_event(vm: &mut Vm, ev: WsEvent) -> Result<(), VmError> {
    match ev {
        WsEvent::Open { id, protocol } => {
            let _ = ws_deliver_open(vm, id, &protocol, "");
        }
        WsEvent::Text { id, text } => {
            let _ = ws_deliver_text(vm, id, &text);
        }
        WsEvent::Binary { id, bytes } => {
            let _ = ws_deliver_binary(vm, id, &bytes);
        }
        WsEvent::Close {
            id,
            code,
            reason,
            was_clean,
        } => {
            ws_out_map().lock().unwrap().remove(&id);
            EVENT_LOOP.with(|el| el.borrow_mut().dec_net());
            let _ = ws_deliver_close(vm, id, code, &reason, was_clean);
        }
        WsEvent::Error { id, message: _ } => {
            let _ = ws_deliver_error(vm, id);
        }
    }
    Ok(())
}
