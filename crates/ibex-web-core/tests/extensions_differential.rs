//! Differential (Node.js v24) & spec-compliance tests for:
//! - `ArrayBuffer.prototype.slice`
//! - Stateful `TextDecoder.decode(chunk, { stream: true })`
//! - `AbortSignal.timeout(ms)`
//! - Opt-in `CompressionStream` / `DecompressionStream` (`feature = "compression"`)
//! - Opt-in `crypto` / `SubtleCrypto` / `CryptoKey` (`feature = "subtle-crypto"`)
//! - Host-backed streaming `Response` + snapshot live-resource gating (`feature = "web-fetch"`)

use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};
use std::process::Command;

fn run_js(vm: &mut Vm, src: &str) -> String {
    let _ = vm.set_global("__out", ibex_value::Value::UNDEFINED);
    let _ = vm.set_global("__err", ibex_value::Value::UNDEFINED);
    let ibc = compile_source(
        src,
        &CompileOptions {
            filename: "ext_test.js".into(),
            ..CompileOptions::default()
        },
    )
    .expect("compile");
    let _ = vm.run_module(ibc).expect("run_module");
    let _ = vm.drain_microtasks();
    let err = vm.get_global("__err");
    if !err.is_undefined() {
        panic!("JS error: {}", vm.format_value(err));
    }
    let out = vm.get_global("__out");
    vm.format_value(out)
}

fn run_node_v24(script: &str) -> String {
    let out = Command::new("node")
        .arg("--input-type=module")
        .arg("-e")
        .arg(script)
        .output()
        .expect("node v24 must be installed for differential tests");
    assert!(
        out.status.success(),
        "node failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

#[test]
fn array_buffer_slice_and_streaming_text_decoder_match_node_v24() {
    let shared_body = r#"
function runTests() {
    const out = {};

    // 1. ArrayBuffer.prototype.slice
    const ab = new ArrayBuffer(6);
    const u8 = new Uint8Array(ab);
    u8.set([10, 20, 30, 40, 50, 60]);
    const s1 = new Uint8Array(ab.slice(1, 4));
    const s2 = new Uint8Array(ab.slice(-3));
    const s3 = new Uint8Array(ab.slice(2, -1));
    const s4 = new Uint8Array(ab.slice(4, 2));
    const s5 = new Uint8Array(ab.slice(-100, 100));
    s1[0] = 99; // must NOT mutate original
    out.slice = {
        s1: Array.from(s1),
        orig1: u8[1],
        s2: Array.from(s2),
        s3: Array.from(s3),
        s4: Array.from(s4),
        s5: Array.from(s5),
    };

    // 2. Stateful TextDecoder.decode(chunk, { stream: true })
    // Split UTF-8 BOM (EF BB BF) + "café 🚀 — 日本語" 1 byte at a time!
    const bytes = new TextEncoder().encode("café 🚀 — 日本語");
    const withBom = new Uint8Array(3 + bytes.length);
    withBom.set([0xEF, 0xBB, 0xBF], 0);
    withBom.set(bytes, 3);

    const decStrip = new TextDecoder("utf-8");
    let stripped = "";
    for (let i = 0; i < withBom.length; i++) {
        stripped += decStrip.decode(withBom.subarray(i, i + 1), { stream: true });
    }
    stripped += decStrip.decode();

    const decKeep = new TextDecoder("utf-8", { ignoreBOM: true });
    let kept = "";
    for (let i = 0; i < withBom.length; i++) {
        kept += decKeep.decode(withBom.subarray(i, i + 1), { stream: true });
    }
    kept += decKeep.decode();

    // Incomplete trailing sequence flushed at EOF -> U+FFFD
    const decBad = new TextDecoder("utf-8");
    const p1 = decBad.decode(new Uint8Array([0xF0, 0x9F]), { stream: true });
    const p2 = decBad.decode();

    // Fatal mode rejects incomplete trailing sequence and resets state for next decode
    const decFatal = new TextDecoder("utf-8", { fatal: true });
    let fatalName = "";
    try {
        decFatal.decode(new Uint8Array([0xE6, 0x97]), { stream: true });
        decFatal.decode();
    } catch (e) {
        fatalName = e.name;
    }
    const afterFatal = decFatal.decode(new Uint8Array([0x41, 0x42]));

    out.td = {
        stripped,
        keptLen: kept.length,
        keptFirst: kept.charCodeAt(0),
        keptRest: kept.slice(1),
        p1,
        p2Code: p2.charCodeAt(0),
        fatalName,
        afterFatal,
    };

    return JSON.stringify(out);
}
"#;

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    let ibex_out = run_js(
        &mut vm,
        &format!("{shared_body}\nglobalThis.__out = runTests();"),
    );
    let node_out = run_node_v24(&format!("{shared_body}\nconsole.log(runTests());"));
    assert_eq!(ibex_out, node_out);

    // WHATWG WebIDL `[EnforceRange] unsigned long long` throws TypeError for negative/NaN/Infinity
    let timeout_errs = run_js(
        &mut vm,
        r#"
        const errs = [];
        for (const bad of [-1, NaN, Infinity]) {
            try { AbortSignal.timeout(bad); errs.push("ok"); } catch (e) { errs.push(e.name); }
        }
        globalThis.__out = JSON.stringify(errs);
        "#,
    );
    assert_eq!(timeout_errs, r#"["TypeError","TypeError","TypeError"]"#);
}

#[test]
fn abort_signal_timeout_fires_dom_exception_via_timer() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    let out = run_js(
        &mut vm,
        r#"
        const scheduled = [];
        globalThis.setTimeout = (fn, ms) => { scheduled.push({ fn, ms }); return scheduled.length; };
        const sig = AbortSignal.timeout(250);
        let eventFired = false;
        sig.addEventListener("abort", () => { eventFired = true; });
        const before = sig.aborted;
        scheduled[0].fn();
        globalThis.__out = JSON.stringify({
            before,
            delay: scheduled[0].ms,
            after: sig.aborted,
            eventFired,
            reasonName: sig.reason.name,
            isDomExc: sig.reason instanceof DOMException,
        });
        "#,
    );
    assert_eq!(
        out,
        r#"{"before":false,"delay":250,"after":true,"eventFired":true,"reasonName":"TimeoutError","isDomExc":true}"#
    );
}

#[cfg(feature = "compression")]
#[test]
fn compression_streams_cross_compatible_with_node_v24_and_snapshot_gated() {
    let shared_async = r#"
async function runCompression() {
    const out = {};
    const payload = new TextEncoder().encode("Hello Ibex3 Compression Streams! 🚀 ".repeat(64));

    async function pipeAll(stream, chunks) {
        const w = stream.writable.getWriter();
        const r = stream.readable.getReader();
        const outChunks = [];
        const readLoop = (async () => {
            while (true) {
                const { value, done } = await r.read();
                if (done) break;
                outChunks.push(value);
            }
        })();
        for (const c of chunks) {
            await w.write(c);
        }
        await w.close();
        await readLoop;
        let total = 0;
        for (const c of outChunks) total += c.byteLength;
        const merged = new Uint8Array(total);
        let off = 0;
        for (const c of outChunks) { merged.set(c, off); off += c.byteLength; }
        return merged;
    }

    for (const fmt of ["gzip", "deflate", "deflate-raw"]) {
        // Multi-chunk streaming compression
        const inChunks = [
            payload.subarray(0, 17),
            payload.subarray(17, 131),
            payload.subarray(131, 900),
            payload.subarray(900),
        ];
        const comp = await pipeAll(new CompressionStream(fmt), inChunks);
        // Multi-chunk streaming decompression (5-byte slices)
        const decChunks = [];
        for (let i = 0; i < comp.length; i += 5) {
            decChunks.push(comp.subarray(i, Math.min(i + 5, comp.length)));
        }
        const decomp = await pipeAll(new DecompressionStream(fmt), decChunks);
        let matches = decomp.length === payload.length;
        for (let i = 0; matches && i < payload.length; i++) {
            if (decomp[i] !== payload[i]) matches = false;
        }
        const emptyComp = await pipeAll(new CompressionStream(fmt), []);
        const emptyDecomp = await pipeAll(new DecompressionStream(fmt), [emptyComp]);
        out[fmt] = {
            smaller: comp.length < payload.length,
            matches,
            emptyLen: emptyDecomp.length,
        };
    }

    let badFmt = "";
    try { new CompressionStream("brotli-nope"); } catch (e) { badFmt = e.name; }
    out.badFmt = badFmt;
    return JSON.stringify(out);
}
"#;

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install_compression(&mut vm).unwrap();
    let ibex_out = run_js(
        &mut vm,
        &format!(
            "{shared_async}\nrunCompression().then(r => {{ globalThis.__out = r; }}, e => {{ globalThis.__err = String(e && e.stack ? e.stack : e); }});"
        ),
    );
    let node_out = run_node_v24(&format!(
        "{shared_async}\nconsole.log(await runCompression());"
    ));
    assert_eq!(ibex_out, node_out);

    // Cross-implementation wire test: compress in Node.js v24 -> decompress in ibex3!
    let node_gz_hex = run_node_v24(
        r#"
        const cs = new CompressionStream("gzip");
        const w = cs.writable.getWriter();
        const r = cs.readable.getReader();
        const chunks = [];
        const p = (async () => {
            while (true) {
                const { value, done } = await r.read();
                if (done) break;
                chunks.push(value);
            }
        })();
        await w.write(new TextEncoder().encode("Cross-engine gzip payload 🚀"));
        await w.close();
        await p;
        const buf = Buffer.concat(chunks);
        console.log(buf.toString("hex"));
        "#,
    );
    let ibex_decomp = run_js(
        &mut vm,
        &format!(
            r#"
            const hex = "{node_gz_hex}";
            const bytes = new Uint8Array(hex.length / 2);
            for (let i = 0; i < bytes.length; i++) bytes[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
            (async () => {{
                const ds = new DecompressionStream("gzip");
                const w = ds.writable.getWriter();
                const r = ds.readable.getReader();
                const out = [];
                const p = (async () => {{
                    while (true) {{
                        const {{ value, done }} = await r.read();
                        if (done) break;
                        out.push(value);
                    }}
                }})();
                await w.write(bytes);
                await w.close();
                await p;
                const total = out.reduce((a, b) => a + b.byteLength, 0);
                const merged = new Uint8Array(total);
                let off = 0;
                for (const c of out) {{ merged.set(c, off); off += c.byteLength; }}
                globalThis.__out = new TextDecoder().decode(merged);
            }})();
            "#
        ),
    );
    assert_eq!(ibex_decomp, "Cross-engine gzip payload 🚀");

    // Snapshot gate while a CompressionStream is open
    run_js(
        &mut vm,
        "globalThis.__openCs = new CompressionStream('gzip');",
    );
    assert!(
        ibex_vm::save_snapshot(&mut vm).is_err(),
        "snapshot must fail closed while a compression stream is open"
    );
    run_js(
        &mut vm,
        "globalThis.__openCs.writable.abort('cleanup'); globalThis.__openCs = null;",
    );
    assert!(
        ibex_vm::save_snapshot(&mut vm).is_ok(),
        "snapshot must succeed once open compression stream is aborted"
    );
}

#[cfg(feature = "subtle-crypto")]
#[test]
fn subtle_crypto_matches_node_v24_byte_for_byte() {
    let shared_async = r#"
async function runCrypto() {
    const toHex = (buf) => Array.from(new Uint8Array(buf)).map(b => b.toString(16).padStart(2, "0")).join("");
    const enc = new TextEncoder();
    const out = {};

    // 1. Digest SHA-1/256/384/512
    out.digests = {};
    for (const alg of ["SHA-1", "SHA-256", "SHA-384", "SHA-512"]) {
        out.digests[alg] = {
            empty: toHex(await crypto.subtle.digest(alg, new Uint8Array(0))),
            msg: toHex(await crypto.subtle.digest(alg, enc.encode("The quick brown fox jumps over the lazy dog"))),
        };
    }

    // 2. HMAC raw + JWK import/export + sign/verify
    const hmacKeyRaw = enc.encode("super-secret-hmac-key-0123456789");
    const hmacKey = await crypto.subtle.importKey(
        "raw", hmacKeyRaw, { name: "HMAC", hash: "SHA-256" }, true, ["sign", "verify"]
    );
    const hmacSig = await crypto.subtle.sign("HMAC", hmacKey, enc.encode("authenticate-me"));
    const hmacOk = await crypto.subtle.verify("HMAC", hmacKey, hmacSig, enc.encode("authenticate-me"));
    const hmacBad = await crypto.subtle.verify("HMAC", hmacKey, hmacSig, enc.encode("tampered"));
    const hmacJwk = await crypto.subtle.exportKey("jwk", hmacKey);
    const hmacRe = await crypto.subtle.importKey(
        "jwk", hmacJwk, { name: "HMAC", hash: "SHA-256" }, true, ["verify"]
    );
    const hmacReOk = await crypto.subtle.verify("HMAC", hmacRe, hmacSig, enc.encode("authenticate-me"));
    out.hmac = {
        sig: toHex(hmacSig),
        ok: hmacOk,
        bad: hmacBad,
        reOk: hmacReOk,
        jwkKty: hmacJwk.kty,
        jwkAlg: hmacJwk.alg,
        jwkK: hmacJwk.k,
        exportedRaw: toHex(await crypto.subtle.exportKey("raw", hmacKey)),
    };

    // 3. AES-GCM 128 & 256, 12-byte & 16-byte IV, AAD, 128-bit & 96-bit tags, tamper rejection
    const key128 = await crypto.subtle.importKey(
        "raw",
        new Uint8Array([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
        { name: "AES-GCM" },
        true,
        ["encrypt", "decrypt"]
    );
    const iv12 = new Uint8Array([1,2,3,4,5,6,7,8,9,10,11,12]);
    const aad = enc.encode("header-aad-v1");
    const pt = enc.encode("Secret payload for AES-GCM 🚀");
    const ct128 = await crypto.subtle.encrypt(
        { name: "AES-GCM", iv: iv12, additionalData: aad, tagLength: 128 },
        key128,
        pt
    );
    const dec128 = await crypto.subtle.decrypt(
        { name: "AES-GCM", iv: iv12, additionalData: aad, tagLength: 128 },
        key128,
        ct128
    );

    const k256Bytes = new Uint8Array(32);
    for (let i = 0; i < 32; i++) k256Bytes[i] = (i * 7) & 0xff;
    const key256 = await crypto.subtle.importKey(
        "raw",
        k256Bytes,
        { name: "AES-GCM" },
        true,
        ["encrypt", "decrypt"]
    );
    const iv16 = new Uint8Array(16);
    for (let i = 0; i < 16; i++) iv16[i] = 0xA0 + i;
    const ct256 = await crypto.subtle.encrypt(
        { name: "AES-GCM", iv: iv16, additionalData: aad, tagLength: 96 },
        key256,
        pt
    );
    const dec256 = await crypto.subtle.decrypt(
        { name: "AES-GCM", iv: iv16, additionalData: aad, tagLength: 96 },
        key256,
        ct256
    );
    const tampered = new Uint8Array(ct128.slice(0));
    tampered[tampered.length - 1] ^= 1;
    let tamperErr = "";
    try {
        await crypto.subtle.decrypt({ name: "AES-GCM", iv: iv12, additionalData: aad, tagLength: 128 }, key128, tampered);
    } catch (e) {
        tamperErr = e.name;
    }
    const aesJwk = await crypto.subtle.exportKey("jwk", key128);
    out.aesGcm = {
        ct128: toHex(ct128),
        dec128: new TextDecoder().decode(dec128),
        ct256: toHex(ct256),
        dec256: new TextDecoder().decode(dec256),
        tamperErr,
        jwkAlg: aesJwk.alg,
        jwkK: aesJwk.k,
    };

    // 4. PBKDF2 deriveBits & deriveKey
    const pbkdfKey = await crypto.subtle.importKey(
        "raw", enc.encode("password"), "PBKDF2", false, ["deriveBits", "deriveKey"]
    );
    const pbkdfBits = await crypto.subtle.deriveBits(
        { name: "PBKDF2", hash: "SHA-256", salt: enc.encode("salt"), iterations: 1000 },
        pbkdfKey,
        256
    );
    const derivedAes = await crypto.subtle.deriveKey(
        { name: "PBKDF2", hash: "SHA-256", salt: enc.encode("salt"), iterations: 1000 },
        pbkdfKey,
        { name: "AES-GCM", length: 256 },
        true,
        ["encrypt", "decrypt"]
    );
    out.pbkdf2 = {
        bits: toHex(pbkdfBits),
        derivedKeyRaw: toHex(await crypto.subtle.exportKey("raw", derivedAes)),
    };

    // 5. HKDF deriveBits & deriveKey
    const hkdfKey = await crypto.subtle.importKey(
        "raw", enc.encode("input-keying-material"), "HKDF", false, ["deriveBits", "deriveKey"]
    );
    const hkdfBits = await crypto.subtle.deriveBits(
        { name: "HKDF", hash: "SHA-256", salt: enc.encode("hkdf-salt"), info: enc.encode("ctx-v1") },
        hkdfKey,
        336
    );
    out.hkdf = {
        bits: toHex(hkdfBits),
    };

    // 6. Non-extractable key & usage enforcement
    const nonExt = await crypto.subtle.importKey(
        "raw", hmacKeyRaw, { name: "HMAC", hash: "SHA-256" }, false, ["sign"]
    );
    let nonExtErr = "";
    try { await crypto.subtle.exportKey("raw", nonExt); } catch (e) { nonExtErr = e.name; }
    let badUsageErr = "";
    try { await crypto.subtle.verify("HMAC", nonExt, hmacSig, enc.encode("x")); } catch (e) { badUsageErr = e.name; }
    // Note: W3C WebCrypto §14.3.7 specifies "InvalidAccessError" (Chrome/Safari/Firefox/WPT);
    // Node.js v24 has a known legacy typo "InvalidAccessException" for exportKey only.
    out.guards = {
        nonExtInvalidAccess: nonExtErr === "InvalidAccessError" || nonExtErr === "InvalidAccessException",
        badUsageErr,
    };

    // 7. getRandomValues error cases
    let floatErr = "";
    try { crypto.getRandomValues(new Float32Array(4)); } catch (e) { floatErr = e.name; }
    let quotaErr = "";
    try { crypto.getRandomValues(new Uint8Array(65537)); } catch (e) { quotaErr = e.name; }
    out.rng = { floatErr, quotaErr };

    return JSON.stringify(out);
}
"#;

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install_subtle_crypto(&mut vm).unwrap();
    let ibex_out = run_js(
        &mut vm,
        &format!(
            "{shared_async}\nrunCrypto().then(r => {{ globalThis.__out = r; }}, e => {{ globalThis.__err = String(e && e.stack ? e.stack : e); }});"
        ),
    );
    let node_out = run_node_v24(&format!("{shared_async}\nconsole.log(await runCrypto());"));
    assert_eq!(ibex_out, node_out);

    // Also verify randomUUID format + generateKey roundtrip
    let gen_out = run_js(
        &mut vm,
        r#"
        (async () => {
            const u1 = crypto.randomUUID();
            const u2 = crypto.randomUUID();
            const re = /^[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/;
            const k = await crypto.subtle.generateKey({ name: "AES-GCM", length: 256 }, true, ["encrypt", "decrypt"]);
            const iv = crypto.getRandomValues(new Uint8Array(12));
            const ct = await crypto.subtle.encrypt({ name: "AES-GCM", iv }, k, new TextEncoder().encode("hi"));
            const pt = await crypto.subtle.decrypt({ name: "AES-GCM", iv }, k, ct);
            globalThis.__out = JSON.stringify({
                u1Ok: re.test(u1),
                u2Ok: re.test(u2),
                diff: u1 !== u2,
                pt: new TextDecoder().decode(pt),
            });
        })();
        "#,
    );
    assert_eq!(
        gen_out,
        r#"{"u1Ok":true,"u2Ok":true,"diff":true,"pt":"hi"}"#
    );

    // Verify ibex3 throws exact W3C WebCrypto "InvalidAccessError" on non-extractable exportKey
    let w3c_err = run_js(
        &mut vm,
        r#"
        (async () => {
            const k = await crypto.subtle.importKey("raw", new Uint8Array(16), { name: "HMAC", hash: "SHA-256" }, false, ["sign"]);
            try { await crypto.subtle.exportKey("raw", k); globalThis.__out = "ok"; }
            catch (e) { globalThis.__out = `${e.name}:${e instanceof DOMException}`; }
        })();
        "#,
    );
    assert_eq!(w3c_err, "InvalidAccessError:true");

    // Verify per-VM pluggable SubtleCryptoBackend isolation
    struct CustomDigestBackend;
    impl ibex_web_core::SubtleCryptoBackend for CustomDigestBackend {
        fn digest(
            &self,
            _hash: ibex_web_core::HashAlg,
            _data: &[u8],
        ) -> Result<Vec<u8>, ibex_web_core::CryptoError> {
            Ok(vec![0xDE, 0xAD, 0xBE, 0xEF])
        }
        fn hmac_sign(
            &self,
            h: ibex_web_core::HashAlg,
            k: &[u8],
            d: &[u8],
        ) -> Result<Vec<u8>, ibex_web_core::CryptoError> {
            ibex_web_core::PureRustCryptoBackend.hmac_sign(h, k, d)
        }
        fn hmac_verify(
            &self,
            h: ibex_web_core::HashAlg,
            k: &[u8],
            d: &[u8],
            s: &[u8],
        ) -> Result<bool, ibex_web_core::CryptoError> {
            ibex_web_core::PureRustCryptoBackend.hmac_verify(h, k, d, s)
        }
        fn aes_gcm_encrypt(
            &self,
            k: &[u8],
            iv: &[u8],
            a: &[u8],
            p: &[u8],
            t: u32,
        ) -> Result<Vec<u8>, ibex_web_core::CryptoError> {
            ibex_web_core::PureRustCryptoBackend.aes_gcm_encrypt(k, iv, a, p, t)
        }
        fn aes_gcm_decrypt(
            &self,
            k: &[u8],
            iv: &[u8],
            a: &[u8],
            c: &[u8],
            t: u32,
        ) -> Result<Vec<u8>, ibex_web_core::CryptoError> {
            ibex_web_core::PureRustCryptoBackend.aes_gcm_decrypt(k, iv, a, c, t)
        }
        fn pbkdf2_derive_bits(
            &self,
            h: ibex_web_core::HashAlg,
            p: &[u8],
            s: &[u8],
            i: u32,
            b: usize,
        ) -> Result<Vec<u8>, ibex_web_core::CryptoError> {
            ibex_web_core::PureRustCryptoBackend.pbkdf2_derive_bits(h, p, s, i, b)
        }
        fn hkdf_derive_bits(
            &self,
            h: ibex_web_core::HashAlg,
            ikm: &[u8],
            s: &[u8],
            info: &[u8],
            b: usize,
        ) -> Result<Vec<u8>, ibex_web_core::CryptoError> {
            ibex_web_core::PureRustCryptoBackend.hkdf_derive_bits(h, ikm, s, info, b)
        }
    }
    let mut vm_custom = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install_subtle_crypto(&mut vm_custom).unwrap();
    ibex_web_core::set_subtle_crypto_backend(
        &vm_custom,
        Some(std::sync::Arc::new(CustomDigestBackend)),
    );
    let custom_hex = run_js(
        &mut vm_custom,
        r#"
        (async () => {
            const d = await crypto.subtle.digest("SHA-256", new Uint8Array([1, 2, 3]));
            globalThis.__out = Array.from(new Uint8Array(d)).map(b => b.toString(16).padStart(2, "0")).join("");
        })();
        "#,
    );
    assert_eq!(custom_hex, "deadbeef");
    // Original VM still uses PureRustCryptoBackend (zero global cross-contamination!)
    let orig_hex = run_js(
        &mut vm,
        r#"
        (async () => {
            const d = await crypto.subtle.digest("SHA-256", new Uint8Array(0));
            globalThis.__out = Array.from(new Uint8Array(d)).map(b => b.toString(16).padStart(2, "0")).join("");
        })();
        "#,
    );
    assert_eq!(
        orig_hex,
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
}

#[test]
fn typed_array_prototype_es2024_methods_match_node_v24() {
    let shared = r#"
function runTa() {
    const out = {};
    const u8 = new Uint8Array([10, 20, 30, 20, 40]);

    out.at = [u8.at(0), u8.at(-1), u8.at(5), u8.at(-6)];
    out.indexOf = [u8.indexOf(20), u8.indexOf(20, 2), u8.indexOf(20, -2), u8.indexOf(99), u8.indexOf("20")];
    out.lastIndexOf = [u8.lastIndexOf(20), u8.lastIndexOf(20, 2), u8.lastIndexOf(20, -3), u8.lastIndexOf(99)];

    const f64 = new Float64Array([1, -0, NaN, 0, -5, Infinity, -Infinity]);
    out.includes = [
        f64.includes(NaN),
        f64.includes(0),
        f64.includes(-0),
        f64.includes(NaN, 3),
        f64.indexOf(NaN),
    ];

    out.join = [u8.join(), u8.join("-"), u8.join(""), u8.toString()];

    const cw = new Int32Array([1, 2, 3, 4, 5]);
    cw.copyWithin(1, 0, 3); // overlapping forward copy -> [1, 1, 2, 3, 5]
    const cw2 = new Int32Array([1, 2, 3, 4, 5]);
    cw2.copyWithin(0, 2, 5); // overlapping backward copy -> [3, 4, 5, 4, 5]
    out.copyWithin = [Array.from(cw), Array.from(cw2)];

    const rev = new Int32Array([1, 2, 3, 4]);
    rev.reverse();
    out.reverse = Array.from(rev);

    const s1 = new Float64Array([3, NaN, 0, -0, -2, Infinity, -Infinity, 1]);
    s1.sort();
    out.sortDefault = Array.from(s1).map(v => Object.is(v, -0) ? "-0" : String(v));

    const s2 = new Int32Array([10, 2, 30, 5]);
    s2.sort((a, b) => b - a);
    out.sortCustom = Array.from(s2);

    const seen = [];
    u8.forEach(function(v, i) { seen.push(`${i}:${v + this.bias}`); }, { bias: 1 });
    out.forEach = seen;

    const mapped = u8.map((v, i) => v + i);
    out.map = { ctor: mapped instanceof Uint8Array, vals: Array.from(mapped) };

    const filtered = u8.filter(v => v >= 20);
    out.filter = { ctor: filtered instanceof Uint8Array, vals: Array.from(filtered) };

    out.everySome = [
        u8.every(v => v >= 10),
        u8.every(v => v > 10),
        u8.some(v => v === 30),
        u8.some(v => v === 99),
    ];

    out.find = [
        u8.find(v => v > 15),
        u8.findIndex(v => v > 15),
        u8.findLast(v => v === 20),
        u8.findLastIndex(v => v === 20),
        u8.find(v => v > 100),
        u8.findIndex(v => v > 100),
        u8.findLastIndex(v => v > 100),
    ];

    out.reduce = [
        u8.reduce((a, b) => a + b),
        u8.reduce((a, b) => a + b, 100),
        u8.reduceRight((a, b) => `${a},${b}`, "start"),
        new Int32Array([1, 2, 3]).reduceRight((a, b) => a - b),
    ];

    let emptyReduceErr = "";
    try { new Uint8Array(0).reduce((a, b) => a + b); } catch (e) { emptyReduceErr = e.name; }
    out.emptyReduceErr = emptyReduceErr;

    out.iters = {
        keys: Array.from(u8.keys()),
        values: Array.from(u8.values()),
        entries: Array.from(u8.entries()),
    };

    return JSON.stringify(out);
}
"#;
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    let ibex_out = run_js(&mut vm, &format!("{shared}\nglobalThis.__out = runTa();"));
    let node_out = run_node_v24(&format!("{shared}\nconsole.log(runTa());"));
    assert_eq!(ibex_out, node_out);
}

#[test]
fn tier1_only_leaves_compression_and_crypto_undefined() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    let out = run_js(
        &mut vm,
        r#"
        globalThis.__out = JSON.stringify({
            cs: typeof CompressionStream,
            ds: typeof DecompressionStream,
            crypto: typeof crypto,
            subtle: typeof SubtleCrypto,
            key: typeof CryptoKey,
        });
        "#,
    );
    assert_eq!(
        out,
        r#"{"cs":"undefined","ds":"undefined","crypto":"undefined","subtle":"undefined","key":"undefined"}"#
    );
}

#[cfg(all(
    feature = "compression",
    feature = "subtle-crypto",
    feature = "websocket"
))]
#[test]
fn ibs0_snapshot_roundtrip_with_all_five_tiers() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    ibex_web_core::install_web_fetch(&mut vm).unwrap();
    ibex_web_core::install_websocket(&mut vm, None).unwrap();
    ibex_web_core::install_compression(&mut vm).unwrap();
    ibex_web_core::install_subtle_crypto(&mut vm).unwrap();

    let snap = ibex_vm::save_snapshot(&mut vm).expect("snapshot all 5 tiers");
    let mut vm2 =
        Vm::from_snapshot_with_natives(&snap, 64 * 1024 * 1024, ibex_web_core::snapshot_natives())
            .expect("restore all 5 tiers");

    let out = run_js(
        &mut vm2,
        r#"
        (async () => {
            const d = await crypto.subtle.digest("SHA-256", new TextEncoder().encode("snap"));
            const hex = Array.from(new Uint8Array(d)).map(b => b.toString(16).padStart(2, "0")).join("");
            const cs = new CompressionStream("deflate-raw");
            const w = cs.writable.getWriter();
            const r = cs.readable.getReader();
            const p = (async () => {
                const a = [];
                while (true) { const x = await r.read(); if (x.done) break; a.push(x.value); }
                return a.reduce((s, c) => s + c.byteLength, 0);
            })();
            await w.write(new TextEncoder().encode("restored snapshot stream"));
            await w.close();
            const n = await p;
            globalThis.__out = `${hex.slice(0, 12)}:${n > 0}`;
        })();
        "#,
    );
    assert_eq!(out, "1c27324f0137:true");
}

#[cfg(feature = "web-fetch")]
#[test]
fn fetch_seam_json_utf8_bom_headers_blob_stream_and_typed_array_fast_paths() {
    use ibex_web_core::{
        extract_fetch_request, http_stream_deliver_chunk_owned, http_stream_deliver_close,
        make_fetch_response, make_immutable_headers, make_streaming_fetch_response,
    };
    use ibex_web_data::{Headers, HttpResponse, SharedBytes};

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    ibex_web_core::install_web_fetch(&mut vm).unwrap();

    // 1. Direct UTF-8 Response/Request.json(): BOM, double BOM, invalid UTF-8 U+FFFD, empty,
    //    subarray offset, monkey-patched JSON.parse immunity, Blob isolation, header edge cases,
    //    200-item ReadableStream queue compaction, and TypedArray.slice / species / overlapping memmove.
    let js_out = run_js(
        &mut vm,
        r#"
        (async () => {
            // Direct UTF-8 JSON with BOM, Unicode, invalid UTF-8 replacement, and subarray offset
            const bomJson = new Uint8Array([0xEF, 0xBB, 0xBF, ...new TextEncoder().encode('{"ok":"café 🚀"}')]);
            const rBom = new Response(bomJson);
            const dBom = await rBom.json();

            const rawSub = new Uint8Array([0, 0, ...new TextEncoder().encode('[1,2,3]'), 0, 0]).subarray(2, 9);
            const dSub = await new Response(rawSub).json();

            // Invalid UTF-8 inside JSON string -> U+FFFD per WHATWG Fetch
            const invalidUtf8 = new Uint8Array([0x22, 0x61, 0xFF, 0x62, 0x22]);
            const dInv = await new Response(invalidUtf8).json();

            // Double BOM and empty body must throw SyntaxError
            let dblBomErr = "NONE";
            try { await new Response(new Uint8Array([0xEF, 0xBB, 0xBF, 0xEF, 0xBB, 0xBF, 0x7B, 0x7D])).json(); }
            catch (e) { dblBomErr = e.name; }
            let emptyErr = "NONE";
            try { await new Response(null).json(); } catch (e) { emptyErr = e.name; }

            // Response.json() static helper + 204 null-body rejection
            const rStatic = Response.json({ x: 42 });
            const dStatic = await rStatic.json();
            let nullBodyErr = "NONE";
            try { Response.json({ x: 1 }, { status: 204 }); } catch (e) { nullBodyErr = e.name; }

            // Request.json() & Request body snapshot isolation
            const srcReqBuf = new Uint8Array(new TextEncoder().encode('{"k":7}'));
            const req1 = new Request("https://example.test/api", { method: "POST", body: srcReqBuf });
            srcReqBuf[0] = 0x58; // mutate caller buffer after construction
            const dReq = await req1.json();

            // Blob single-part isolation & slice isolation
            const bSrc = new Uint8Array([10, 20, 30, 40, 50]);
            const b1 = new Blob([bSrc], { type: "TEXT/PLAIN" });
            bSrc[0] = 99;
            const b2 = new Blob([b1]);
            const bSlice = b2.slice(1, 4, "APPLICATION/JSON");
            const bOut = await bSlice.bytes();
            bOut[0] = 77;
            const bCheck = Array.from(await bSlice.bytes());
            const b1First = (await b1.bytes())[0];

            // Headers fast-path validation: lowercase, mixed-case, >128-byte name, Latin-1 trim, invalid rejection
            const longName = "X-" + "A".repeat(140);
            const h = new Headers([
                ["Content-Type", "  application/json  "],
                ["x-latin1", "  café  "],
                ["x-latin1-clean", "café"],
                [longName, "ok"],
            ]);
            let badNameErr = "NONE";
            try { h.get("bad name"); } catch (e) { badNameErr = e.name; }
            let badValErr = "NONE";
            try { h.append("x-bad", "a\nb"); } catch (e) { badValErr = e.name; }
            let nonByteErr = "NONE";
            try { h.append("x-wide", "ok\u0100"); } catch (e) { nonByteErr = e.name; }
            const hClone = new Headers(h);

            // 200-item ReadableStream (default + byte) to exercise O(1) queue compaction (head >= 64)
            const rsDef = new ReadableStream({
                start(c) {
                    for (let i = 0; i < 200; i++) c.enqueue(i);
                    c.close();
                }
            }, { highWaterMark: 256 });
            const rdrDef = rsDef.getReader();
            let defSum = 0;
            while (true) {
                const { done, value } = await rdrDef.read();
                if (done) break;
                defSum += value;
            }

            const rsByte = new ReadableStream({
                type: "bytes",
                start(c) {
                    for (let i = 0; i < 150; i++) c.enqueue(new Uint8Array([i & 0xff, (i + 1) & 0xff]));
                    c.close();
                }
            }, { highWaterMark: 1024 });
            const byteResp = new Response(rsByte);
            const byteAll = await byteResp.bytes();

            // TypedArray.prototype.slice / new TypedArray(ta) / .with() fast-paths + species edge cases
            const u8 = new Uint8Array([1, 2, 3, 4, 5, 6, 7, 8]);
            const u8Sub = u8.subarray(2, 6);
            const u8Sliced = Array.from(u8Sub.slice(1, 3));
            const u8Ctor = Array.from(new Uint8Array(u8Sub));
            const u8With = Array.from(u8Sub.with(2, 99));
            const bi = new BigInt64Array([10n, -20n, 30n, 40n]);
            const biSlice = Array.from(bi.slice(1, 3), (x) => Number(x));

            // Custom Symbol.species returning a different TypedArray kind AND overlapping same-buffer view
            class DiffSpecies extends Uint8Array {
                static get [Symbol.species]() { return Int16Array; }
            }
            const ds = new DiffSpecies([5, 6, 7]);
            const dsOut = ds.slice(1);
            const overlapBuf = new ArrayBuffer(8);
            const overlapSrc = new Uint8Array(overlapBuf);
            overlapSrc.set([1, 2, 3, 4, 5, 6, 7, 8]);
            overlapSrc.constructor = { [Symbol.species]: function(len) { return new Uint8Array(overlapBuf, 2, len); } };
            const ovOut = Array.from(overlapSrc.slice(0, 4));

            globalThis.__out = JSON.stringify({
                dBom: dBom.ok,
                dSub,
                dInvCodes: [dInv.charCodeAt(0), dInv.charCodeAt(1), dInv.charCodeAt(2)],
                dblBomErr,
                emptyErr,
                dStatic: dStatic.x,
                nullBodyErr,
                dReq: dReq.k,
                bType: b1.type,
                bSliceType: bSlice.type,
                b1First,
                bCheck,
                hCt: hClone.get("content-type"),
                hLat: hClone.get("x-latin1"),
                hLatClean: hClone.get("x-latin1-clean"),
                hLong: hClone.get(longName),
                badNameErr,
                badValErr,
                nonByteErr,
                defSum,
                byteLen: byteAll.byteLength,
                byteLast: [byteAll[298], byteAll[299]],
                u8Sliced,
                u8Ctor,
                u8With,
                biSlice,
                dsKind: dsOut instanceof Int16Array,
                dsVals: Array.from(dsOut),
                ovOut,
            });
        })();
        "#,
    );
    assert_eq!(
        js_out,
        r#"{"dBom":"café 🚀","dSub":[1,2,3],"dInvCodes":[97,65533,98],"dblBomErr":"SyntaxError","emptyErr":"SyntaxError","dStatic":42,"nullBodyErr":"TypeError","dReq":7,"bType":"text/plain","bSliceType":"application/json","b1First":10,"bCheck":[20,30,40],"hCt":"application/json","hLat":"café","hLatClean":"café","hLong":"ok","badNameErr":"TypeError","badValErr":"TypeError","nonByteErr":"TypeError","defSum":19900,"byteLen":300,"byteLast":[149,150],"u8Sliced":[4,5],"u8Ctor":[3,4,5,6],"u8With":[3,4,99,6],"biSlice":[-20,30],"dsKind":true,"dsVals":[6,7],"ovOut":[1,2,3,4]}"#
    );

    // 2. Rust bridge: make_immutable_headers validation, extract_fetch_request zero-copy borrow +
    //    post-call mutation isolation, make_fetch_response + clone/blob/json, and owned streaming chunks.
    assert!(make_immutable_headers(&mut vm, &[("bad name".into(), "1".into())]).is_err());
    let ok_hdrs = make_immutable_headers(
        &mut vm,
        &[("X-Custom".into(), "  val  ".into()), ("Set-Cookie".into(), "a=1".into())],
    )
    .expect("valid immutable headers");
    let g = vm.roots.intrinsics.global_obj;
    let a_h = vm.roots.atoms.intern("__immH");
    ibex_vm::object::put_own_prop_unchecked(&mut vm, g, a_h, ok_hdrs).unwrap();

    run_js(
        &mut vm,
        r#"
        globalThis.__postBuf = new Uint8Array([1, 2, 3, 4, 5, 6, 7, 8]);
        globalThis.__postSub = __postBuf.subarray(2, 6);
        globalThis.__postUrl = "https://api.example.test/bin";
        globalThis.__postInit = { method: "POST", headers: { "X-Tag": "t1" }, body: __postSub };
        globalThis.__out = __immH.get("x-custom") + ":" + __immH.getSetCookie().join(",");
        "#,
    );
    let url_v = vm.get_global("__postUrl");
    let init_v = vm.get_global("__postInit");
    let (extracted, _) = extract_fetch_request(&mut vm, &[url_v, init_v]).expect("extract");
    // Mutating JS buffer after extract_fetch_request must not affect extracted SharedBytes!
    run_js(&mut vm, "__postBuf.fill(0); globalThis.__out = 'ok';");
    assert_eq!(
        extracted.body.as_ref().map(|b| b.as_slice()),
        Some(&[3u8, 4, 5, 6][..])
    );

    // Streaming owned chunk delivery -> res.json()
    let mut hdrs = Headers::new();
    hdrs.append("Content-Type", "application/json").unwrap();
    let head = HttpResponse {
        status: 200,
        status_text: "OK".into(),
        url: "https://api.example.test/stream".into(),
        redirected: false,
        headers: hdrs.clone(),
        body: None,
    };
    let s_resp = make_streaming_fetch_response(&mut vm, 77, &head, None).unwrap();
    let a_sr = vm.roots.atoms.intern("__sResp");
    let g = vm.roots.intrinsics.global_obj;
    ibex_vm::object::put_own_prop_unchecked(&mut vm, g, a_sr, s_resp).unwrap();
    run_js(
        &mut vm,
        "globalThis.__sOut = null; __sResp.json().then((d) => { globalThis.__sOut = JSON.stringify(d); }); globalThis.__out = 'started';",
    );
    http_stream_deliver_chunk_owned(&mut vm, 77, b"{\"items\":[".to_vec()).unwrap();
    http_stream_deliver_chunk_owned(&mut vm, 77, b"10,20,30]}".to_vec()).unwrap();
    http_stream_deliver_close(&mut vm, 77).unwrap();
    vm.drain_microtasks().unwrap();
    let s_out = run_js(&mut vm, "globalThis.__out = globalThis.__sOut;");
    assert_eq!(s_out, r#"{"items":[10,20,30]}"#);

    // Buffered make_fetch_response -> clone() + blob() + json() isolation
    let buf_resp = HttpResponse {
        status: 200,
        status_text: "OK".into(),
        url: "https://api.example.test/buf".into(),
        redirected: false,
        headers: hdrs,
        body: Some(SharedBytes::from_static(br#"{"v":123}"#)),
    };
    let b_resp = make_fetch_response(&mut vm, &buf_resp).unwrap();
    let a_br = vm.roots.atoms.intern("__bResp");
    let g = vm.roots.intrinsics.global_obj;
    ibex_vm::object::put_own_prop_unchecked(&mut vm, g, a_br, b_resp).unwrap();
    let buf_out = run_js(
        &mut vm,
        r#"
        (async () => {
            const c1 = __bResp.clone();
            const b = await __bResp.blob();
            const j = await c1.json();
            globalThis.__out = JSON.stringify([b.type, b.size, j.v]);
        })();
        "#,
    );
    assert_eq!(buf_out, r#"["application/json",9,123]"#);
}

#[cfg(all(
    feature = "web-fetch",
    feature = "websocket",
    feature = "compression",
    feature = "subtle-crypto"
))]
#[test]
fn part2_ws_compression_crypto_typed_array_and_text_codec_fast_paths() {
    use ibex_web_core::{
        install_compression, install_subtle_crypto, install_web_fetch, install_websocket,
        ws_deliver_binary_owned, ws_deliver_open, ws_deliver_text,
    };

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    install_web_fetch(&mut vm).unwrap();
    install_websocket(&mut vm, None).unwrap();
    install_compression(&mut vm).unwrap();
    install_subtle_crypto(&mut vm).unwrap();

    // 1. WebSocket cached origin + zero-copy owned binary delivery
    run_js(
        &mut vm,
        r#"
        globalThis.__wsLog = [];
        globalThis.__ws = new WebSocket("wss://ws.example.test:8443/live?x=1");
        __ws.binaryType = "arraybuffer";
        __ws.onmessage = (ev) => {
            if (typeof ev.data === "string") __wsLog.push(["t", ev.origin, ev.data]);
            else __wsLog.push(["b", ev.origin, Array.from(new Uint8Array(ev.data))]);
        };
        globalThis.__out = "ok";
        "#,
    );
    ws_deliver_open(&mut vm, 1, "", "").unwrap();
    ws_deliver_text(&mut vm, 1, "hi").unwrap();
    ws_deliver_binary_owned(&mut vm, 1, vec![7, 8, 9, 10]).unwrap();
    let ws_out = run_js(&mut vm, "globalThis.__out = JSON.stringify(__wsLog);");
    assert_eq!(
        ws_out,
        r#"[["t","wss://ws.example.test:8443","hi"],["b","wss://ws.example.test:8443",[7,8,9,10]]]"#
    );

    // 2. Multi-slice CompressionStream (> 64 KiB) + SubtleCrypto zero-copy DataView/subarray +
    //    TypedArray SIMD search/reverse/sort edge cases + TextEncoder.encodeInto & base64 padding matrix
    let out = run_js(
        &mut vm,
        r#"
        (async () => {
            // CompressionStream > 64 KiB multi-slice roundtrip (exercises single-writer accumulation)
            const big = new Uint8Array(80000);
            for (let i = 0; i < big.length; i++) big[i] = (i * 31 + (i >> 7)) & 0xFF;
            const pipeCodec = async (stream, input) => {
                const w = stream.writable.getWriter();
                const r = stream.readable.getReader();
                const p = (async () => {
                    const chunks = []; let total = 0;
                    while (true) { const x = await r.read(); if (x.done) break; chunks.push(x.value); total += x.value.byteLength; }
                    const m = new Uint8Array(total); let off = 0;
                    for (const c of chunks) { m.set(c, off); off += c.byteLength; }
                    return m;
                })();
                w.write(input);
                w.close();
                return await p;
            };
            const gz = await pipeCodec(new CompressionStream("gzip"), big);
            const gunz = await pipeCodec(new DecompressionStream("gzip"), gz);
            let compExact = gunz.byteLength === big.byteLength;
            for (let i = 0; compExact && i < big.length; i++) if (gunz[i] !== big[i]) compExact = false;

            // SubtleCrypto zero-copy borrow over subarray + DataView + getRandomValues
            const backing = new ArrayBuffer(32);
            new Uint8Array(backing).set([0, 1, 2, 3, 97, 98, 99, 4, 5]);
            const dv = new DataView(backing, 4, 3); // "abc"
            const sha = new Uint8Array(await crypto.subtle.digest("SHA-256", dv));
            const shaHex = Array.from(sha.subarray(0, 4)).map((b) => b.toString(16).padStart(2, "0")).join("");
            const rnd = new Uint8Array(32);
            crypto.getRandomValues(rnd);
            const rndNonZero = rnd.some((b) => b !== 0);

            // TypedArray search (SIMD u8/i8/u16/i16 + i32/f32/f64/BigInt64 + -0/NaN/out-of-range)
            const u8 = new Uint8Array([0, 10, 20, 10, 255]);
            const i8 = new Int8Array([-128, -1, 0, 127, -1]);
            const u16 = new Uint16Array([100, 500, 65535, 500]);
            const i32 = new Int32Array([-100000, 0, 42, -100000]);
            const f32 = new Float32Array([-0, 1.5, NaN, 2.5]);
            const f64 = new Float64Array([-0, 1.5, NaN, 2.5]);
            const bi64 = new BigInt64Array([-9007199254740993n, 0n, 42n, 0n]);
            const searchRes = [
                u8.indexOf(-0), u8.indexOf(10, 2), u8.lastIndexOf(10), u8.indexOf(256), u8.indexOf(1.5), u8.includes(255),
                i8.indexOf(-1), i8.lastIndexOf(-1), i8.indexOf(128),
                u16.indexOf(500), u16.lastIndexOf(500), u16.includes(65535),
                i32.indexOf(-100000, 1), i32.lastIndexOf(-100000, 2),
                f32.indexOf(0), f32.indexOf(NaN), f32.includes(NaN), f32.includes(1.1),
                f64.indexOf(0), f64.indexOf(NaN), f64.includes(NaN),
                bi64.indexOf(0n), bi64.lastIndexOf(0n), bi64.includes(-9007199254740993n), bi64.includes(1n << 80n),
            ];

            // TypedArray reverse / toReversed (including BigInt64Array!)
            const biRev = Array.from(bi64.toReversed(), (x) => x.toString());
            const u8Rev = Array.from(new Uint8Array([1, 2, 3, 4, 5]).reverse());

            // TypedArray sort / toSorted (>256 counting-sort u8 & i8, plus f64 -0 < +0 & NaN last!)
            const bigU8 = new Uint8Array(300);
            const bigI8 = new Int8Array(300);
            for (let i = 0; i < 300; i++) { bigU8[i] = (300 - i) & 255; bigI8[i] = ((i * 73) & 255) - 128; }
            bigU8.sort();
            const i8Sorted = bigI8.toSorted();
            let u8Mono = true, i8Mono = true;
            for (let i = 1; i < 300; i++) {
                if (bigU8[i] < bigU8[i - 1]) u8Mono = false;
                if (i8Sorted[i] < i8Sorted[i - 1]) i8Mono = false;
            }
            const f64Sort = new Float64Array([NaN, 0, -0, -Infinity, 2, -NaN, -1]);
            f64Sort.sort();
            const f64Order = [
                f64Sort[0] === -Infinity,
                f64Sort[1] === -1,
                Object.is(f64Sort[2], -0),
                Object.is(f64Sort[3], 0),
                f64Sort[4] === 2,
                Number.isNaN(f64Sort[5]),
                Number.isNaN(f64Sort[6]),
            ];

            // TextEncoder.encodeInto (ASCII memcpy, Latin-1 2-byte, surrogate pair truncation)
            const enc = new TextEncoder();
            const dstAscii = new Uint8Array(5);
            const eiAscii = enc.encodeInto("abcdef", dstAscii);
            const dstLat = new Uint8Array(4);
            const eiLat = enc.encodeInto("aéb", dstLat);
            const dstSur = new Uint8Array(4);
            const eiSur = enc.encodeInto("A🚀B", dstSur);

            // Base64 forgiving whitespace + strict padding matrix
            const b64Valid = [atob(""), atob("  YQ== \n "), atob("YWI"), atob("YWI="), atob("YWJj"), btoa("café")];
            const b64Bad = ["a", "ab=", "abc==", "a===", "==", "====", "ab=c"].map((s) => {
                try { atob(s); return false; } catch (e) { return e.name === "InvalidCharacterError"; }
            });

            globalThis.__out = JSON.stringify({
                compExact,
                shaHex,
                rndNonZero,
                searchRes,
                biRev,
                u8Rev,
                u8Mono,
                i8Mono,
                f64Order,
                eiAscii: [eiAscii.read, eiAscii.written, Array.from(dstAscii)],
                eiLat: [eiLat.read, eiLat.written, Array.from(dstLat)],
                eiSur: [eiSur.read, eiSur.written, dstSur[0]],
                b64Valid,
                b64Bad,
            });
        })();
        "#,
    );
    assert_eq!(
        out,
        r#"{"compExact":true,"shaHex":"ba7816bf","rndNonZero":true,"searchRes":[0,3,3,-1,-1,true,1,4,-1,1,3,true,3,0,0,-1,true,false,0,-1,true,1,3,true,false],"biRev":["0","42","0","-9007199254740993"],"u8Rev":[5,4,3,2,1],"u8Mono":true,"i8Mono":true,"f64Order":[true,true,true,true,true,true,true],"eiAscii":[5,5,[97,98,99,100,101]],"eiLat":[3,4,[97,195,169,98]],"eiSur":[1,1,65],"b64Valid":["","a","ab","ab","abc","Y2Fm6Q=="],"b64Bad":[true,true,true,true,true,true,true]}"#
    );
}

#[test]
fn part3_dataview_url_crypto_clone_typed_array_and_event_fast_paths() {
    let shared_body = r#"
async function runTests() {
    const out = {};

    // 1. DataView Float32 C fast path, BigInt64/BigUint64, mutated shape, valueOf offset, OOB
    const ab = new ArrayBuffer(32);
    const dv = new DataView(ab, 4, 24);
    dv.setFloat32(0, 1.5, true);
    dv.setFloat32(4, -3.25, false);
    dv.setFloat32(8, NaN, true);
    dv.setBigInt64(12, -9007199254740993n, true);
    const dvMut = new DataView(ab, 4, 24);
    dvMut.extraProp = 123;
    dvMut.setUint32({ valueOf() { return 0; } }, 0x11223344, false);
    let dvOob = false;
    try { dv.getFloat32(22, true); } catch (e) { dvOob = e instanceof RangeError; }
    out.dv = {
        f32be: dv.getFloat32(4, false),
        f32nan: Number.isNaN(dv.getFloat32(8, true)),
        bi64: dv.getBigInt64(12, true).toString(),
        mutU32: dvMut.getUint32(0, false),
        dvOob,
    };

    // 2. URL canonical slicer + lazy searchParams live two-way sync
    const urls = [
        "https://user:pass@api.example.com:8443/v2/items?a=1&b=hello%20world&a=2#sec",
        "https://[::1]:9000/ipv6?x=1",
        "https://example.com/?#",
        "file:///tmp/test.txt",
        "mailto:alice@example.com?subject=hi",
        "blob:https://example.com:8443/550e8400-e29b-41d4-a716-446655440000",
    ].map((raw) => {
        const u = new URL(raw);
        return [u.href, u.origin, u.protocol, u.username, u.password, u.host, u.hostname, u.port, u.pathname, u.search, u.hash];
    });
    const uSync = new URL("https://example.com/p?a=1&b=hello%20world&a=2#h");
    const sp = uSync.searchParams;
    const spBefore = [sp.toString(), sp.size, sp.get("a"), sp.get("b"), sp.get("missing"), sp.has("a", "2"), sp.has("a", "9"), sp.getAll("a")];
    sp.append("c", "x y+z");
    sp.set("a", "99");
    sp.delete("b", "wrong");
    sp.delete("b", "hello world");
    const afterMut = [uSync.href, uSync.search, sp.toString(), sp.size, sp.get("c")];
    uSync.search = "?k=v1&k=v2";
    const afterSearchSet = [sp.toString(), sp.size, sp.getAll("k")];
    const spCopy = new URLSearchParams(sp);
    spCopy.append("z", "1");
    out.url = { urls, spBefore, afterMut, afterSearchSet, spCopy: spCopy.toString(), spOrig: sp.toString() };

    // 3. SubtleCrypto HW HMAC-SHA256, PBKDF2-SHA256, HKDF-SHA256, 4-way GHASH AES-256-GCM
    const rawKey = new Uint8Array(70);
    for (let i = 0; i < rawKey.length; i++) rawKey[i] = (i * 7 + 3) & 255;
    const msg = new Uint8Array(300);
    for (let i = 0; i < msg.length; i++) msg[i] = (i * 13 + 5) & 255;
    const hmacKey = await crypto.subtle.importKey("raw", rawKey, { name: "HMAC", hash: "SHA-256" }, false, ["sign", "verify"]);
    const sig = new Uint8Array(await crypto.subtle.sign("HMAC", hmacKey, msg));
    const sigOk = await crypto.subtle.verify("HMAC", hmacKey, sig, msg);
    const pbkdfKey = await crypto.subtle.importKey("raw", rawKey.subarray(0, 16), "PBKDF2", false, ["deriveBits"]);
    const pbkdfOut = new Uint8Array(await crypto.subtle.deriveBits({ name: "PBKDF2", hash: "SHA-256", salt: msg.subarray(0, 16), iterations: 50 }, pbkdfKey, 384));
    const hkdfKey = await crypto.subtle.importKey("raw", rawKey.subarray(0, 32), "HKDF", false, ["deriveBits"]);
    const hkdfOut = new Uint8Array(await crypto.subtle.deriveBits({ name: "HKDF", hash: "SHA-256", salt: msg.subarray(0, 12), info: msg.subarray(12, 32) }, hkdfKey, 512));
    const aesKey = await crypto.subtle.importKey("raw", rawKey.subarray(0, 32), "AES-GCM", false, ["encrypt", "decrypt"]);
    const iv = msg.subarray(0, 12);
    const aad = msg.subarray(12, 95);
    const ct = new Uint8Array(await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: aad }, aesKey, msg));
    const pt = new Uint8Array(await crypto.subtle.decrypt({ name: "AES-GCM", iv, additionalData: aad }, aesKey, ct));
    out.crypto = {
        sigHead: Array.from(sig.subarray(0, 6)),
        sigOk,
        pbkdfHead: Array.from(pbkdfOut.subarray(0, 4)).concat(Array.from(pbkdfOut.subarray(32, 36))),
        hkdfHead: Array.from(hkdfOut.subarray(0, 4)).concat(Array.from(hkdfOut.subarray(60, 64))),
        gcmHead: Array.from(ct.subarray(0, 4)).concat(Array.from(ct.subarray(ct.length - 4))),
        gcmRoundTrip: pt.length === msg.length && pt.every((b, i) => b === msg[i]),
    };

    // 4. structuredClone: subarray offset, DataView offset, PackedDouble identity, >32-node cycle graph
    const subBase = new Uint8Array([10, 20, 30, 40, 50, 60]);
    const sub = subBase.subarray(2, 5);
    const subClone = structuredClone(sub);
    subClone[0] = 99;
    const dvSub = new DataView(subBase.buffer, 1, 4);
    const dvClone = structuredClone(dvSub);
    const pd = [1.5, 2.5, 3.5, 4.5];
    const pdPair = structuredClone([pd, pd]);
    pdPair[0][0] = 99;
    const ring = [];
    for (let i = 0; i < 40; i++) ring.push({ id: i, next: null });
    for (let i = 0; i < 40; i++) ring[i].next = ring[(i + 1) % 40];
    const ringClone = structuredClone(ring);
    out.clone = {
        subOrig: Array.from(sub),
        subClone: Array.from(subClone),
        dvCloneBytes: [dvClone.byteLength, dvClone.getUint8(0), dvClone.getUint8(3)],
        pdShared: pdPair[0] === pdPair[1] && pdPair[1][0] === 99 && pd[0] === 1.5,
        ringOk: ringClone.length === 40 && ringClone[39].next === ringClone[0] && ringClone[0] !== ring[0],
    };

    // 5. TypedArray.from / set(Array) / fill across all kinds + Uint8Clamped round-to-even + custom iterator
    const taSrc = new Uint8Array([5, 10, 15, 20]);
    const taFromSame = Uint8Array.from(taSrc);
    const taFromDiff = Int16Array.from(taSrc);
    const jsNums = [1.5, 2.5, 3.5, -5, 300];
    const f64FromArr = Float64Array.from(jsNums);
    const clampedSet = new Uint8ClampedArray(5);
    clampedSet.set(jsNums);
    const clampedFillEven = new Uint8ClampedArray(3).fill(2.5);
    const clampedFillOdd = new Uint8ClampedArray(3).fill(3.5);
    const f32Fill = new Float32Array(3).fill(1.25);
    const biFill = new BigInt64Array(2).fill(-42n);
    const customArr = [1, 2, 3];
    customArr[Symbol.iterator] = function* () { yield 9; yield 8; };
    const fromCustom = Uint8Array.from(customArr);
    let mixErr = false;
    try { BigInt64Array.from(taSrc); } catch (e) { mixErr = e instanceof TypeError; }
    out.ta = {
        same: Array.from(taFromSame),
        diff: Array.from(taFromDiff),
        f64: Array.from(f64FromArr),
        clampedSet: Array.from(clampedSet),
        clampedFill: [clampedFillEven[0], clampedFillOdd[0]],
        f32Fill: Array.from(f32Fill),
        biFill: Array.from(biFill).map((x) => x.toString()),
        fromCustom: Array.from(fromCustom),
        mixErr,
    };

    // 6. Event bitfield + 1-listener EventTarget + AbortSignal.any
    const ev = new Event("ping", { bubbles: true, cancelable: true, composed: true });
    const et = new EventTarget();
    const log = [];
    et.addEventListener("ping", (e) => {
        log.push([e.isTrusted, e.bubbles, e.cancelable, e.composed, e.eventPhase, e.defaultPrevented]);
        e.preventDefault();
        // Adding a listener during dispatch must NOT fire on the current dispatch (DOM §2.9)
        et.addEventListener("ping", () => log.push("late"));
    });
    const notCanceled = et.dispatchEvent(ev);
    const ac = new AbortController();
    const mid = AbortSignal.any([ac.signal]);
    const leaf = AbortSignal.any([mid]);
    const abortedOrder = [];
    leaf.addEventListener("abort", () => abortedOrder.push("leaf:" + leaf.reason));
    ac.abort("boom");
    out.ev = {
        isTrusted: ev.isTrusted,
        notCanceled,
        phaseAfter: ev.eventPhase,
        defaultPrevented: ev.defaultPrevented,
        log,
        abortedOrder,
    };

    // 7. TextDecoder non-streaming + streaming-to-non-streaming BOM reset
    const dec = new TextDecoder();
    const withBom = new Uint8Array([0xEF, 0xBB, 0xBF, 0x68, 0x69]);
    const ns1 = dec.decode(withBom);
    const ns2 = dec.decode(withBom);
    const st1 = dec.decode(withBom.subarray(0, 4), { stream: true });
    const st2 = dec.decode(withBom); // mid-stream non-stream finalize keeps BOM as U+FEFF, then resets!
    const ns3 = dec.decode(withBom); // reset -> strips BOM again!
    out.td = { ns1, ns2, st1, st2HasBom: st2.charCodeAt(0) === 0xFEFF && st2.slice(1) === "hi", ns3 };

    return JSON.stringify(out);
}
"#;
    let node_out = run_node_v24(&format!("{shared_body}\nconsole.log(await runTests());"));

    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    ibex_web_core::install(&mut vm).expect("install web-core");
    ibex_web_core::install_subtle_crypto(&mut vm).expect("install subtle-crypto");
    let ibex_out = run_js(
        &mut vm,
        &format!("{shared_body}\nrunTests().then(r => {{ globalThis.__out = r; }}).catch(e => {{ globalThis.__err = String(e && e.stack || e); }});"),
    );
    assert_eq!(ibex_out, node_out, "Wave 3 fast paths must match Node.js v24 bit-for-bit!");

    // Also verify WHATWG DOM §2.2 [LegacyUnforgeable] own `isTrusted` getter + >1M TypedArray.from
    let extra = run_js(
        &mut vm,
        r#"
        const e1 = new Event("a");
        const e2 = new Event("b");
        const d1 = Object.getOwnPropertyDescriptor(e1, "isTrusted");
        const d2 = Object.getOwnPropertyDescriptor(e2, "isTrusted");
        let brandErr = false;
        try { d1.get.call({}); } catch (e) { brandErr = e instanceof TypeError; }
        const big = new Uint8Array(1_050_000);
        big[1_049_999] = 77;
        const bigFrom = Uint8Array.from(big);
        globalThis.__out = JSON.stringify([
            d1.get === d2.get,
            d1.enumerable,
            d1.configurable,
            brandErr,
            bigFrom.length,
            bigFrom[1_049_999],
        ]);
        "#,
    );
    assert_eq!(extra, "[true,true,false,true,1050000,77]");
}

#[test]
fn wave4_date_uri_and_ta_join_match_node() {
    let shared_body = r#"
function runWave4() {
    const out = {};
    // 1. Date getters, toISOString, toUTCString, Date.parse, extended years, brand checks
    const ds = [0, 1700000000123, Date.UTC(-1, 0, 1, 2, 3, 4, 5), Date.UTC(10000, 11, 31, 23, 59, 59, 999), NaN];
    out.dates = ds.map((t) => {
        const d = new Date(t);
        let iso = "ERR";
        try { iso = d.toISOString(); } catch (e) { iso = e.name; }
        return [d.getTime(), d.getUTCFullYear(), d.getUTCMonth(), d.getUTCDate(), d.getUTCHours(), iso, d.toUTCString()];
    });
    const dCopy = new Date(new Date(1700000000123));
    const parsed = [Date.parse("2023-11-14T22:13:20.123Z"), Date.parse("Tue, 14 Nov 2023 22:13:20 GMT"), new Date("2023-11-14T22:13:20.123Z").getTime()];
    let brand1 = false, brand2 = false;
    try { Date.prototype.getTime.call({}); } catch (e) { brand1 = e instanceof TypeError; }
    try { Object.create(new Date(0)).getTime(); } catch (e) { brand2 = e instanceof TypeError; }
    out.dateExtra = { copy: dCopy.getTime(), parsed, brand1, brand2 };

    // 2. encodeURI / decodeURI / encodeURIComponent / decodeURIComponent
    const clean = "https://example.com/a-b_c.d!e~f*g'h(i)j?k=1&m=2#frag";
    const mixed = "hi world! a/b?c=1&d=2#3 + café 🚀";
    const uriErrs = ["%", "%2", "%ZZ", "%C0%AF", "%E0%80%80", "%F4%90%80%80"].map((s) => {
        try { decodeURIComponent(s); return "ok"; } catch (e) { return e.name; }
    });
    let loneSurr = "ok";
    try { encodeURIComponent("\uD800"); } catch (e) { loneSurr = e.name; }
    out.uri = {
        cleanEnc: encodeURI(clean), cleanDec: decodeURI(clean),
        compEnc: encodeURIComponent(mixed), compDec: decodeURIComponent(encodeURIComponent(mixed)),
        fullEnc: encodeURI(mixed), fullDec: decodeURI(encodeURI(mixed)),
        decUriPreservesReserved: decodeURI("%2F%3F%23%20%C3%A9"),
        uriErrs, loneSurr,
    };

    // 3. TypedArray.prototype.join across all 11 kinds + edge floats + non-ASCII sep + detach during sep.toString
    let emptySepRan = false;
    const emptyRes = new Uint8Array(0).join({ toString() { emptySepRan = true; return "|"; } });
    const detTa = new Uint8Array([1, 2, 3, 4]);
    const detRes = detTa.join({ toString() { detTa.buffer.transfer(); return "-"; } });
    const rab = new ArrayBuffer(4, { maxByteLength: 8 });
    const rabTa = new Uint8Array(rab);
    rabTa.set([10, 20, 30, 40]);
    const rabRes = rabTa.join({ toString() { rab.resize(2); return ","; } });
    out.taJoin = {
        u8: new Uint8Array([0, 9, 10, 99, 100, 255]).join(),
        i8: new Int8Array([-128, -1, 0, 127]).join("|"),
        u8c: new Uint8ClampedArray([0, 255]).join("—"),
        i16: new Int16Array([-32768, 0, 32767]).join(),
        u16: new Uint16Array([0, 65535]).join(),
        i32: new Int32Array([-2147483648, 0, 2147483647]).join(),
        u32: new Uint32Array([0, 4294967295]).join(),
        f32: new Float32Array([-0, 0, 1.5, NaN, Infinity, -Infinity]).join(),
        f64: new Float64Array([-0, 0, 0.125, 1e20, 1e21, 1e-6, 1e-7, NaN, Infinity, -Infinity]).join(),
        bi64: new BigInt64Array([-9223372036854775808n, 0n, 9223372036854775807n]).join(),
        bu64: new BigUint64Array([0n, 9223372036854775807n, 18446744073709551615n]).join(),
        emptyRes, emptySepRan, detRes, rabRes,
    };
    return JSON.stringify(out);
}
"#;
    let node_out = run_node_v24(&format!("{shared_body}\nconsole.log(runWave4());"));
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    ibex_web_core::install(&mut vm).expect("install web-core");
    let ibex_out = run_js(&mut vm, &format!("{shared_body}\nglobalThis.__out = runWave4();"));
    assert_eq!(ibex_out, node_out, "Wave 4 fast paths must match Node.js v24 bit-for-bit!");
}
