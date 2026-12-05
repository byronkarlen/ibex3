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
