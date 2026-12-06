#![no_main]

use ibex_seam::slab::{SharedBytes, TypedSlab};
use ibex_web_core::url_parser::{ParsedUrl, parse_urlencoded, serialize_urlencoded};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.is_empty() || data.len() > 64 * 1024 {
        return;
    }

    // 1. TypedSlab binary wire decoder (IBSL v1)
    if let Ok(slab) = TypedSlab::from_shared_bytes(SharedBytes::from_slice(data), 1024 * 1024) {
        let _ = slab.string_pool_bytes();
        let _ = slab.string_pool_str();
        for i in 0..slab.row_count().min(16) {
            let _ = slab.row_meta(i);
        }
    }

    // 2. WHATWG URL parser + urlencoded codec
    if let Ok(s) = std::str::from_utf8(data) {
        let pairs = parse_urlencoded(s);
        let _ = serialize_urlencoded(&pairs);

        if let Ok(mut u) = ParsedUrl::parse(s, None) {
            let _ = u.href();
            let _ = u.origin();
            let _ = u.protocol();
            let _ = u.hostname();
            let _ = u.host_str();
            let _ = u.pathname();
            let _ = u.search();
            let _ = u.hash();
            if let Some((a, b)) = s.split_once('\n') {
                let _ = ParsedUrl::parse(a, Some(&u));
                u.set_pathname(b);
                u.set_search(b);
                u.set_hash(b);
                let _ = u.href();
            }
        }
    }
});
