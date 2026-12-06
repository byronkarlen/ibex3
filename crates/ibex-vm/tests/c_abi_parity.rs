//! C↔Rust ABI parity lockstep test for `crates/ibex-vm/src/dispatch_abi.h`.
//!
//! Compiles a test-only C probe directly against `crates/ibex-vm/src/dispatch_abi.h` (zero edits
//! to production `dispatch*.c` or `dispatch_abi.h`) and proves:
//! 1. **Compile-time `_Static_assert` parity:** every NaN-box `Value`, `SmallValue`, and EPT
//!    macro in `dispatch_abi.h` equals the exact Verus-verified Rust constant in
//!    `ibex_value::value_core` and `ibex_heap::ept_core` bit-for-bit.
//! 2. **Runtime differential parity for inline C EPT resolvers:** `ept_resolve`,
//!    `ept_resolve_buffer_ro`, `ept_resolve_buffer_rw`, `ept_resolve_typed_array_ro`, and
//!    `ept_resolve_typed_array_rw` in `dispatch_abi.h` match Verus-verified Rust
//!    `ExternalPointerTable` across null/gen-0/OOB/wrong-kind/RO-fail-closed/stale-gen/
//!    borrowed-arena/TypedArray-offset-overflow vectors.
//! 3. **Runtime differential parity for inline C `pack_sv_noalloc` & `unpack_sv`:** matches
//!    Verus-verified `ibex_value::{Value, SmallValue}` across `±0.0`, `NaN`, `SMI_MIN..=SMI_MAX`
//!    boundaries, aligned/unaligned pointers, symbols, host caps, and immediates.
//!
//! @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — C/Rust EPT & Value ABI lockstep

use ibex_heap::ept_core::{
    EPT_ARENA_BIT, EPT_GEN_MASK, EPT_GEN_SHIFT, EPT_INDEX_MASK, EPT_KIND_BIGINT, EPT_KIND_BUFFER,
    EPT_KIND_BUFFER_RO, EPT_KIND_BUFFER_SHARED, EPT_KIND_EMPTY, EPT_KIND_STRING,
};
use ibex_heap::{EptEntry, ExternalPointerTable};
use ibex_value::value_core::{
    CANONICAL_NAN_BITS, ETAG_BOOL, ETAG_EMPTY, ETAG_HOST_CAP, ETAG_MASK, ETAG_NULL, ETAG_SYMBOL,
    ETAG_UNDEFINED, FIRST_TAG_BITS, MAX_SMALL_ID, PTAG_BIGINT, PTAG_CELL, PTAG_MASK, PTAG_OBJECT,
    PTAG_STRING, SMI_MAX, SMI_MIN, STAG_BIGINT, STAG_BOXED_DOUBLE, STAG_CELL, STAG_IMMEDIATE,
    STAG_MASK, STAG_OBJECT, STAG_SMI, STAG_STRING, STAG_SYM_OR_CAP,
};
use ibex_value::{HeapPtr32, HostCap, SmallValue, SymbolId, Value};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn compile_c_probe(c_src: &str, name: &str) -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let src_dir = manifest_dir.join("src");
    let tmp = std::env::temp_dir().join(format!(
        "ibex_c_abi_parity_{name}_{}",
        std::process::id()
    ));
    let c_path = tmp.with_extension("c");
    let bin_path = tmp.with_extension("bin");
    std::fs::write(&c_path, c_src).expect("write temporary C parity probe");

    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let output = Command::new(&cc)
        .arg("-std=c11")
        .arg("-O2")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Wno-unused-function")
        .arg("-I")
        .arg(&src_dir)
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .arg("-lm")
        .output()
        .expect("invoke C compiler for dispatch_abi.h parity probe");

    let _ = std::fs::remove_file(&c_path);
    assert!(
        output.status.success(),
        "C parity probe failed to compile ({cc}):\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    bin_path
}

#[test]
fn dispatch_abi_h_constants_and_ept_value_helpers_match_verified_rust_cores() {
    let c_src = format!(
        r#"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "dispatch_abi.h"

/* 1. Compile-time _Static_assert parity against Verus-verified Rust value_core & ept_core. */
_Static_assert(CANONICAL_NAN_BITS == UINT64_C({CANONICAL_NAN_BITS}), "CANONICAL_NAN_BITS drift");
_Static_assert(FIRST_TAG_BITS     == UINT64_C({FIRST_TAG_BITS}),     "FIRST_TAG_BITS drift");
_Static_assert(ETAG_EMPTY         == UINT64_C({ETAG_EMPTY}),         "ETAG_EMPTY drift");
_Static_assert(ETAG_UNDEFINED     == UINT64_C({ETAG_UNDEFINED}),     "ETAG_UNDEFINED drift");
_Static_assert(ETAG_NULL          == UINT64_C({ETAG_NULL}),          "ETAG_NULL drift");
_Static_assert(ETAG_BOOL          == UINT64_C({ETAG_BOOL}),          "ETAG_BOOL drift");
_Static_assert(ETAG_SYMBOL        == UINT64_C({ETAG_SYMBOL}),        "ETAG_SYMBOL drift");
_Static_assert(ETAG_HOST_CAP      == UINT64_C({ETAG_HOST_CAP}),      "ETAG_HOST_CAP drift");
_Static_assert(ETAG_MASK          == UINT64_C({ETAG_MASK}),          "ETAG_MASK drift");
_Static_assert(PTAG_STRING        == UINT64_C({PTAG_STRING}),        "PTAG_STRING drift");
_Static_assert(PTAG_BIGINT        == UINT64_C({PTAG_BIGINT}),        "PTAG_BIGINT drift");
_Static_assert(PTAG_OBJECT        == UINT64_C({PTAG_OBJECT}),        "PTAG_OBJECT drift");
_Static_assert(PTAG_CELL          == UINT64_C({PTAG_CELL}),          "PTAG_CELL drift");
_Static_assert(PTAG_MASK          == UINT64_C({PTAG_MASK}),          "PTAG_MASK drift");

_Static_assert(STAG_MASK          == {STAG_MASK}u,          "STAG_MASK drift");
_Static_assert(STAG_OBJECT        == {STAG_OBJECT}u,        "STAG_OBJECT drift");
_Static_assert(STAG_STRING        == {STAG_STRING}u,        "STAG_STRING drift");
_Static_assert(STAG_BIGINT        == {STAG_BIGINT}u,        "STAG_BIGINT drift");
_Static_assert(STAG_BOXED_DOUBLE  == {STAG_BOXED_DOUBLE}u,  "STAG_BOXED_DOUBLE drift");
_Static_assert(STAG_SMI           == {STAG_SMI}u,           "STAG_SMI drift");
_Static_assert(STAG_CELL          == {STAG_CELL}u,          "STAG_CELL drift");
_Static_assert(STAG_SYM_OR_CAP    == {STAG_SYM_OR_CAP}u,    "STAG_SYM_OR_CAP drift");
_Static_assert(STAG_IMMEDIATE     == {STAG_IMMEDIATE}u,     "STAG_IMMEDIATE drift");

_Static_assert(SV_EMPTY           == {sv_empty}u,     "SV_EMPTY drift");
_Static_assert(SV_UNDEFINED       == {sv_undef}u,     "SV_UNDEFINED drift");
_Static_assert(SV_NULL            == {sv_null}u,      "SV_NULL drift");
_Static_assert(SV_FALSE           == {sv_false}u,     "SV_FALSE drift");
_Static_assert(SV_TRUE            == {sv_true}u,      "SV_TRUE drift");

_Static_assert(EPT_KIND_EMPTY     == {EPT_KIND_EMPTY}u,     "EPT_KIND_EMPTY drift");
_Static_assert(EPT_KIND_STRING    == {EPT_KIND_STRING}u,    "EPT_KIND_STRING drift");
_Static_assert(EPT_KIND_BUFFER    == {EPT_KIND_BUFFER}u,    "EPT_KIND_BUFFER drift");
_Static_assert(EPT_KIND_BIGINT    == {EPT_KIND_BIGINT}u,    "EPT_KIND_BIGINT drift");
_Static_assert(EPT_KIND_BUFFER_RO == {EPT_KIND_BUFFER_RO}u, "EPT_KIND_BUFFER_RO drift");
_Static_assert(EPT_KIND_BUFFER_SHARED == {EPT_KIND_BUFFER_SHARED}u, "EPT_KIND_BUFFER_SHARED drift");
_Static_assert(EPT_ARENA_BIT      == {EPT_ARENA_BIT}u,      "EPT_ARENA_BIT drift");
_Static_assert(EPT_INDEX_MASK     == {EPT_INDEX_MASK}u,     "EPT_INDEX_MASK drift");
_Static_assert(EPT_GEN_SHIFT      == {EPT_GEN_SHIFT}u,      "EPT_GEN_SHIFT drift");
_Static_assert(EPT_GEN_MASK       == {EPT_GEN_MASK}u,       "EPT_GEN_MASK drift");
_Static_assert(sizeof(EptEntry)   == {ept_entry_size}u,     "sizeof(EptEntry) drift");

/* Command protocol on stdin:
 *   G <len>                  : declare GC EPT table entries (followed by <len> lines: <non_null> <byte_len> <tag_flags>)
 *   A <len>                  : declare arena EPT table entries (followed by <len> lines: <non_null> <byte_len> <tag_flags>)
 *   R <handle> <kind>        : ept_resolve -> "<ok> <tag_ptr_idx> <len>"
 *   O <handle>               : ept_resolve_buffer_ro -> "<ok> <tag_ptr_idx> <len>"
 *   W <handle>               : ept_resolve_buffer_rw -> "<ok> <tag_ptr_idx> <len>"
 *   T <handle> <byte_off>    : ept_resolve_typed_array_ro / rw -> "<ok_ro> <avail_ro> <ok_rw> <avail_rw>"
 *   P <val_u64_hex>          : pack_sv_noalloc -> "<ok> <sv_hex>"
 *   U <sv_u32_hex>           : unpack_sv -> "<val_hex>"
 */
static uint8_t dummy_backing[256][16];

int main(void) {{
    EptEntry gc[64];
    EptEntry arena[64];
    VmState vm;
    memset(&vm, 0, sizeof(vm));
    vm.ept_entries = gc;
    vm.arena_ept_entries = arena;

    char cmd[16];
    while (scanf("%15s", cmd) == 1) {{
        if (cmd[0] == 'G') {{
            unsigned n = 0;
            if (scanf("%u", &n) != 1 || n > 64) return 2;
            vm.ept_len = n;
            for (unsigned i = 0; i < n; i++) {{
                unsigned nn = 0, blen = 0, tf = 0;
                if (scanf("%u %u %u", &nn, &blen, &tf) != 3) return 2;
                gc[i].ptr = nn ? &dummy_backing[i][0] : NULL;
                gc[i].byte_len = blen;
                gc[i].tag_flags = tf;
            }}
        }} else if (cmd[0] == 'A') {{
            unsigned n = 0;
            if (scanf("%u", &n) != 1 || n > 64) return 2;
            vm.arena_ept_len = n;
            for (unsigned i = 0; i < n; i++) {{
                unsigned nn = 0, blen = 0, tf = 0;
                if (scanf("%u %u %u", &nn, &blen, &tf) != 3) return 2;
                arena[i].ptr = nn ? &dummy_backing[64 + i][0] : NULL;
                arena[i].byte_len = blen;
                arena[i].tag_flags = tf;
            }}
        }} else if (cmd[0] == 'R') {{
            unsigned h = 0, kind = 0;
            if (scanf("%u %u", &h, &kind) != 2) return 2;
            uint8_t *p = NULL;
            uint32_t l = 0;
            int ok = ept_resolve(&vm, h, kind, &p, &l);
            int slot_id = ok ? (int)((p - &dummy_backing[0][0]) / 16) : -1;
            printf("R %d %d %u\n", ok, slot_id, ok ? l : 0u);
        }} else if (cmd[0] == 'O') {{
            unsigned h = 0;
            if (scanf("%u", &h) != 1) return 2;
            const uint8_t *p = NULL;
            uint32_t l = 0;
            int ok = ept_resolve_buffer_ro(&vm, h, &p, &l);
            int slot_id = ok ? (int)((p - &dummy_backing[0][0]) / 16) : -1;
            printf("O %d %d %u\n", ok, slot_id, ok ? l : 0u);
        }} else if (cmd[0] == 'W') {{
            unsigned h = 0;
            if (scanf("%u", &h) != 1) return 2;
            uint8_t *p = NULL;
            uint32_t l = 0;
            int ok = ept_resolve_buffer_rw(&vm, h, &p, &l);
            int slot_id = ok ? (int)((p - &dummy_backing[0][0]) / 16) : -1;
            printf("W %d %d %u\n", ok, slot_id, ok ? l : 0u);
        }} else if (cmd[0] == 'T') {{
            unsigned h = 0, off = 0;
            if (scanf("%u %u", &h, &off) != 2) return 2;
            uint8_t ta[32];
            memset(ta, 0, sizeof(ta));
            memcpy(ta + 12, &off, 4);
            memcpy(ta + 24, &h, 4);
            const uint8_t *pro = NULL;
            uint8_t *prw = NULL;
            uint32_t aro = 0, arw = 0;
            int ok_ro = ept_resolve_typed_array_ro(&vm, ta, &pro, &aro);
            int ok_rw = ept_resolve_typed_array_rw(&vm, ta, &prw, &arw);
            printf("T %d %u %d %u\n", ok_ro, ok_ro ? aro : 0u, ok_rw, ok_rw ? arw : 0u);
        }} else if (cmd[0] == 'P') {{
            uint64_t v = 0;
            if (scanf("%" SCNx64, &v) != 1) return 2;
            uint32_t sv = 0;
            int ok = pack_sv_noalloc(v, &sv);
            printf("P %d %08x\n", ok, ok ? sv : 0u);
        }} else if (cmd[0] == 'U') {{
            uint32_t sv = 0;
            if (scanf("%x", &sv) != 1) return 2;
            uint64_t v = unpack_sv(NULL, sv);
            printf("U %016" PRIx64 "\n", v);
        }} else {{
            return 3;
        }}
    }}
    return 0;
}}
"#,
        sv_empty = SmallValue::EMPTY.0,
        sv_undef = SmallValue::UNDEFINED.0,
        sv_null = SmallValue::NULL.0,
        sv_false = SmallValue::FALSE.0,
        sv_true = SmallValue::TRUE.0,
        ept_entry_size = core::mem::size_of::<EptEntry>(),
    );

    let bin = compile_c_probe(&c_src, "dispatch_abi");

    // Build a realistic Rust ExternalPointerTable exercising EVERY state transition:
    // - slot 0: writable EPT_KIND_BUFFER (len 16), cleared & recycled once (stale handle h_buf_stale!)
    // - slot 1: read-only EPT_KIND_BUFFER_RO (len 24)
    // - slot 2: EPT_KIND_STRING (len 12)
    // - slot 3: EPT_KIND_BIGINT (len 8)
    // - slot 4: cleared empty slot (non-zero advanced gen, null ptr)
    // - arena 0: owned EPT_KIND_STRING (len 10)
    // - arena 1: borrowed EPT_KIND_STRING -> invalidated by clear_borrowed_arena()
    // - arena 2: owned EPT_KIND_BUFFER_RO (len 20)
    let mut ept = ExternalPointerTable::new();
    let mut backings = [[0u8; 32]; 8];
    let h_buf_stale = ept.set_gc_entry(0, backings[0].as_mut_ptr(), 16, EPT_KIND_BUFFER);
    ept.clear_gc_entry(0);
    let h_buf_live = ept.set_gc_entry(0, backings[0].as_mut_ptr(), 16, EPT_KIND_BUFFER);
    let h_buf_ro = ept.set_gc_entry(1, backings[1].as_mut_ptr(), 24, EPT_KIND_BUFFER_RO);
    let h_buf_shared = ept.set_gc_entry(5, backings[5].as_mut_ptr(), 16, EPT_KIND_BUFFER_SHARED);
    let h_str = ept.set_gc_entry(2, backings[2].as_mut_ptr(), 12, EPT_KIND_STRING);
    let h_bigint = ept.set_gc_entry(3, backings[3].as_mut_ptr(), 8, EPT_KIND_BIGINT);
    let h_cleared = ept.set_gc_entry(4, backings[4].as_mut_ptr(), 4, EPT_KIND_BUFFER);
    ept.clear_gc_entry(4);

    let h_arena_str = ept.push_arena_entry(backings[5].as_ptr(), 10, EPT_KIND_STRING);
    let h_arena_borrowed = ept.push_borrowed_arena_entry(backings[6].as_ptr(), 14, EPT_KIND_STRING);
    let h_arena_ro = ept.push_arena_entry(backings[7].as_ptr(), 20, EPT_KIND_BUFFER_RO);
    ept.clear_borrowed_arena();

    // Serialize exact Rust EptEntry tables to the C probe.
    let (gc_ptr, gc_len) = ept.gc_raw_parts();
    let (ar_ptr, ar_len) = ept.arena_raw_parts();
    let gc_slice = unsafe { core::slice::from_raw_parts(gc_ptr, gc_len as usize) };
    let ar_slice = unsafe { core::slice::from_raw_parts(ar_ptr, ar_len as usize) };

    let mut script = String::new();
    script.push_str(&format!("G {}\n", gc_slice.len()));
    for e in gc_slice {
        script.push_str(&format!(
            "{} {} {}\n",
            u32::from(!e.ptr.is_null()),
            e.byte_len,
            e.tag_flags
        ));
    }
    script.push_str(&format!("A {}\n", ar_slice.len()));
    for e in ar_slice {
        script.push_str(&format!(
            "{} {} {}\n",
            u32::from(!e.ptr.is_null()),
            e.byte_len,
            e.tag_flags
        ));
    }

    let handles = [
        0u32,
        1u32,                       // gen 0 GC handle
        h_buf_stale,                // ABA stale generation
        h_buf_live,                 // live writable buffer
        h_buf_ro,
        h_buf_shared,                   // live read-only buffer
        h_str,                      // live string
        h_bigint,                   // live bigint
        h_cleared,                  // cleared slot handle
        ExternalPointerTable::gc_handle(99, 1), // OOB GC index
        h_arena_str,                // live owned arena string
        h_arena_borrowed,           // GC-invalidated borrowed arena string
        h_arena_ro,                 // live arena RO buffer
        EPT_ARENA_BIT | 99,         // OOB arena index
        u32::MAX,                   // max arena OOB
    ];
    let kinds = [
        EPT_KIND_EMPTY,
        EPT_KIND_STRING,
        EPT_KIND_BUFFER,
        EPT_KIND_BIGINT,
        EPT_KIND_BUFFER_RO,
    ];

    let mut expected_lines: Vec<String> = Vec::new();

    // Query R, O, W across every handle & kind.
    for &h in &handles {
        for &k in &kinds {
            script.push_str(&format!("R {h} {k}\n"));
            let rust_res = ept.resolve(h, k);
            let exp = match rust_res {
                Some((_, len)) => {
                    let slot_id = if (h & EPT_ARENA_BIT) != 0 {
                        64 + (h & !EPT_ARENA_BIT) as i32
                    } else {
                        (h & EPT_INDEX_MASK) as i32
                    };
                    format!("R 1 {slot_id} {len}")
                }
                None => "R 0 -1 0".to_string(),
            };
            expected_lines.push(exp);
        }

        script.push_str(&format!("O {h}\n"));
        let exp_ro = match ept.resolve_buffer_ro(h) {
            Some((_, len)) => {
                let slot_id = if (h & EPT_ARENA_BIT) != 0 {
                    64 + (h & !EPT_ARENA_BIT) as i32
                } else {
                    (h & EPT_INDEX_MASK) as i32
                };
                format!("O 1 {slot_id} {len}")
            }
            None => "O 0 -1 0".to_string(),
        };
        expected_lines.push(exp_ro);

        script.push_str(&format!("W {h}\n"));
        let exp_rw = match ept.resolve_buffer_rw(h) {
            Some((_, len)) => {
                let slot_id = if (h & EPT_ARENA_BIT) != 0 {
                    64 + (h & !EPT_ARENA_BIT) as i32
                } else {
                    (h & EPT_INDEX_MASK) as i32
                };
                format!("W 1 {slot_id} {len}")
            }
            None => "W 0 -1 0".to_string(),
        };
        expected_lines.push(exp_rw);

        // TypedArray RO / RW offset clamping across boundary offsets.
        for &off in &[0u32, 4, 16, 17, 24, 25, u32::MAX] {
            script.push_str(&format!("T {h} {off}\n"));
            let (ok_ro, avail_ro) = match ept.resolve_buffer_ro(h) {
                Some((_, len)) if (off as usize) <= len => (1, len - (off as usize)),
                _ => (0, 0),
            };
            let (ok_rw, avail_rw) = match ept.resolve_buffer_rw(h) {
                Some((_, len)) if (off as usize) <= len => (1, len - (off as usize)),
                _ => (0, 0),
            };
            expected_lines.push(format!("T {ok_ro} {avail_ro} {ok_rw} {avail_rw}"));
        }
    }

    // Differential parity for pack_sv_noalloc against ibex_value::SmallValue::try_pack_inline.
    let pack_values = [
        Value::from_f64(0.0),
        Value::from_f64(-0.0),
        Value::NAN,
        Value::from_f64(f64::INFINITY),
        Value::from_f64(f64::NEG_INFINITY),
        Value::from_f64(1.5),
        Value::from_i32(0),
        Value::from_i32(1),
        Value::from_i32(-1),
        Value::from_i32(SMI_MIN),
        Value::from_i32(SMI_MIN - 1),
        Value::from_i32(SMI_MAX),
        Value::from_i32(SMI_MAX + 1),
        Value::from_object(HeapPtr32::new(64)),
        Value::from_string(HeapPtr32::new(128)),
        Value::from_bigint(HeapPtr32::new(256)),
        Value::from_cell(HeapPtr32::new(512)),
        // Forged unaligned pointer tags must be rejected by pack_sv_noalloc (returns 0):
        Value(PTAG_OBJECT | 3),
        Value(PTAG_STRING | 5),
        Value(PTAG_BIGINT | 1),
        Value(PTAG_CELL | 7),
        Value::EMPTY,
        Value::UNDEFINED,
        Value::NULL,
        Value::FALSE,
        Value::TRUE,
        Value::from_symbol(SymbolId(0)),
        Value::from_symbol(SymbolId(MAX_SMALL_ID)),
        Value::from_host_cap(HostCap(0)),
        Value::from_host_cap(HostCap(MAX_SMALL_ID)),
    ];
    for &v in &pack_values {
        script.push_str(&format!("P {:016x}\n", v.raw()));
        // For forged unaligned pointers, C pack_sv_noalloc rejects cleanly (0); Rust try_pack_inline
        // panics via HeapPtr32::new. Guard unaligned pointer check explicitly!
        let is_unaligned_ptr = v.is_pointer() && v.as_ptr().is_none();
        let exp = if is_unaligned_ptr {
            "P 0 00000000".to_string()
        } else {
            match SmallValue::try_pack_inline(v) {
                Ok(sv) => format!("P 1 {:08x}", sv.0),
                Err(_) => "P 0 00000000".to_string(),
            }
        };
        expected_lines.push(exp);
    }

    // Differential parity for unpack_sv (all non-BoxedDouble SmallValues).
    let unpack_values = [
        SmallValue::EMPTY,
        SmallValue::UNDEFINED,
        SmallValue::NULL,
        SmallValue::FALSE,
        SmallValue::TRUE,
        SmallValue::from_smi(0).unwrap(),
        SmallValue::from_smi(-1).unwrap(),
        SmallValue::from_smi(42).unwrap(),
        SmallValue::from_smi(SMI_MIN).unwrap(),
        SmallValue::from_smi(SMI_MAX).unwrap(),
        SmallValue::from_object(HeapPtr32::new(64)),
        SmallValue::from_string(HeapPtr32::new(128)),
        SmallValue::from_bigint(HeapPtr32::new(256)),
        SmallValue::from_cell(HeapPtr32::new(512)),
        SmallValue::from_symbol(SymbolId(0)),
        SmallValue::from_symbol(SymbolId(MAX_SMALL_ID)),
        SmallValue::from_host_cap(HostCap(0)),
        SmallValue::from_host_cap(HostCap(MAX_SMALL_ID)),
    ];
    for &sv in &unpack_values {
        script.push_str(&format!("U {:08x}\n", sv.0));
        let v = sv.unpack_inline().expect("non-BoxedDouble SmallValue");
        expected_lines.push(format!("U {:016x}", v.raw()));
    }

    let mut child = Command::new(&bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn compiled C dispatch_abi parity probe");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .expect("write parity script to C probe");
    let out = child.wait_with_output().expect("wait for C parity probe");
    let _ = std::fs::remove_file(&bin);

    assert!(
        out.status.success(),
        "C parity probe exited with {:?}: stderr={}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );

    let actual_lines: Vec<String> = String::from_utf8(out.stdout)
        .expect("UTF-8 stdout")
        .lines()
        .map(str::to_string)
        .collect();
    assert_eq!(
        actual_lines.len(),
        expected_lines.len(),
        "C probe output line count mismatch"
    );
    for (idx, (actual, expected)) in actual_lines.iter().zip(expected_lines.iter()).enumerate() {
        assert_eq!(
            actual, expected,
            "C dispatch_abi.h diverged from Verus-verified Rust core on vector #{idx}"
        );
    }
}
