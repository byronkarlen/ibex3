//! Binary `.ibc` AOT bytecode container: builder and zero-copy mmap-able `ModuleView`.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — zero-copy mmap-able .ibc format

use crate::manifest::{
    CapManifest, IBC_FLAG_CAP_MANIFEST, cap_manifest_offset, decode_cap_manifest,
    encode_cap_manifest,
};
use crate::opcode::Opcode;

pub const IBC_MAGIC: [u8; 4] = *b"IBC0";
pub const IBC_VERSION: u16 = 1;
/// Header flag indicating an optional trailing debug source/line section after the function table.
pub const IBC_FLAG_HAS_DEBUG: u16 = 1 << 0;
/// Header flag indicating 12-byte per-function debug entries `(start, count, func_source_file_plus_1)`.
/// When unset with `IBC_FLAG_HAS_DEBUG`, legacy v1 8-byte `(start, count)` entries are used.
///
/// @ref LLP 0005.003#step-0--delete-syntaxnormalize-codegen-round-trip--add-per-function-file-attribution — backward-compatible debug entry stride flag
pub const IBC_FLAG_DEBUG_FUNC_FILE: u16 = 1 << 1;

/// Fixed 64-byte header at offset 0 of every `.ibc` artifact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct IbcHeader {
    pub magic: [u8; 4],
    pub version: u16,
    pub flags: u16,
    pub num_functions: u32,
    pub entry_func: u32,
    pub strings_off: u32,
    pub num_strings: u32,
    pub consts_off: u32,
    pub num_consts: u32,
    pub obj_tmpls_off: u32,
    pub num_obj_tmpls: u32,
    pub arr_tmpls_off: u32,
    pub num_arr_tmpls: u32,
    pub funcs_off: u32,
    pub code_off: u32,
    pub code_len: u32,
    pub exc_off: u32,
    pub num_exc: u32,
}

pub const HEADER_SIZE: usize = 68;

/// Function metadata flags stored in `FunctionMeta::flags`.
///
/// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — class constructor & argc flags
pub const FUNC_FLAG_CLASS_CTOR: u16 = 1 << 0;
pub const FUNC_FLAG_NEEDS_ARGC: u16 = 1 << 1;
pub const FUNC_FLAG_ASYNC: u16 = 1 << 2;
pub const FUNC_FLAG_GENERATOR: u16 = 1 << 3;
pub const FUNC_FLAG_HAS_SPEC_LENGTH: u16 = 1 << 4;
pub const FUNC_FLAG_NON_CONSTRUCTOR: u16 = 1 << 5;
pub const FUNC_FLAG_NO_PROTOTYPE: u16 = 1 << 6;
pub const FUNC_FLAG_DERIVED_CTOR: u16 = 1 << 7;
pub const FUNC_SPEC_LENGTH_SHIFT: u16 = 8;

/// Metadata for one compiled function inside `.ibc` (32 bytes).
#[repr(C)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct FunctionMeta {
    pub code_off: u32,
    pub code_len: u32,
    pub name_str: u32,
    pub exc_start: u32,
    pub exc_count: u16,
    pub num_regs: u16,
    pub num_params: u16,
    pub num_ics: u16,
    pub num_upvalues: u16,
    pub flags: u16,
    /// Optional interned package identifier string ID (`u32::MAX` = unattributed).
    /// Enforced by the `.ibc` verifier and `BuiltinId::HostCapResolve` (`405`).
    pub package_str: u32,
}

pub const FUNC_META_SIZE: usize = 32;

/// Exception handler entry (12 bytes): if throw happens in `[try_start, try_end)`, jump to
/// `handler_pc` and store exception into `exc_reg`.
#[repr(C)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct ExceptionHandler {
    pub try_start: u32,
    pub try_end: u32,
    pub handler_pc: u32,
    pub exc_reg: u16,
    pub pad: u16,
}

pub const EXC_SIZE: usize = 16;

/// Compact bytecode-PC to 1-based `(line, col)` source mapping entry (12 bytes).
#[repr(C)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct LineEntry {
    pub pc: u32,
    pub line: u32,
    pub col: u32,
}

pub const LINE_ENTRY_SIZE: usize = 12;
pub const LEGACY_FUNC_DEBUG_ENTRY_SIZE: usize = 8;
pub const FUNC_DEBUG_ENTRY_SIZE: usize = 12;

/// Constant value stored in literal templates (`NewObjectWithBuffer` / `NewArrayWithBuffer`).
#[derive(Copy, Clone, Debug, PartialEq)]
pub enum LiteralConst {
    Undefined,
    Null,
    Bool(bool),
    F64(f64),
    Str(u32),
}

impl LiteralConst {
    fn encode(&self, out: &mut Vec<u8>) {
        match *self {
            Self::Undefined => {
                out.push(0);
                out.extend_from_slice(&0u64.to_le_bytes());
            }
            Self::Null => {
                out.push(1);
                out.extend_from_slice(&0u64.to_le_bytes());
            }
            Self::Bool(b) => {
                out.push(2);
                out.extend_from_slice(&(b as u64).to_le_bytes());
            }
            Self::F64(n) => {
                out.push(3);
                out.extend_from_slice(&n.to_bits().to_le_bytes());
            }
            Self::Str(id) => {
                out.push(4);
                out.extend_from_slice(&(id as u64).to_le_bytes());
            }
        }
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 9 {
            return None;
        }
        let payload = u64::from_le_bytes(bytes[1..9].try_into().ok()?);
        match bytes[0] {
            0 => Some(Self::Undefined),
            1 => Some(Self::Null),
            2 => Some(Self::Bool(payload != 0)),
            3 => Some(Self::F64(f64::from_bits(payload))),
            4 => Some(Self::Str(payload as u32)),
            _ => None,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum PoolString {
    Ascii(String),
    Utf16(Vec<u16>),
}

/// Decode WTF-8 bytes (UTF-8 possibly containing lone surrogates `U+D800..=U+DFFF`) into UTF-16 code units.
fn decode_wtf8_to_utf16(bytes: &[u8]) -> Vec<u16> {
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        let b0 = bytes[i];
        if b0 < 0x80 {
            out.push(b0 as u16);
            i += 1;
        } else if (b0 & 0xE0) == 0xC0 && i + 1 < bytes.len() {
            let cp = (((b0 & 0x1F) as u32) << 6) | ((bytes[i + 1] & 0x3F) as u32);
            out.push(cp as u16);
            i += 2;
        } else if (b0 & 0xF0) == 0xE0 && i + 2 < bytes.len() {
            let cp = (((b0 & 0x0F) as u32) << 12)
                | (((bytes[i + 1] & 0x3F) as u32) << 6)
                | ((bytes[i + 2] & 0x3F) as u32);
            out.push(cp as u16);
            i += 3;
        } else if (b0 & 0xF8) == 0xF0 && i + 3 < bytes.len() {
            let cp = (((b0 & 0x07) as u32) << 18)
                | (((bytes[i + 1] & 0x3F) as u32) << 12)
                | (((bytes[i + 2] & 0x3F) as u32) << 6)
                | ((bytes[i + 3] & 0x3F) as u32);
            let u = cp.saturating_sub(0x1_0000);
            out.push((0xD800 + (u >> 10)) as u16);
            out.push((0xDC00 + (u & 0x3FF)) as u16);
            i += 4;
        } else {
            out.push(0xFFFD);
            i += 1;
        }
    }
    out
}

/// Fluent builder for constructing a valid `.ibc` module artifact.
#[derive(Default)]
pub struct ModuleBuilder {
    strings: Vec<PoolString>,
    string_map: std::collections::HashMap<PoolString, u32>,
    consts: Vec<f64>,
    obj_tmpls: Vec<Vec<(u32, LiteralConst)>>,
    arr_tmpls: Vec<Vec<LiteralConst>>,
    funcs: Vec<FuncBuild>,
    entry_func: u32,
    source_file: Option<u32>,
    func_lines: Vec<Vec<LineEntry>>,
    func_source_files: Vec<Option<u32>>,
    func_packages: Vec<u32>,
    cap_manifest: Option<CapManifest>,
}

pub struct FuncBuild {
    pub name_str: u32,
    pub num_regs: u16,
    pub num_params: u16,
    pub num_ics: u16,
    pub num_upvalues: u16,
    pub flags: u16,
    pub code: Vec<u8>,
    pub handlers: Vec<ExceptionHandler>,
}

impl ModuleBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn intern_string(&mut self, s: &str) -> u32 {
        let key = if s.is_ascii() {
            PoolString::Ascii(s.to_owned())
        } else {
            PoolString::Utf16(s.encode_utf16().collect())
        };
        if let Some(&id) = self.string_map.get(&key) {
            return id;
        }
        let id = self.strings.len() as u32;
        self.strings.push(key.clone());
        self.string_map.insert(key, id);
        id
    }

    /// Return the ASCII string for pooled string `id`, if it is stored as ASCII.
    pub fn string_ascii(&self, id: u32) -> Option<&str> {
        match self.strings.get(id as usize)? {
            PoolString::Ascii(s) => Some(s.as_str()),
            PoolString::Utf16(_) => None,
        }
    }

    /// Intern a WTF-8 byte slice (such as an Oxc `Wtf8Atom`), preserving lone UTF-16 surrogates.
    pub fn intern_wtf8_bytes(&mut self, wtf8: &[u8]) -> u32 {
        if let Ok(s) = core::str::from_utf8(wtf8) {
            return self.intern_string(s);
        }
        let key = PoolString::Utf16(decode_wtf8_to_utf16(wtf8));
        if let Some(&id) = self.string_map.get(&key) {
            return id;
        }
        let id = self.strings.len() as u32;
        self.strings.push(key.clone());
        self.string_map.insert(key, id);
        id
    }

    pub fn add_const_f64(&mut self, v: f64) -> u16 {
        let bits = v.to_bits();
        if let Some(pos) = self.consts.iter().position(|c| c.to_bits() == bits) {
            return pos as u16;
        }
        let idx = self.consts.len() as u16;
        self.consts.push(v);
        idx
    }

    pub fn add_obj_template(&mut self, entries: Vec<(u32, LiteralConst)>) -> u16 {
        let idx = self.obj_tmpls.len() as u16;
        self.obj_tmpls.push(entries);
        idx
    }

    pub fn obj_template_entries(&self, idx: u16) -> Option<&[(u32, LiteralConst)]> {
        self.obj_tmpls.get(idx as usize).map(Vec::as_slice)
    }

    pub fn is_proto_key_str(&self, str_id: u32) -> bool {
        matches!(
            self.strings.get(str_id as usize),
            Some(PoolString::Ascii(s)) if s == "__proto__"
        )
    }

    pub fn add_arr_template(&mut self, entries: Vec<LiteralConst>) -> u16 {
        let idx = self.arr_tmpls.len() as u16;
        self.arr_tmpls.push(entries);
        idx
    }

    pub fn add_function(&mut self, f: FuncBuild) -> u16 {
        let idx = self.funcs.len() as u16;
        self.funcs.push(f);
        idx
    }

    pub fn num_functions(&self) -> usize {
        self.funcs.len()
    }

    pub fn set_entry(&mut self, fn_id: u32) {
        self.entry_func = fn_id;
    }

    /// Record the source filename for stack traces in the optional `.ibc` debug section.
    pub fn set_source_file(&mut self, filename: &str) -> u32 {
        let id = self.intern_string(filename);
        self.source_file = Some(id);
        id
    }

    /// Attach a sorted `(pc -> line, col)` table for `fn_id` in the optional `.ibc` debug section.
    pub fn set_func_line_table(&mut self, fn_id: u16, mut entries: Vec<LineEntry>) {
        let idx = fn_id as usize;
        if self.func_lines.len() <= idx {
            self.func_lines.resize_with(idx + 1, Vec::new);
        }
        entries.sort_by_key(|e| e.pc);
        self.func_lines[idx] = entries;
    }

    /// Record the source filename for a specific function in the optional `.ibc` debug section.
    ///
    /// @ref LLP 0005.003#step-0--delete-syntaxnormalize-codegen-round-trip--add-per-function-file-attribution — per-function source file attribution
    pub fn set_func_source_file(&mut self, fn_id: u16, filename: &str) -> u32 {
        let id = self.intern_string(filename);
        self.set_func_source_file_id(fn_id, id);
        id
    }

    /// Record an already-interned source filename string ID for `fn_id`.
    pub fn set_func_source_file_id(&mut self, fn_id: u16, str_id: u32) {
        let idx = fn_id as usize;
        if self.func_source_files.len() <= idx {
            self.func_source_files.resize(idx + 1, None);
        }
        self.func_source_files[idx] = Some(str_id);
    }

    /// Record an already-interned package identifier string ID for `fn_id` in `FunctionMeta::package_str`.
    pub fn set_func_package_str(&mut self, fn_id: u16, str_id: u32) {
        let idx = fn_id as usize;
        if self.func_packages.len() <= idx {
            self.func_packages.resize(idx + 1, u32::MAX);
        }
        self.func_packages[idx] = str_id;
    }

    /// Attach a compact `.ibc` `requires` & capability manifest section.
    pub fn set_cap_manifest(&mut self, manifest: CapManifest) {
        self.cap_manifest = Some(manifest);
    }

    /// Add a native profile bitflag to the `.ibc` `requires` section.
    pub fn require_profile(&mut self, profile_bit: u32) {
        self.cap_manifest
            .get_or_insert_with(CapManifest::default)
            .require_profile(profile_bit);
    }

    /// Add a `(package_id, cap_spec)` entry to the `.ibc` capability manifest section.
    pub fn add_capability(&mut self, package_id: impl Into<String>, cap_spec: impl Into<String>) {
        self.cap_manifest
            .get_or_insert_with(CapManifest::default)
            .add_capability(package_id, cap_spec);
    }

    pub fn finish(&self) -> Vec<u8> {
        let mut out = vec![0u8; HEADER_SIZE];

        // 1. String table: directory of (u32 off, u32 byte_len, u8 is_two_byte, u8 pad[3], u32 hash)
        let strings_off = out.len() as u32;
        let dir_start = out.len();
        out.resize(dir_start + self.strings.len() * 16, 0);
        for (i, ps) in self.strings.iter().enumerate() {
            let data_off = out.len() as u32;
            let byte_len: u32;
            let is_two_byte: bool;
            let hash: u32;
            match ps {
                PoolString::Ascii(s) => {
                    is_two_byte = false;
                    hash = fnv1a_str(s);
                    byte_len = s.len() as u32;
                    out.extend_from_slice(s.as_bytes());
                }
                PoolString::Utf16(units) => {
                    is_two_byte = true;
                    // Match `fnv1a_str` for valid UTF-16 strings; hash raw bytes for lone surrogates.
                    let mut h: u32 = 0x811c_9dc5;
                    for &u in units {
                        for b in u.to_le_bytes() {
                            h ^= b as u32;
                            h = h.wrapping_mul(0x0100_0193);
                        }
                    }
                    hash = h;
                    byte_len = (units.len() * 2) as u32;
                    for &u in units {
                        out.extend_from_slice(&u.to_le_bytes());
                    }
                }
            }
            let entry = dir_start + i * 16;
            out[entry..entry + 4].copy_from_slice(&data_off.to_le_bytes());
            out[entry + 4..entry + 8].copy_from_slice(&byte_len.to_le_bytes());
            out[entry + 8] = is_two_byte as u8;
            out[entry + 12..entry + 16].copy_from_slice(&hash.to_le_bytes());
        }
        pad4(&mut out);

        // 2. f64 constant pool (8-byte aligned)
        pad8(&mut out);
        let consts_off = out.len() as u32;
        for &c in &self.consts {
            out.extend_from_slice(&c.to_bits().to_le_bytes());
        }

        // 3. Object literal templates: [u32 offset_table[N], entries...]
        pad4(&mut out);
        let obj_tmpls_off = out.len() as u32;
        let obj_dir = out.len();
        out.resize(obj_dir + self.obj_tmpls.len() * 4, 0);
        for (i, tmpl) in self.obj_tmpls.iter().enumerate() {
            let off = out.len() as u32;
            out[obj_dir + i * 4..obj_dir + i * 4 + 4].copy_from_slice(&off.to_le_bytes());
            out.extend_from_slice(&(tmpl.len() as u16).to_le_bytes());
            for (k, v) in tmpl {
                out.extend_from_slice(&k.to_le_bytes());
                v.encode(&mut out);
            }
        }

        // 4. Array literal templates
        pad4(&mut out);
        let arr_tmpls_off = out.len() as u32;
        let arr_dir = out.len();
        out.resize(arr_dir + self.arr_tmpls.len() * 4, 0);
        for (i, tmpl) in self.arr_tmpls.iter().enumerate() {
            let off = out.len() as u32;
            out[arr_dir + i * 4..arr_dir + i * 4 + 4].copy_from_slice(&off.to_le_bytes());
            out.extend_from_slice(&(tmpl.len() as u32).to_le_bytes());
            for v in tmpl {
                v.encode(&mut out);
            }
        }

        // 5. Exception handlers table
        pad4(&mut out);
        let exc_off = out.len() as u32;
        let mut exc_starts = Vec::with_capacity(self.funcs.len());
        let mut total_exc: u32 = 0;
        for f in &self.funcs {
            exc_starts.push(total_exc);
            for h in &f.handlers {
                out.extend_from_slice(&h.try_start.to_le_bytes());
                out.extend_from_slice(&h.try_end.to_le_bytes());
                out.extend_from_slice(&h.handler_pc.to_le_bytes());
                out.extend_from_slice(&h.exc_reg.to_le_bytes());
                out.extend_from_slice(&0u16.to_le_bytes());
                total_exc += 1;
            }
        }

        // 6. Code section
        let code_off = out.len() as u32;
        let mut code_offs = Vec::with_capacity(self.funcs.len());
        for f in &self.funcs {
            code_offs.push((out.len() as u32) - code_off);
            out.extend_from_slice(&f.code);
        }
        let code_len = (out.len() as u32) - code_off;

        // 7. Function metadata table
        pad4(&mut out);
        let funcs_off = out.len() as u32;
        for (i, f) in self.funcs.iter().enumerate() {
            out.extend_from_slice(&code_offs[i].to_le_bytes());
            out.extend_from_slice(&(f.code.len() as u32).to_le_bytes());
            out.extend_from_slice(&f.name_str.to_le_bytes());
            out.extend_from_slice(&exc_starts[i].to_le_bytes());
            out.extend_from_slice(&(f.handlers.len() as u16).to_le_bytes());
            out.extend_from_slice(&f.num_regs.to_le_bytes());
            out.extend_from_slice(&f.num_params.to_le_bytes());
            out.extend_from_slice(&f.num_ics.to_le_bytes());
            out.extend_from_slice(&f.num_upvalues.to_le_bytes());
            out.extend_from_slice(&f.flags.to_le_bytes());
            let pkg_str = self.func_packages.get(i).copied().unwrap_or(u32::MAX);
            out.extend_from_slice(&pkg_str.to_le_bytes());
        }

        // 8. Optional trailing debug section: [u32 source_file_str, u32 num_entries,
        //    (u32 start, u32 count, u32 func_source_file_plus_1)[num_functions],
        //    LineEntry[num_entries]]
        // @ref LLP 0005.003#step-0--delete-syntaxnormalize-codegen-round-trip--add-per-function-file-attribution — per-function source_file_str in debug section
        let has_debug = self.source_file.is_some()
            || self.func_lines.iter().any(|lines| !lines.is_empty())
            || self.func_source_files.iter().any(Option::is_some);
        let has_cap_manifest = self
            .cap_manifest
            .as_ref()
            .is_some_and(|m| !m.is_empty());
        let mut hdr_flags: u16 = if has_debug {
            IBC_FLAG_HAS_DEBUG | IBC_FLAG_DEBUG_FUNC_FILE
        } else {
            0
        };
        if has_cap_manifest {
            hdr_flags |= IBC_FLAG_CAP_MANIFEST;
        }
        if has_debug {
            let total_entries: u32 = self
                .funcs
                .len()
                .checked_sub(0)
                .map(|n| {
                    (0..n)
                        .map(|i| self.func_lines.get(i).map_or(0, Vec::len) as u32)
                        .sum()
                })
                .unwrap_or(0);
            out.extend_from_slice(&self.source_file.unwrap_or(u32::MAX).to_le_bytes());
            out.extend_from_slice(&total_entries.to_le_bytes());
            let mut cursor: u32 = 0;
            for i in 0..self.funcs.len() {
                let count = self.func_lines.get(i).map_or(0, Vec::len) as u32;
                let fn_src = self
                    .func_source_files
                    .get(i)
                    .copied()
                    .flatten()
                    .map_or(0, |id| id + 1);
                out.extend_from_slice(&cursor.to_le_bytes());
                out.extend_from_slice(&count.to_le_bytes());
                out.extend_from_slice(&fn_src.to_le_bytes());
                cursor += count;
            }
            for i in 0..self.funcs.len() {
                if let Some(lines) = self.func_lines.get(i) {
                    for entry in lines {
                        out.extend_from_slice(&entry.pc.to_le_bytes());
                        out.extend_from_slice(&entry.line.to_le_bytes());
                        out.extend_from_slice(&entry.col.to_le_bytes());
                    }
                }
            }
        }

        // 9. Optional trailing capability & required-profile manifest section.
        if has_cap_manifest && let Some(ref manifest) = self.cap_manifest {
            encode_cap_manifest(manifest, &mut out);
        }

        // Write header at 0
        let mut hdr = Vec::with_capacity(HEADER_SIZE);
        hdr.extend_from_slice(&IBC_MAGIC);
        hdr.extend_from_slice(&IBC_VERSION.to_le_bytes());
        hdr.extend_from_slice(&hdr_flags.to_le_bytes());
        hdr.extend_from_slice(&(self.funcs.len() as u32).to_le_bytes());
        hdr.extend_from_slice(&self.entry_func.to_le_bytes());
        hdr.extend_from_slice(&strings_off.to_le_bytes());
        hdr.extend_from_slice(&(self.strings.len() as u32).to_le_bytes());
        hdr.extend_from_slice(&consts_off.to_le_bytes());
        hdr.extend_from_slice(&(self.consts.len() as u32).to_le_bytes());
        hdr.extend_from_slice(&obj_tmpls_off.to_le_bytes());
        hdr.extend_from_slice(&(self.obj_tmpls.len() as u32).to_le_bytes());
        hdr.extend_from_slice(&arr_tmpls_off.to_le_bytes());
        hdr.extend_from_slice(&(self.arr_tmpls.len() as u32).to_le_bytes());
        hdr.extend_from_slice(&funcs_off.to_le_bytes());
        hdr.extend_from_slice(&code_off.to_le_bytes());
        hdr.extend_from_slice(&code_len.to_le_bytes());
        hdr.extend_from_slice(&exc_off.to_le_bytes());
        hdr.extend_from_slice(&total_exc.to_le_bytes());
        debug_assert_eq!(hdr.len(), HEADER_SIZE);
        out[..HEADER_SIZE].copy_from_slice(&hdr);
        out
    }
}

/// Low-level instruction encoder writing into a function's byte buffer.
#[derive(Default)]
pub struct Emitter {
    code: Vec<u8>,
}

impl Emitter {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn pos(&self) -> usize {
        self.code.len()
    }

    pub fn finish(self) -> Vec<u8> {
        self.code
    }

    pub fn emit0(&mut self, op: Opcode) {
        self.code.push(op as u8);
    }

    pub fn emit_raw(&mut self, bytes: &[u8]) {
        self.code.extend_from_slice(bytes);
    }

    pub fn emit_u8(&mut self, op: Opcode, a: u8) {
        self.code.extend_from_slice(&[op as u8, a]);
    }

    pub fn emit_u8_u8(&mut self, op: Opcode, a: u8, b: u8) {
        self.code.extend_from_slice(&[op as u8, a, b]);
    }

    pub fn emit_u8_i8(&mut self, op: Opcode, a: u8, imm: i8) {
        self.code.extend_from_slice(&[op as u8, a, imm as u8]);
    }

    pub fn emit_u8_u8_u8(&mut self, op: Opcode, a: u8, b: u8, c: u8) {
        self.code.extend_from_slice(&[op as u8, a, b, c]);
    }

    pub fn emit_u8_u8_i8(&mut self, op: Opcode, a: u8, b: u8, imm: i8) {
        self.code.extend_from_slice(&[op as u8, a, b, imm as u8]);
    }

    pub fn emit_u8_u16(&mut self, op: Opcode, a: u8, imm: u16) {
        self.code.push(op as u8);
        self.code.push(a);
        self.code.extend_from_slice(&imm.to_le_bytes());
    }

    pub fn emit_u8_u16_u8(&mut self, op: Opcode, a: u8, imm: u16, c: u8) {
        self.code.push(op as u8);
        self.code.push(a);
        self.code.extend_from_slice(&imm.to_le_bytes());
        self.code.push(c);
    }

    pub fn emit_u8_u8_u16_u8(&mut self, op: Opcode, a: u8, b: u8, imm: u16, c: u8) {
        self.code.push(op as u8);
        self.code.push(a);
        self.code.push(b);
        self.code.extend_from_slice(&imm.to_le_bytes());
        self.code.push(c);
    }

    pub fn emit_u8_i32(&mut self, op: Opcode, a: u8, imm: i32) {
        self.code.push(op as u8);
        self.code.push(a);
        self.code.extend_from_slice(&imm.to_le_bytes());
    }

    pub fn emit_u8_u32(&mut self, op: Opcode, a: u8, imm: u32) {
        self.code.push(op as u8);
        self.code.push(a);
        self.code.extend_from_slice(&imm.to_le_bytes());
    }

    pub fn emit_u8_u16_u8_u8(&mut self, op: Opcode, a: u8, imm: u16, b: u8, c: u8) {
        self.code.push(op as u8);
        self.code.push(a);
        self.code.extend_from_slice(&imm.to_le_bytes());
        self.code.push(b);
        self.code.push(c);
    }

    /// Emit a jump placeholder returning `(inst_start, patch_offset)` for `patch_i16`.
    pub fn emit_jmp(&mut self, op: Opcode) -> (usize, usize) {
        let start = self.code.len();
        self.code.push(op as u8);
        let patch = self.code.len();
        self.code.extend_from_slice(&0i16.to_le_bytes());
        (start, patch)
    }

    pub fn emit_jcond1(&mut self, op: Opcode, a: u8) -> (usize, usize) {
        let start = self.code.len();
        self.code.push(op as u8);
        self.code.push(a);
        let patch = self.code.len();
        self.code.extend_from_slice(&0i16.to_le_bytes());
        (start, patch)
    }

    pub fn emit_jcond2(&mut self, op: Opcode, a: u8, b: u8) -> (usize, usize) {
        let start = self.code.len();
        self.code.push(op as u8);
        self.code.push(a);
        self.code.push(b);
        let patch = self.code.len();
        self.code.extend_from_slice(&0i16.to_le_bytes());
        (start, patch)
    }

    pub fn patch_i16(&mut self, inst_start: usize, patch_off: usize, target: usize) {
        let rel = (target as isize) - (inst_start as isize);
        let rel16 = i16::try_from(rel).expect("jump offset overflows i16");
        self.code[patch_off..patch_off + 2].copy_from_slice(&rel16.to_le_bytes());
    }
}

pub fn fnv1a_str(s: &str) -> u32 {
    let mut h: u32 = 0x811c_9dc5;
    for &b in s.as_bytes() {
        h ^= b as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    h
}

fn pad4(v: &mut Vec<u8>) {
    while !v.len().is_multiple_of(4) {
        v.push(0);
    }
}

fn pad8(v: &mut Vec<u8>) {
    while !v.len().is_multiple_of(8) {
        v.push(0);
    }
}

/// Zero-copy view over a validated `.ibc` byte buffer.
#[derive(Copy, Clone)]
pub struct ModuleView<'a> {
    pub bytes: &'a [u8],
    pub header: IbcHeader,
}

#[derive(Copy, Clone, Debug)]
pub struct StringEntry<'a> {
    pub raw: &'a [u8],
    pub is_two_byte: bool,
    pub hash: u32,
}

impl<'a> ModuleView<'a> {
    pub fn function_meta(&self, id: u32) -> Option<FunctionMeta> {
        if id >= self.header.num_functions {
            return None;
        }
        let off = (self.header.funcs_off as usize) + (id as usize) * FUNC_META_SIZE;
        let b = self.bytes.get(off..off + FUNC_META_SIZE)?;
        Some(FunctionMeta {
            code_off: rd_u32(b, 0),
            code_len: rd_u32(b, 4),
            name_str: rd_u32(b, 8),
            exc_start: rd_u32(b, 12),
            exc_count: rd_u16(b, 16),
            num_regs: rd_u16(b, 18),
            num_params: rd_u16(b, 20),
            num_ics: rd_u16(b, 22),
            num_upvalues: rd_u16(b, 24),
            flags: rd_u16(b, 26),
            package_str: rd_u32(b, 28),
        })
    }

    pub fn function_code(&self, meta: &FunctionMeta) -> Option<&'a [u8]> {
        let rel_end = meta.code_off.checked_add(meta.code_len)?;
        if rel_end > self.header.code_len {
            return None;
        }
        let start = (self.header.code_off as usize).checked_add(meta.code_off as usize)?;
        let end = start.checked_add(meta.code_len as usize)?;
        self.bytes.get(start..end)
    }

    pub fn string_entry(&self, id: u32) -> Option<StringEntry<'a>> {
        if id >= self.header.num_strings {
            return None;
        }
        let off = (self.header.strings_off as usize) + (id as usize) * 16;
        let b = self.bytes.get(off..off + 16)?;
        let data_off = rd_u32(b, 0) as usize;
        let byte_len = rd_u32(b, 4) as usize;
        let is_two_byte = b[8] != 0;
        let hash = rd_u32(b, 12);
        let raw = self.bytes.get(data_off..data_off.checked_add(byte_len)?)?;
        Some(StringEntry {
            raw,
            is_two_byte,
            hash,
        })
    }

    pub fn const_f64(&self, id: u16) -> Option<f64> {
        if (id as u32) >= self.header.num_consts {
            return None;
        }
        let off = (self.header.consts_off as usize) + (id as usize) * 8;
        let b = self.bytes.get(off..off + 8)?;
        Some(f64::from_bits(u64::from_le_bytes(b.try_into().ok()?)))
    }

    /// Zero-allocation structural and string-id bounds validation for an object template.
    pub fn validate_obj_template(&self, id: u16) -> Result<(), &'static str> {
        if (id as u32) >= self.header.num_obj_tmpls {
            return Err("obj_tmpls.entry");
        }
        let dir = (self.header.obj_tmpls_off as usize)
            .checked_add((id as usize) * 4)
            .ok_or("obj_tmpls.entry")?;
        let off = rd_u32(self.bytes.get(dir..dir.checked_add(4).ok_or("obj_tmpls.entry")?).ok_or("obj_tmpls.entry")?, 0) as usize;
        let count = rd_u16(self.bytes.get(off..off.checked_add(2).ok_or("obj_tmpls.entry")?).ok_or("obj_tmpls.entry")?, 0) as usize;
        let end = off.checked_add(2).and_then(|p| p.checked_add(count.checked_mul(13)?)).ok_or("obj_tmpls.entry")?;
        if end > self.bytes.len() {
            return Err("obj_tmpls.entry");
        }
        let mut pos = off + 2;
        let ns = self.header.num_strings;
        for _ in 0..count {
            if rd_u32(self.bytes, pos) >= ns {
                return Err("obj_tmpls.key");
            }
            pos += 4;
            let tag = self.bytes[pos];
            match tag {
                0..=3 => {}
                4 => {
                    if rd_u32(self.bytes, pos + 1) >= ns {
                        return Err("obj_tmpls.str");
                    }
                }
                _ => return Err("obj_tmpls.entry"),
            }
            pos += 9;
        }
        Ok(())
    }

    /// Zero-allocation structural and string-id bounds validation for an array template.
    pub fn validate_arr_template(&self, id: u16) -> Result<(), &'static str> {
        if (id as u32) >= self.header.num_arr_tmpls {
            return Err("arr_tmpls.entry");
        }
        let dir = (self.header.arr_tmpls_off as usize)
            .checked_add((id as usize) * 4)
            .ok_or("arr_tmpls.entry")?;
        let off = rd_u32(self.bytes.get(dir..dir.checked_add(4).ok_or("arr_tmpls.entry")?).ok_or("arr_tmpls.entry")?, 0) as usize;
        let count = rd_u32(self.bytes.get(off..off.checked_add(4).ok_or("arr_tmpls.entry")?).ok_or("arr_tmpls.entry")?, 0) as usize;
        let end = off.checked_add(4).and_then(|p| p.checked_add(count.checked_mul(9)?)).ok_or("arr_tmpls.entry")?;
        if end > self.bytes.len() {
            return Err("arr_tmpls.entry");
        }
        let mut pos = off + 4;
        let ns = self.header.num_strings;
        for _ in 0..count {
            match self.bytes[pos] {
                0..=3 => {}
                4 => {
                    if rd_u32(self.bytes, pos + 1) >= ns {
                        return Err("arr_tmpls.str");
                    }
                }
                _ => return Err("arr_tmpls.entry"),
            }
            pos += 9;
        }
        Ok(())
    }

    pub fn obj_template(&self, id: u16) -> Option<Vec<(u32, LiteralConst)>> {
        if (id as u32) >= self.header.num_obj_tmpls {
            return None;
        }
        let dir = (self.header.obj_tmpls_off as usize).checked_add((id as usize) * 4)?;
        let off = rd_u32(self.bytes.get(dir..dir.checked_add(4)?)?, 0) as usize;
        let count = rd_u16(self.bytes.get(off..off.checked_add(2)?)?, 0) as usize;
        let span = count.checked_mul(13)?;
        let end = off.checked_add(2)?.checked_add(span)?;
        if end > self.bytes.len() {
            return None;
        }
        let mut pos = off + 2;
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            let key = rd_u32(self.bytes.get(pos..pos + 4)?, 0);
            pos += 4;
            let val = LiteralConst::decode(self.bytes.get(pos..pos + 9)?)?;
            pos += 9;
            out.push((key, val));
        }
        Some(out)
    }

    pub fn arr_template(&self, id: u16) -> Option<Vec<LiteralConst>> {
        if (id as u32) >= self.header.num_arr_tmpls {
            return None;
        }
        let dir = (self.header.arr_tmpls_off as usize).checked_add((id as usize) * 4)?;
        let off = rd_u32(self.bytes.get(dir..dir.checked_add(4)?)?, 0) as usize;
        let count = rd_u32(self.bytes.get(off..off.checked_add(4)?)?, 0) as usize;
        let span = count.checked_mul(9)?;
        let end = off.checked_add(4)?.checked_add(span)?;
        if end > self.bytes.len() {
            return None;
        }
        let mut pos = off + 4;
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            let val = LiteralConst::decode(self.bytes.get(pos..pos + 9)?)?;
            pos += 9;
            out.push(val);
        }
        Some(out)
    }

    pub fn exception_handler(&self, idx: u32) -> Option<ExceptionHandler> {
        if idx >= self.header.num_exc {
            return None;
        }
        let off = (self.header.exc_off as usize) + (idx as usize) * EXC_SIZE;
        let b = self.bytes.get(off..off + EXC_SIZE)?;
        Some(ExceptionHandler {
            try_start: rd_u32(b, 0),
            try_end: rd_u32(b, 4),
            handler_pc: rd_u32(b, 8),
            exc_reg: rd_u16(b, 12),
            pad: rd_u16(b, 14),
        })
    }

    /// Decode a module string entry (ASCII or UTF-16LE) into a Rust `String`.
    pub fn string_to_rust(&self, id: u32) -> Option<String> {
        let entry = self.string_entry(id)?;
        if !entry.is_two_byte {
            return Some(String::from_utf8_lossy(entry.raw).into_owned());
        }
        let units: Vec<u16> = entry
            .raw
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&c| u16::from_le_bytes(c))
            .collect();
        Some(String::from_utf16_lossy(&units))
    }

    /// Byte offset of the optional trailing debug section, if `IBC_FLAG_HAS_DEBUG` is set.
    pub fn debug_section_off(&self) -> Option<usize> {
        if (self.header.flags & IBC_FLAG_HAS_DEBUG) == 0 {
            return None;
        }
        let funcs_bytes = (self.header.num_functions as usize).checked_mul(FUNC_META_SIZE)?;
        (self.header.funcs_off as usize).checked_add(funcs_bytes)
    }

    /// Source filename recorded in the optional debug section, if present.
    pub fn debug_source_file(&self) -> Option<String> {
        let off = self.debug_section_off()?;
        let hdr = self.bytes.get(off..off.checked_add(8)?)?;
        let src_id = rd_u32(hdr, 0);
        if src_id == u32::MAX {
            return None;
        }
        self.string_to_rust(src_id)
    }

    /// Per-function debug directory stride: 12 bytes when `IBC_FLAG_DEBUG_FUNC_FILE` is set,
    /// or 8 bytes for legacy v1 `.ibc` modules without per-function source files.
    #[inline]
    pub fn func_debug_entry_size(&self) -> usize {
        if (self.header.flags & IBC_FLAG_DEBUG_FUNC_FILE) != 0 {
            FUNC_DEBUG_ENTRY_SIZE
        } else {
            LEGACY_FUNC_DEBUG_ENTRY_SIZE
        }
    }

    /// Source filename recorded for a specific function in the optional debug section,
    /// falling back to the module-level [`Self::debug_source_file`] if unset (0) or
    /// when reading a legacy v1 image without `IBC_FLAG_DEBUG_FUNC_FILE`.
    ///
    /// @ref LLP 0005.003#step-0--delete-syntaxnormalize-codegen-round-trip--add-per-function-file-attribution — per-function file lookup
    pub fn debug_func_source_file(&self, func_id: u32) -> Option<String> {
        if func_id >= self.header.num_functions {
            return None;
        }
        if (self.header.flags & IBC_FLAG_DEBUG_FUNC_FILE) == 0 {
            return self.debug_source_file();
        }
        let off = self.debug_section_off()?;
        let idx_off = off.checked_add(8)?;
        let fn_idx_off =
            idx_off.checked_add((func_id as usize).checked_mul(FUNC_DEBUG_ENTRY_SIZE)?)?;
        let idx_bytes = self
            .bytes
            .get(fn_idx_off..fn_idx_off.checked_add(FUNC_DEBUG_ENTRY_SIZE)?)?;
        let raw_src = rd_u32(idx_bytes, 8);
        if raw_src == 0 {
            self.debug_source_file()
        } else {
            self.string_to_rust(raw_src - 1)
        }
    }

    /// Look up the 1-based `(line, col)` for `(func_id, pc)` via binary search over the
    /// function's sorted `LineEntry` table (returning the greatest entry with `entry.pc <= pc`).
    pub fn lookup_line(&self, func_id: u32, pc: u32) -> Option<(u32, u32)> {
        if func_id >= self.header.num_functions {
            return None;
        }
        let off = self.debug_section_off()?;
        let hdr = self.bytes.get(off..off.checked_add(8)?)?;
        let num_entries = rd_u32(hdr, 4) as usize;
        let idx_off = off.checked_add(8)?;
        let stride = self.func_debug_entry_size();
        let fn_idx_off = idx_off.checked_add((func_id as usize).checked_mul(stride)?)?;
        let idx_bytes = self.bytes.get(fn_idx_off..fn_idx_off.checked_add(stride)?)?;
        let start = rd_u32(idx_bytes, 0) as usize;
        let count = rd_u32(idx_bytes, 4) as usize;
        if count == 0 || start.checked_add(count)? > num_entries {
            return None;
        }
        let entries_off =
            idx_off.checked_add((self.header.num_functions as usize).checked_mul(stride)?)?;
        let slice_off = entries_off.checked_add(start.checked_mul(LINE_ENTRY_SIZE)?)?;
        let slice_len = count.checked_mul(LINE_ENTRY_SIZE)?;
        let table = self.bytes.get(slice_off..slice_off.checked_add(slice_len)?)?;

        let mut lo = 0usize;
        let mut hi = count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let entry_pc = rd_u32(table, mid * LINE_ENTRY_SIZE);
            if entry_pc <= pc {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo == 0 {
            return None;
        }
        let best = (lo - 1) * LINE_ENTRY_SIZE;
        Some((rd_u32(table, best + 4), rd_u32(table, best + 8)))
    }

    /// Decode the optional trailing `.ibc` `requires` & capability manifest section, if present.
    pub fn cap_manifest(&self) -> Option<CapManifest> {
        let off = cap_manifest_offset(self)?;
        decode_cap_manifest(self.bytes, off)
    }
}

#[inline]
pub(crate) fn rd_u16(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

#[inline]
pub(crate) fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}
