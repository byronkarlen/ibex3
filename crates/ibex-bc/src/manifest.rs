//! Optional trailing `.ibc` `requires` & capability manifest metadata section.
//!
//! Layout when `IBC_FLAG_CAP_MANIFEST` is set in `IbcHeader::flags` (immediately following
//! the optional debug section, or the function metadata table when no debug section exists):
//! - `required_profiles: u32` (LE bitflags)
//! - `num_caps: u32` (LE count)
//! - `num_caps` entries of `(pkg_len: u32, pkg_utf8: [u8; pkg_len], cap_len: u32, cap_utf8: [u8; cap_len])`
//!
//! @ref LLP 0006.004#6-ota-safe-only-pay-for-what-you-use-versioned-native-profiles--ibc-requires — static .ibc requires & capability manifest
//! @ref LLP 0006.005#3-unforgeable-attenuated-revocable-hostcap--generational-captable — load-time capability verification

use crate::format::{FUNC_META_SIZE, IBC_FLAG_HAS_DEBUG, LINE_ENTRY_SIZE, ModuleView, rd_u32};
use crate::verify::VerifyError;

/// Header flag indicating an optional trailing `requires` & capability manifest section.
pub const IBC_FLAG_CAP_MANIFEST: u16 = 1 << 2;

/// Native runtime profile bitflags declared in `.ibc` `requires`.
///
/// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — spec-closed profile bits
pub const PROFILE_WEB_CORE: u32 = 1 << 0;
pub const PROFILE_INTL: u32 = 1 << 1;
pub const PROFILE_FETCH: u32 = 1 << 2;
pub const PROFILE_FS: u32 = 1 << 3;
pub const PROFILE_CRYPTO: u32 = 1 << 4;
pub const PROFILE_WEB_FETCH: u32 = 1 << 5;
pub const PROFILE_WS: u32 = 1 << 6;

/// Bitmask of all recognized native runtime profile flags.
pub const PROFILE_ALL_KNOWN: u32 = PROFILE_WEB_CORE
    | PROFILE_INTL
    | PROFILE_FETCH
    | PROFILE_FS
    | PROFILE_CRYPTO
    | PROFILE_WEB_FETCH
    | PROFILE_WS;

/// Compact `.ibc` `requires` & capability manifest payload.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CapManifest {
    pub required_profiles: u32,
    pub capabilities: Vec<(String, String)>,
}

impl CapManifest {
    pub fn is_empty(&self) -> bool {
        self.required_profiles == 0 && self.capabilities.is_empty()
    }

    pub fn require_profile(&mut self, bit: u32) {
        self.required_profiles |= bit;
    }

    pub fn add_capability(&mut self, package_id: impl Into<String>, cap_spec: impl Into<String>) {
        let entry = (package_id.into(), cap_spec.into());
        if !self.capabilities.contains(&entry) {
            self.capabilities.push(entry);
        }
    }
}

/// Human-readable names for every profile bit set in `mask`.
pub fn format_profile_bits(mask: u32) -> String {
    let mut names = Vec::new();
    if (mask & PROFILE_WEB_CORE) != 0 {
        names.push("web-core");
    }
    if (mask & PROFILE_INTL) != 0 {
        names.push("intl");
    }
    if (mask & PROFILE_FETCH) != 0 {
        names.push("fetch");
    }
    if (mask & PROFILE_FS) != 0 {
        names.push("fs");
    }
    if (mask & PROFILE_CRYPTO) != 0 {
        names.push("crypto");
    }
    if (mask & PROFILE_WEB_FETCH) != 0 {
        names.push("web-fetch");
    }
    if (mask & PROFILE_WS) != 0 {
        names.push("websocket");
    }
    let unknown = mask & !PROFILE_ALL_KNOWN;
    if unknown != 0 {
        names.push("unknown");
    }
    if names.is_empty() {
        "core".to_string()
    } else {
        names.join(", ")
    }
}

pub(crate) fn encode_cap_manifest(manifest: &CapManifest, out: &mut Vec<u8>) {
    out.extend_from_slice(&manifest.required_profiles.to_le_bytes());
    out.extend_from_slice(&(manifest.capabilities.len() as u32).to_le_bytes());
    for (pkg, cap) in &manifest.capabilities {
        let pkg_bytes = pkg.as_bytes();
        out.extend_from_slice(&(pkg_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(pkg_bytes);
        let cap_bytes = cap.as_bytes();
        out.extend_from_slice(&(cap_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(cap_bytes);
    }
}

/// Compute the starting byte offset of the capability manifest section in `view`.
pub(crate) fn cap_manifest_offset(view: &ModuleView<'_>) -> Option<usize> {
    if (view.header.flags & IBC_FLAG_CAP_MANIFEST) == 0 {
        return None;
    }
    let funcs_bytes = (view.header.num_functions as usize).checked_mul(FUNC_META_SIZE)?;
    let funcs_end = (view.header.funcs_off as usize).checked_add(funcs_bytes)?;
    if (view.header.flags & IBC_FLAG_HAS_DEBUG) == 0 {
        return Some(funcs_end);
    }
    let hdr = view.bytes.get(funcs_end..funcs_end.checked_add(8)?)?;
    let num_entries = rd_u32(hdr, 4) as usize;
    let stride = view.func_debug_entry_size();
    let idx_len = (view.header.num_functions as usize).checked_mul(stride)?;
    let entries_len = num_entries.checked_mul(LINE_ENTRY_SIZE)?;
    funcs_end
        .checked_add(8)?
        .checked_add(idx_len)?
        .checked_add(entries_len)
}

/// Decode a previously verified capability manifest section.
pub(crate) fn decode_cap_manifest(bytes: &[u8], off: usize) -> Option<CapManifest> {
    let hdr = bytes.get(off..off.checked_add(8)?)?;
    let required_profiles = rd_u32(hdr, 0);
    let num_caps = rd_u32(hdr, 4) as usize;
    let mut pos = off.checked_add(8)?;
    let mut capabilities = Vec::with_capacity(num_caps.min(1024));
    for _ in 0..num_caps {
        let pkg_len = rd_u32(bytes.get(pos..pos.checked_add(4)?)?, 0) as usize;
        pos = pos.checked_add(4)?;
        let pkg_end = pos.checked_add(pkg_len)?;
        let pkg = core::str::from_utf8(bytes.get(pos..pkg_end)?).ok()?.to_owned();
        pos = pkg_end;

        let cap_len = rd_u32(bytes.get(pos..pos.checked_add(4)?)?, 0) as usize;
        pos = pos.checked_add(4)?;
        let cap_end = pos.checked_add(cap_len)?;
        let cap = core::str::from_utf8(bytes.get(pos..cap_end)?).ok()?.to_owned();
        pos = cap_end;

        capabilities.push((pkg, cap));
    }
    Some(CapManifest {
        required_profiles,
        capabilities,
    })
}

/// Verify framing, bounds, profile bits, and UTF-8 validity of a trailing capability manifest.
pub(crate) fn verify_cap_manifest(bytes: &[u8], off: usize) -> Result<usize, VerifyError> {
    let hdr_end = off
        .checked_add(8)
        .ok_or_else(|| VerifyError::new("manifest.overflow", "cap manifest offset overflow"))?;
    let hdr = bytes.get(off..hdr_end).ok_or_else(|| {
        VerifyError::new(
            "manifest.truncated",
            "cap manifest header exceeds file length",
        )
    })?;
    let required_profiles = rd_u32(hdr, 0);
    if (required_profiles & !PROFILE_ALL_KNOWN) != 0 {
        return Err(VerifyError::new(
            "manifest.profile",
            format!("unknown required_profiles bits 0x{required_profiles:x}"),
        ));
    }
    let num_caps = rd_u32(hdr, 4) as usize;
    let mut pos = hdr_end;
    for _ in 0..num_caps {
        let len_end = pos
            .checked_add(4)
            .ok_or_else(|| VerifyError::new("manifest.overflow", "package length overflow"))?;
        let pkg_len = rd_u32(
            bytes.get(pos..len_end).ok_or_else(|| {
                VerifyError::new("manifest.bounds", "cap manifest truncated before package_id")
            })?,
            0,
        ) as usize;
        pos = len_end;
        let pkg_end = pos
            .checked_add(pkg_len)
            .ok_or_else(|| VerifyError::new("manifest.overflow", "package string overflow"))?;
        let pkg_raw = bytes.get(pos..pkg_end).ok_or_else(|| {
            VerifyError::new("manifest.bounds", "package_id exceeds file length")
        })?;
        if core::str::from_utf8(pkg_raw).is_err() {
            return Err(VerifyError::new(
                "manifest.utf8",
                "package_id in cap manifest is not valid UTF-8",
            ));
        }
        pos = pkg_end;

        let cap_len_end = pos
            .checked_add(4)
            .ok_or_else(|| VerifyError::new("manifest.overflow", "cap length overflow"))?;
        let cap_len = rd_u32(
            bytes.get(pos..cap_len_end).ok_or_else(|| {
                VerifyError::new("manifest.bounds", "cap manifest truncated before cap_spec")
            })?,
            0,
        ) as usize;
        pos = cap_len_end;
        let cap_end = pos
            .checked_add(cap_len)
            .ok_or_else(|| VerifyError::new("manifest.overflow", "cap string overflow"))?;
        let cap_raw = bytes.get(pos..cap_end).ok_or_else(|| {
            VerifyError::new("manifest.bounds", "cap_spec exceeds file length")
        })?;
        if core::str::from_utf8(cap_raw).is_err() {
            return Err(VerifyError::new(
                "manifest.utf8",
                "cap_spec in cap manifest is not valid UTF-8",
            ));
        }
        pos = cap_end;
    }
    Ok(pos)
}
