#!/usr/bin/env bash
# Build the stripped `release-size` runtime libraries & prebuilt stubs (`cli`, `crypto`, `net`,
# `sqlite`) plus the unified `ibex` developer CLI (`LLP 0016`, `LLP 0018`).
#
# Optional modes:
#   IBEX_TINY_STD=1  Rebuild Rust `std` with nightly `-Z build-std=std,panic_abort`,
#                    `-Z build-std-features=optimize_for_size`, and `-C panic=immediate-abort`
#                    to strip DWARF/gimli backtrace machinery (~365 KB savings; ~785 KiB AOT core).
#   --aot-rt-only    Build only `target/release-size/libibex_aot_rt.a` (fast path for `ibex3c --aot-size`).
set -euo pipefail

AOT_RT_ONLY=0
for arg in "$@"; do
  case "$arg" in
    --aot-rt-only) AOT_RT_ONLY=1 ;;
    *) echo "Unknown argument: $arg" >&2; exit 2 ;;
  esac
done

TINY_STD="${IBEX_TINY_STD:-0}"
SIZE_RUSTFLAGS="${RUSTFLAGS:-} -C force-unwind-tables=no"
CARGO_CMD=(cargo)
EXTRA_BUILD_ARGS=()
OUT_DIR="target/release-size"

if [[ "$TINY_STD" == "1" ]]; then
  if ! rustc +nightly --version >/dev/null 2>&1; then
    echo "IBEX_TINY_STD=1 requires a nightly Rust toolchain:" >&2
    echo "  rustup toolchain install nightly && rustup +nightly component add rust-src" >&2
    exit 1
  fi
  if ! rustup +nightly component list --installed 2>/dev/null | grep -q '^rust-src'; then
    echo "IBEX_TINY_STD=1 requires the nightly rust-src component:" >&2
    echo "  rustup +nightly component add rust-src" >&2
    exit 1
  fi
  HOST_TRIPLE="$(rustc -vV | awk '/^host:/{print $2}')"
  SIZE_RUSTFLAGS="${SIZE_RUSTFLAGS} -Z location-detail=none -Z unstable-options -C panic=immediate-abort"
  CARGO_CMD=(cargo +nightly)
  EXTRA_BUILD_ARGS=(--target "$HOST_TRIPLE" -Z build-std=std,panic_abort -Z build-std-features=optimize_for_size)
  OUT_DIR="target/${HOST_TRIPLE}/release-size"
  mkdir -p target/release-size
  echo "Using IBEX_TINY_STD=1 (nightly build-std + panic=immediate-abort, target=${HOST_TRIPLE})..."
fi

echo "Building ibex-aot-rt (release-size staticlib for ibex3c --aot-size)..."
RUSTFLAGS="$SIZE_RUSTFLAGS" "${CARGO_CMD[@]}" build --profile release-size "${EXTRA_BUILD_ARGS[@]}" -p ibex-aot-rt
if [[ "$OUT_DIR" != "target/release-size" ]]; then
  cp "${OUT_DIR}/libibex_aot_rt.a" target/release-size/libibex_aot_rt.a
fi

if [[ "$AOT_RT_ONLY" == "1" ]]; then
  echo ""
  echo "Built AOT size runtime:"
  ls -lh target/release-size/libibex_aot_rt.a
  exit 0
fi

echo "Building ibex-stub-cli (web-fetch, zlib)..."
RUSTFLAGS="$SIZE_RUSTFLAGS" "${CARGO_CMD[@]}" build --profile release-size "${EXTRA_BUILD_ARGS[@]}" -p ibex-standalone --no-default-features --features web-fetch,zlib --bin ibex-stub
cp "${OUT_DIR}/ibex-stub" target/release-size/ibex-stub-cli

echo "Building ibex-stub-crypto (+crypto)..."
RUSTFLAGS="$SIZE_RUSTFLAGS" "${CARGO_CMD[@]}" build --profile release-size "${EXTRA_BUILD_ARGS[@]}" -p ibex-standalone --no-default-features --features web-fetch,zlib,crypto --bin ibex-stub
cp "${OUT_DIR}/ibex-stub" target/release-size/ibex-stub-crypto

echo "Building ibex-stub-net (+net: tokio/hyper/rustls/platform-verifier/WebSocket)..."
RUSTFLAGS="$SIZE_RUSTFLAGS" "${CARGO_CMD[@]}" build --profile release-size "${EXTRA_BUILD_ARGS[@]}" -p ibex-standalone --no-default-features --features web-fetch,zlib,crypto,net --bin ibex-stub
cp "${OUT_DIR}/ibex-stub" target/release-size/ibex-stub-net

echo "Building ibex-stub-sqlite (+sqlite: bundled SQLite / node:sqlite DatabaseSync)..."
RUSTFLAGS="$SIZE_RUSTFLAGS" "${CARGO_CMD[@]}" build --profile release-size "${EXTRA_BUILD_ARGS[@]}" -p ibex-standalone --no-default-features --features web-fetch,zlib,crypto,net,sqlite --bin ibex-stub
cp "${OUT_DIR}/ibex-stub" target/release-size/ibex-stub-sqlite

echo "Building ibex-standalone-aot-rt (release-size staticlib for ibex build --aot)..."
RUSTFLAGS="$SIZE_RUSTFLAGS" "${CARGO_CMD[@]}" build --profile release-size "${EXTRA_BUILD_ARGS[@]}" -p ibex-standalone-aot-rt
if [[ "$OUT_DIR" != "target/release-size" ]]; then
  cp "${OUT_DIR}/libibex_standalone_aot_rt.a" target/release-size/libibex_standalone_aot_rt.a
fi

echo "Building ibex (release, full in-process features: net,sqlite)..."
cargo build --release -p ibex-standalone --features builder,web-fetch,zlib,crypto,net,sqlite --bin ibex

echo ""
echo "Built standalone artifacts:"
ls -lh target/release-size/libibex_aot_rt.a target/release-size/ibex-stub-cli target/release-size/ibex-stub-crypto target/release-size/ibex-stub-net target/release-size/ibex-stub-sqlite target/release-size/libibex_standalone_aot_rt.a target/release/ibex
