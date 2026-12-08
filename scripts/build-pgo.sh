#!/usr/bin/env bash
# Reproducible Clang + Rust PGO release build pipeline for `ibex3`.
#
# Instruments `crates/ibex-vm/src/dispatch.c` via Clang `-fprofile-instr-generate`
# and all Rust crates via `rustc -Cprofile-generate` in two separate passes so
# mismatched system Clang and rustc-bundled LLVM versions never collide, merges
# profiles into `target/pgo-data/c.profdata` and `target/pgo-data/rust.profdata`,
# and rebuilds `target/pgo-release/ibex3` with `-fprofile-instr-use` +
# `-Cprofile-use` + `lto = "fat"`.
#
# Usage:
#   ./scripts/build-pgo.sh
#
# Optional env vars:
#   CC                      Clang binary (default: clang)
#   CLANG_PROFDATA          llvm-profdata matching CC (auto-detected)
#   RUST_PROFDATA           llvm-profdata matching rustc (auto-detected from rustup sysroot)
#   IBEX3C_BIN              Path to ibex3c AOT compiler (default: target/release/ibex3c)
#   IBEX_PGO_REAL_APPS      Set to 0 to skip cached real-app .ibc training (default: auto)
#   IBEX_PGO_REAL_APPS_DIR  Directory containing cached real-app .ibc files (default: ~/.cache/ibex3-real-apps/work)

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

PGO_DATA="$ROOT/target/pgo-data"
PGO_BUILD="$ROOT/target/pgo-build"
OUT_DIR="$ROOT/target/pgo-release"
OUT_BIN="$OUT_DIR/ibex3"
IBEX3C="${IBEX3C_BIN:-$ROOT/target/release/ibex3c}"

CLANG_BIN="${CC:-clang}"
RUST_SYSROOT="$(rustc --print sysroot)"
RUST_HOST="$(rustc -vV | awk '/^host:/ { print $2 }')"
TARGET_BIN="$PGO_BUILD/$RUST_HOST/release/ibex3"

if ! command -v "$CLANG_BIN" >/dev/null 2>&1; then
  echo "error: Clang compiler '$CLANG_BIN' not found in PATH" >&2
  exit 1
fi

# Resolve llvm-profdata matching system Clang (Linux + macOS).
if [[ -n "${CLANG_PROFDATA:-}" ]]; then
  C_PROFDATA_BIN="$CLANG_PROFDATA"
elif [[ "$(uname -s)" == "Darwin" ]] && xcrun -f llvm-profdata >/dev/null 2>&1; then
  C_PROFDATA_BIN="$(xcrun -f llvm-profdata)"
elif command -v llvm-profdata >/dev/null 2>&1; then
  C_PROFDATA_BIN="$(command -v llvm-profdata)"
else
  echo "error: system llvm-profdata not found (set CLANG_PROFDATA or install llvm)" >&2
  exit 1
fi

# Resolve llvm-profdata matching rustc's bundled LLVM.
if [[ -n "${RUST_PROFDATA:-}" ]]; then
  R_PROFDATA_BIN="$RUST_PROFDATA"
else
  R_PROFDATA_BIN="$RUST_SYSROOT/lib/rustlib/$RUST_HOST/bin/llvm-profdata"
  if [[ ! -x "$R_PROFDATA_BIN" ]]; then
    echo "error: Rust llvm-profdata not found at $R_PROFDATA_BIN" >&2
    echo "hint: install it with: rustup component add llvm-tools" >&2
    exit 1
  fi
fi

REAL_APPS_DIR="${IBEX_PGO_REAL_APPS_DIR:-$HOME/.cache/ibex3-real-apps/work}"
TRAIN_EXTRA_ARGS=()
if [[ "${IBEX_PGO_REAL_APPS:-auto}" != "0" && -d "$REAL_APPS_DIR" ]]; then
  shopt -s nullglob
  REAL_APP_IBCS=("$REAL_APPS_DIR"/*.ibc)
  shopt -u nullglob
  if [[ ${#REAL_APP_IBCS[@]} -gt 0 ]]; then
    TRAIN_EXTRA_ARGS+=(--real-apps --real-apps-dir "$REAL_APPS_DIR")
  fi
fi

echo "==> ibex3 PGO Release Build Pipeline"
echo "    target:         $RUST_HOST"
echo "    clang:          $CLANG_BIN ($("$CLANG_BIN" --version | head -n 1))"
echo "    c-profdata:     $C_PROFDATA_BIN"
echo "    rustc:          $(rustc --version)"
echo "    rust-profdata:  $R_PROFDATA_BIN"
echo "    pgo-data dir:   $PGO_DATA"
if [[ ${#TRAIN_EXTRA_ARGS[@]} -gt 0 ]]; then
  echo "    real-apps dir:  $REAL_APPS_DIR (${#REAL_APP_IBCS[@]} .ibc files)"
fi

# Ensure the AOT compiler (`ibex3c`) exists for compiling training workloads.
if [[ ! -x "$IBEX3C" ]]; then
  echo "==> [0/4] Building ibex3c (AOT compiler for training workloads)..."
  cargo build --release --bin ibex3c
fi

# Clean prior profile data while keeping incremental Cargo deps warm under target/pgo-build.
rm -rf "$PGO_DATA/c-raw" "$PGO_DATA/rust-raw" "$PGO_DATA/c.profdata" "$PGO_DATA/rust.profdata"
mkdir -p "$PGO_DATA/c-raw" "$PGO_DATA/rust-raw" "$PGO_DATA/ibc" "$OUT_DIR"

C_LINK_ARGS=()
if [[ "$(uname -s)" == "Linux" ]]; then
  # rustc passes -nodefaultlibs, so Clang's driver appends libclang_rt.profile AFTER -lc,
  # causing an undefined reference to `atexit` (in libc_nonshared.a). Link the Clang profile
  # runtime archive explicitly BEFORE -lc instead.
  ARCH="$(uname -m)"
  C_PROFILE_RT="$("$CLANG_BIN" --print-file-name="libclang_rt.profile-${ARCH}.a")"
  if [[ ! -f "$C_PROFILE_RT" ]]; then
    C_PROFILE_RT="$("$CLANG_BIN" --print-file-name="libclang_rt.profile.a")"
  fi
  if [[ ! -f "$C_PROFILE_RT" ]]; then
    echo "error: could not locate Clang profile runtime (libclang_rt.profile-${ARCH}.a)" >&2
    exit 1
  fi
  C_LINK_ARGS+=(
    -C "link-arg=-Wl,-u,__llvm_profile_runtime"
    -C "link-arg=$C_PROFILE_RT"
    -C "link-arg=-lc"
  )
else
  C_LINK_ARGS+=(
    -C "linker=$CLANG_BIN"
    -C "link-arg=-fprofile-instr-generate"
  )
fi

# Passing `--target "$RUST_HOST"` ensures RUSTFLAGS applies only to target crates
# (never to host build.rs scripts), avoiding build-script instrumentation and warnings.

echo "==> [1/4] Building & training C-instrumented ibex3 (dispatch.c)..."
CC="$CLANG_BIN" \
IBEX_PGO_GEN="$PGO_DATA/c-raw" \
  cargo rustc -p ibex-cli --release --bin ibex3 --target "$RUST_HOST" --target-dir "$PGO_BUILD" -- \
    "${C_LINK_ARGS[@]}"

LLVM_PROFILE_FILE="$PGO_DATA/c-raw/c-%p-%m.profraw" \
  node "$ROOT/bench/pgo-train.mjs" \
    --bin "$TARGET_BIN" \
    --compiler "$IBEX3C" \
    --cache-dir "$PGO_DATA/ibc" \
    ${TRAIN_EXTRA_ARGS[@]+"${TRAIN_EXTRA_ARGS[@]}"}

shopt -s nullglob
C_RAW_FILES=("$PGO_DATA/c-raw"/*.profraw)
if [[ ${#C_RAW_FILES[@]} -eq 0 ]]; then
  echo "error: no C .profraw files generated in $PGO_DATA/c-raw" >&2
  exit 1
fi
"$C_PROFDATA_BIN" merge -o "$PGO_DATA/c.profdata" "${C_RAW_FILES[@]}"
echo "    merged ${#C_RAW_FILES[@]} C profile(s) -> $PGO_DATA/c.profdata"

echo "==> [2/4] Building & training Rust-instrumented ibex3 (all Rust crates)..."
CC="$CLANG_BIN" \
RUSTFLAGS="-Cprofile-generate=$PGO_DATA/rust-raw" \
  cargo build --release --bin ibex3 --target "$RUST_HOST" --target-dir "$PGO_BUILD"

LLVM_PROFILE_FILE="$PGO_DATA/rust-raw/rust-%p-%m.profraw" \
  node "$ROOT/bench/pgo-train.mjs" \
    --bin "$TARGET_BIN" \
    --compiler "$IBEX3C" \
    --cache-dir "$PGO_DATA/ibc" \
    ${TRAIN_EXTRA_ARGS[@]+"${TRAIN_EXTRA_ARGS[@]}"}

RUST_RAW_FILES=("$PGO_DATA/rust-raw"/*.profraw)
if [[ ${#RUST_RAW_FILES[@]} -eq 0 ]]; then
  echo "error: no Rust .profraw files generated in $PGO_DATA/rust-raw" >&2
  exit 1
fi
"$R_PROFDATA_BIN" merge -o "$PGO_DATA/rust.profdata" "${RUST_RAW_FILES[@]}"
echo "    merged ${#RUST_RAW_FILES[@]} Rust profile(s) -> $PGO_DATA/rust.profdata"

echo "==> [3/4] Building final PGO release ibex3 + libibex_aot_rt.a (Clang PGO + Rust PGO + fat LTO)..."
CC="$CLANG_BIN" \
IBEX_PGO_USE="$PGO_DATA/c.profdata" \
RUSTFLAGS="-Cprofile-use=$PGO_DATA/rust.profdata -Cllvm-args=-hot-callsite-threshold=1200 -Cllvm-args=-inline-cold-callsite-threshold=0" \
  cargo build --release -p ibex-cli -p ibex-aot-rt --target "$RUST_HOST" --target-dir "$PGO_BUILD"

cp "$TARGET_BIN" "$OUT_BIN"
chmod +x "$OUT_BIN"
cp "$PGO_BUILD/$RUST_HOST/release/libibex_aot_rt.a" "$OUT_DIR/libibex_aot_rt.a"

echo "==> [4/4] Done!"
PGO_BYTES="$(wc -c < "$OUT_BIN" | tr -d ' ')"
PGO_MIB="$(awk "BEGIN { printf \"%.2f\", $PGO_BYTES / (1024 * 1024) }")"
echo "    PGO binary:      $OUT_BIN"
echo "    PGO AOT runtime: $OUT_DIR/libibex_aot_rt.a"
echo "    PGO size:        $PGO_BYTES bytes ($PGO_MIB MiB, stripped)"

STD_BIN="$ROOT/target/release/ibex3"
if [[ -f "$STD_BIN" ]]; then
  STD_BYTES="$(wc -c < "$STD_BIN" | tr -d ' ')"
  STD_MIB="$(awk "BEGIN { printf \"%.2f\", $STD_BYTES / (1024 * 1024) }")"
  DELTA_BYTES=$((PGO_BYTES - STD_BYTES))
  DELTA_PCT="$(awk "BEGIN { printf \"%+.2f%%\", (($PGO_BYTES - $STD_BYTES) * 100.0) / $STD_BYTES }")"
  echo "    Standard size:   $STD_BYTES bytes ($STD_MIB MiB, stripped)"
  echo "    Size delta:      $DELTA_BYTES bytes ($DELTA_PCT)"
fi
