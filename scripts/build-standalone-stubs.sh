#!/usr/bin/env bash
# Build the three stripped `release-size` prebuilt stubs (`cli`, `crypto`, `net`)
# plus the `ibex-build` packager (`LLP 0019`).
set -euo pipefail

echo "Building ibex-stub-cli (web-fetch, zlib)..."
cargo build --profile release-size -p ibex-standalone --no-default-features --features web-fetch,zlib --bin ibex-stub
cp target/release-size/ibex-stub target/release-size/ibex-stub-cli

echo "Building ibex-stub-crypto (+crypto)..."
cargo build --profile release-size -p ibex-standalone --no-default-features --features web-fetch,zlib,crypto --bin ibex-stub
cp target/release-size/ibex-stub target/release-size/ibex-stub-crypto

echo "Building ibex-stub-net (+net: tokio/hyper/rustls/platform-verifier/WebSocket)..."
cargo build --profile release-size -p ibex-standalone --no-default-features --features web-fetch,zlib,crypto,net --bin ibex-stub
cp target/release-size/ibex-stub target/release-size/ibex-stub-net

echo "Building ibex-stub-sqlite (+sqlite: bundled SQLite / node:sqlite DatabaseSync)..."
cargo build --profile release-size -p ibex-standalone --no-default-features --features web-fetch,zlib,crypto,net,sqlite --bin ibex-stub
cp target/release-size/ibex-stub target/release-size/ibex-stub-sqlite

echo "Building ibex-standalone-aot-rt (release-size staticlib for --aot)..."
cargo build --profile release-size -p ibex-standalone-aot-rt

echo "Building ibex-build (release)..."
cargo build --release -p ibex-standalone --bin ibex-build

echo ""
echo "Built standalone artifacts:"
ls -lh target/release-size/ibex-stub-cli target/release-size/ibex-stub-crypto target/release-size/ibex-stub-net target/release-size/ibex-stub-sqlite target/release-size/libibex_standalone_aot_rt.a target/release/ibex-build
