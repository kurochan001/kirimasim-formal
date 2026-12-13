#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Fork-specific release gate. Run from a checkout with standalone CaDiCaL built.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${INFORMAL_CADICAL_DIR:?Set INFORMAL_CADICAL_DIR to the CaDiCaL source root}"
test -s "$INFORMAL_CADICAL_DIR/build/libcadical.a"
export INFORMAL_REQUIRE_TOOLS=1
cargo build --locked --release -p informal-cli
cargo test --locked --release -p informal-cli --bin kirimasim-formal
python3 kirima/smoke.py
python3 kirima/boundaries.py
cargo test --locked --release -p informal-bmc --lib replay_unsafe_init_expr_chained_and_unsat_rejected
cargo test --locked --release -p informal-fpv --test vacuity -- --test-threads=1
