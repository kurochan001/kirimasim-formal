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
# InFormal 0.3 moved replay checks to a separate crate. Cargo also succeeds
# when a filter matches no tests, so require the named test to actually pass.
replay_crate=informal-bmc
if [[ -f engines/core/cert/Cargo.toml ]]; then
    replay_crate=informal-cert
fi
replay=certify::tests::replay_unsafe_init_expr_chained_and_unsat_rejected
cargo test --locked --release -p "$replay_crate" --lib "$replay" -- --exact --format pretty --color never |
    awk -v name="$replay" '
        { print }
        $0 == "test " name " ... ok" { passed = 1 }
        END {
            if (!passed) {
                print "Required replay test did not pass: " name > "/dev/stderr"
                exit 1
            }
        }'
# A staged liveness search can exhaust a four-slot runner before IC3 starts.
# Launch the portfolio immediately for this suite only. Keep every assertion.
INFORMAL_PORTFOLIO_STAGED=0 cargo test --locked --release -p informal-fpv --test vacuity -- --test-threads=1
