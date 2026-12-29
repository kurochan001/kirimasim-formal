# Benchmarking & Reproducing InFormal Engines

This guide documents how to run reproducible, certificate-checked evaluations of InFormal's native engines — and how external researchers can plug their own formal verification engine into the same harness for fair head-to-head benchmarking.

---

## 1. Quick Single-Engine & Portfolio Runs

Build InFormal in release mode with CaDiCaL (and optionally Bitwuzla for word-level engines; exact pinned commits live in [`tools.lock`](../tools.lock)):

```sh
cargo build --release -p informal-cli -p informal-hwmcc
```

### Run one model with independent certificate emission

```sh
# Portfolio check with Certifaiger / aigsim / BtorSim artifacts
target/release/informal check tests/models/delay_safe.aag --certificate out/certs/

# Verify emitted certificates with zero shared code
python3 -I scripts/certificate_check.py --models tests/models --quiet \
    --expect invariant,k-induction,two-step,trace
```

### Run a single engine in isolation (JSON-line protocol)

```sh
# Emit structured progress + checked verdict + witness for one engine
target/release/informal engine informal-ic3-mt tests/models/delay_safe.aag
target/release/informal engine informal-gla    tests/models/delay_safe.aag
target/release/informal engine informal-kind   tests/models/delay_safe.aag
```

Each run writes newline-delimited JSON progress records followed by a final checked result object (`verdict`, `depth`, `witness` / `certificate`).

---

## 2. Running Benchmark Suites

### Bit-Level & Word-Level Model Suites (HWMCC'24 / HWMCC'25)

```sh
# Compare every configured engine independently on a directory of models
target/release/informal bench tests/models --each --timeout 60

# Sample and full HWMCC drivers (see bench/README.md for dataset setup)
scripts/inhouse_sample.sh
scripts/hwmcc_full.sh
```

### Competition-Format Standalone Binary (`informal-hwmcc`)

For HWMCC / `benchexec` harnesses (single binary, zero external subprocesses, `require_cert = true`):

```sh
# Bit-level safety (AIGER 1.9 -> Certifaiger UNSAT circuit or aigsim SAT trace)
target/release/informal-hwmcc model.aig cert.sat cert.unsat

# Word-level safety without arrays (Btor2 -> BtorSim SAT witness)
target/release/informal-hwmcc model.btor2 cert.sat
```

See [`hwmcc/SUBMISSION.md`](../hwmcc/SUBMISSION.md) for the Ubuntu 24.04 Docker verification target (`hwmcc/Dockerfile --target verify`).

### End-to-End SystemVerilog Comparison Suite

```sh
# Compare InFormal against SymbiYosys / EBMC on SystemVerilog + SVA benchmarks
# See bench/compare/README.md for setup and scoring
```

---

## 3. Plugging In Your Own Formal Engine for A/B Comparison

External researchers do not need to modify Rust source code to benchmark a new engine against InFormal under identical timeouts, memory limits, and certificate checks.

### Method A — External Engine Entry (`config/engines.toml`)

Add an `[[engine]]` block to [`config/engines.toml`](../config/engines.toml) (or pass `--engines custom.toml`):

```toml
[[engine]]
name = "my-solver"
program = "/path/to/my-solver"
args = ["--cert", "{cert}", "{model}"]
cex_witness = true
validate_files = true          # validates UNSAT with Certifaiger and SAT with aigsim/BtorSim
formats = ["aiger", "btor2"]
domain = "bit-level"
kind = "ic3"
proves = true
finds_bugs = true
mem_limit_mb = 14000
[engine.patterns]
safe = '(?m)^UNSAT$'
unsafe = '(?m)^SAT$'
```

Then benchmark head-to-head against InFormal's engines:

```sh
target/release/informal bench path/to/benchmarks \
    --engines custom.toml \
    --each \
    --only my-solver,informal-ic3-mt,informal-gla \
    --timeout 300
```

### Method B — Rust `informal_engine::Engine` Trait

Implement `informal_engine::Engine` in Rust to gain direct in-process access to:

- Preprocessed & un-preprocessed `informal_aig::Aig` and `informal_ir` models
- Cooperative `LemmaHub` clause sharing
- `Pulse` online progress telemetry ([RFC-006](../docs/rfcs/RFC-006-pulse.md))
- Automatic TCB re-verification and Certifaiger witness generation

---

## 4. Benchmarking RTL-Guided Engines (`svmeta/v1`)

For engines that exploit RTL structure (`Orbit-IC3`, `Split-IC3`, `DiffRepair`, `PhaseFold`, `TaintSlice`, `PolySEC`), fair external comparison requires sharing the exact RTL metadata extracted by `svlang` alongside the lowered model.

Once [RFC-000](../docs/rfcs/RFC-000-svmeta-and-engine-layout.md) lands, `informal lower` will emit a self-contained benchmark triplet:

```text
out/
├── design.btor2         # Word-level transition system
├── design.aig           # Bit-blasted AIGER 1.9 model
└── design.svmeta.json   # svmeta/v1: signal paths, automorphisms, control/word tags, phases, taint roots
```

Competing solvers can read `design.svmeta.json` directly (plain JSON, documented schema) without linking `svlang`.

---

## 5. Reporting Rules for Paper Tables

To keep all published comparisons honest and reproducible:

1. **Pin every external checker and solver** in [`tools.lock`](../tools.lock) (CaDiCaL, Bitwuzla, Certifaiger, Kissat, `aigsim`, `BtorSim`, rIC3, ABC).
2. **Require zero contradictions and zero rejected certificates:** every `SAFE` / `UNSAFE` claimed in a table must pass independent verification (`Certifaiger + Kissat`, `aigsim`, or `BtorSim`). Report uncertified solves separately if any exist.
3. **State exact resource limits:** per-model wall-clock timeout, RAM/cgroup cap, CPU core count, OS/kernel, and whether cross-property invariant stores (`INFORMAL_INV_STORE`) are enabled or disabled.
4. **Report both solved count and PAR-2** (penalized average runtime with `2 × timeout` for unsolved models), plus virtual-best solver (VBS) vs. single-portfolio gap.
