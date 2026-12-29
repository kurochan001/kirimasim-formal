# InFormal Engine Benchmark Harness (`engines/harness/`)

Reproducible, zero-dependency Python 3 harness for evaluating InFormal's native and next-generation engines on standard `.btor2`, `.aig`, and `.aag` suites (HWMCC and SystemVerilog formal benchmarks), following [engines/BENCHMARKING.md](../BENCHMARKING.md).

## Scripts

### 1. Model-Suite A/B Runner (`run_bench.py`)

Runs one or more engines (`--engines ic3,kind,orbit,split,phase,polysec,ic3-sim`) over every model in a directory via `informal check --only <engine> --json [--certificate <dir>]`, checks for **zero contradicting verdicts** across engines, computes **Solved / Safe / Unsafe / PAR-2 / Median ms**, and writes both JSON and arXiv-ready Markdown tables:

```bash
python3 engines/harness/run_bench.py \
  --bin target/debug/informal \
  --suite tests/models \
  --engines ic3,kind,bmc,ic3-sim,phase \
  --timeout 15 \
  --out /tmp/informal-bench.json
```

### 2. Next-Generation Engine Showcase Suite (`run_nextgen_ab.py`)

Runs every standalone next-generation engine driver (`pulse_sim`, `taint_demo`, `cone_demo`, `repair_demo`, `orbit_demo`, `ic3_sim_demo`, `phase_demo`, `split_demo`, `hotcut_demo`, `polysec_demo`, `kind_demo`) with wall-clock timing and pass/fail verification, outputting a compact Markdown/JSON summary:

```bash
python3 engines/harness/run_nextgen_ab.py --out /tmp/nextgen-summary.json
```

## Soundness Rules Enforced

- Any model where two engines disagree (`Safe` vs `Unsafe`) causes `run_bench.py` to exit non-zero (`EXIT 2`) immediately.
- When `--cert-dir` is supplied, every `Safe` / `Unsafe` result emits its `.cert.json` + Certifaiger / `aigsim` / `BtorSim` artifact into `<cert-dir>/<engine>/`.
