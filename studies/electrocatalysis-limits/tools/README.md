# Tools for the consolidated electrocatalysis monograph

This directory contains the two CPU-only Python toolkits of the consolidated
study `studies/electrocatalysis-limits/`. Both subpackages are copied unchanged
from the pre-consolidation studies `dynamic-electrocatalysis` and
`mechanism-falsification` (immutable snapshots in the tag
`v3.1-pre-consolidation-archive`); only their parent location changed.

```
studies/electrocatalysis-limits/tools/
├── dynamic_electrocatalysis/   # 8 files (7 Python modules + README)
└── mechanism_falsify/          # 9 files (8 Python modules + README)
```

No `__pycache__` directories or `.pyc` files are shipped. Both packages use
only the Python standard library plus NumPy/SciPy/Matplotlib, require no GPU,
and make no network access.

## 1. `dynamic_electrocatalysis/` — pulsed-electrocatalysis design and atlas

Implements the analytical bounds of Part II of the monograph: the Theorem II.U
envelope bound, Corollary II.1 pure-potential no-go, Corollary II.2
binding-energy modulation (general $m$-step envelope and two-step closed form),
the II.A2 convexity threshold $u_c=2\ln[(1-\alpha)/\alpha]$, the II.D2
electrolyzer efficiency cutoff $f_{\max}(\epsilon_{\rm e,t})$ and the galvanic
cutoff, the five-species CO$_2$RR/HER periodic-shooting map, and the D1--D8
experimental atlas.

Run from the repository root:

```bash
export PYTHONPATH=studies/electrocatalysis-limits/tools

# Command-line design calculator
python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator --help
python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator --self-test

# Full pipeline: CO2RR scan, D1-D8 atlas, figures, CLI self-test
python3 -B -m dynamic_electrocatalysis.run_benchmark \
    --output-dir /path/to/exp_benchmark
```

Representative calculator invocation (D2 Cu CO$_2$RR illustrative inputs):

```bash
PYTHONPATH=studies/electrocatalysis-limits/tools \
python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator \
  --n-tot 12 --E-thermo 1.15 --E-cell 1.6 --delta-E 1.6 \
  --J-max 1 --C-dl 20 --eps-t 0.5 --alpha 0.5 \
  --eta-low 0.1225 --eta-high 0.2708 --duty 0.5822 --f 0.5 --A-x 0.1
```

See `dynamic_electrocatalysis/README.md` for module-level details. Its usage
examples still show the original `studies/dynamic-electrocatalysis/tools`
prefix; the module commands are identical when `PYTHONPATH` points to this
directory.

## 2. `mechanism_falsify/` — parameter-free mechanism falsification

Implements the premise-gated diagnostic of Part III of the monograph: Theorem
III.A (curvature no-go with first-order transport and M7 ohmic conservatism),
Theorem III.B (Frumkin thresholds and exact/cubic inversion), and Theorem
III.C (order--transfer-coefficient cone, parallel selectivity box, linear
network response box). Verdicts are `falsified`, `consistent`, `unknown`, and
`requires_interaction_at_least`; missing or violated premises never yield
`falsified`.

Run from the repository root:

```bash
export PYTHONPATH=studies/electrocatalysis-limits/tools

# Diagnostic CLI
python3 -B -m mechanism_falsify.falsify --help
python3 -B -m mechanism_falsify.falsify \
    --input data.csv --meta meta.json --out report.json \
    --bootstrap 500 --seed 20261222

# Full validation suite (synthetic ground truth + literature feature demos)
PYTHONPATH=studies/electrocatalysis-limits/tools \
PYTHONDONTWRITEBYTECODE=1 python3 -B -m mechanism_falsify.validate \
    --outdir /path/to/exp_validation \
    --bootstrap 500 --mc-bootstrap 200 --mc-trials 30 --zero-curv-trials 200
```

See `mechanism_falsify/README.md` for CSV/JSON schemas, the M7 default rule,
and data-honesty conventions. Its usage examples still show the original
`studies/mechanism-falsification/tools` prefix; the module commands are
identical when `PYTHONPATH` points to this directory.
