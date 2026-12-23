# `studies/fancher-horowitz-tur/tools/`

Research scripts supporting the Fancher–Horowitz study. They are plain
standalone Python scripts (not an installed package): run them directly with
`python3 -B <script> ...` from this directory (or add this directory to
`PYTHONPATH` if importing sibling modules).

## `fh_d2_conjc_gpu/`

Integer tropical search and exact-oracle probes for the fixed-$(W,d)$
Conjecture C / binary-cut potential experiments.

| Script | Entry point |
|---|---|
| `exact_oracle.py` | Library module (exact in-arborescence pricing, `edmonds`, `in_trees`, `score`); no CLI. |
| `bipartite_min3_probe.py` | `python3 -B bipartite_min3_probe.py --help` |
| `circ_minimax_cpu.py` | `python3 -B circ_minimax_cpu.py --help` |

`bipartite_min3_probe.py` and `circ_minimax_cpu.py` fall back to sibling
imports (`from exact_oracle import ...`) when executed as scripts.

## `fh_d2_si1_search/`

Search and replay utilities for the SI-1 unique-family certificates.

| Script | Entry point |
|---|---|
| `trees.py` | Library module (parent-tuple trees, Edmonds, enumeration helpers); no CLI. |
| `exact.py` | Library module (exact SI-1 decisions; SciPy/HiGHS proposes witnesses only); no CLI. |
| `targeted.py` | Library module (small-denominator trade search); no CLI. |
| `baseline.py` | Standalone script: `python3 -B baseline.py > OUT/baseline.jsonl`. **Do not pass `--help`**: the script has no argparse guard and would start the full baseline computation (16 worker processes). |
| `coverage.py` | `python3 -B coverage.py --help` |
| `probe.py` | `python3 -B probe.py --help` (run after `baseline.py`) |
| `replay.py` | `python3 -B replay.py` (independent K6 coverage replay) |

## Notes

- Pure CPU; no GPU, no network. Standard library plus NumPy/SciPy where noted.
- All scripts write outputs only to paths given on the command line; none write
  inside the repository.
- The Lean formalization lives under `lean/Conjectures/FancherHorowitz/`; these
  scripts are the external exploratory search used during the study and are
  not part of the kernel proof.
