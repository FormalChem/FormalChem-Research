# Unconditional Resolution of the Refined Bessis-Moussa-Villani Lower-Bound Conjecture at d = 3, m = 5 for All Orders n >= 1

Unconditional resolution of the refined Bessis-Moussa-Villani lower-bound conjecture at $d = 3$, $m = 5$ for all orders $n \ge 1$ and the quintic continuum limit. The proof spans 5,100 Lean 4.36.0 modules with 36,844 kernel environment constants and 42/42 boundary charts closed.

- **Domain (chemlib):** `StatisticalMechanics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/RefinedBMV/`](../../lean/Conjectures/RefinedBMV/) · [`workspaces/Phase7D3M5AllN/`](workspaces/Phase7D3M5AllN/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

`ConjectureE 3 n 5`, `ConjectureL 3 n 5`, and `ConjectureL 3 5 n` are proved for every integer $n \ge 1$, together with the continuum limit `0 ≤ continuousDefect 5 H B`. General $(d,m)$ regimes beyond $(3,5)$ remain open.

## Verify

```bash
python3 -B studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/verify.py .lake/packages
python3 -B studies/refined-bmv-d3-m5/workspaces/verify.py core
```

## Contents

- `paper/` — 17-page manuscript source, bibliography and compiled `main.pdf`.
- `workspaces/Phase7D3M5AllN/` — the 5,100-module all-$n$ development and its `verify.py` runner.
- `workspaces/` — the sibling `lean*` workspaces and design directories; `evidence/` — exploratory searches, reports and the historical `paper_archive/`.

## See also

Root-Lake companion modules: [`lean/Conjectures/RefinedBMV/`](../../lean/Conjectures/RefinedBMV/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
