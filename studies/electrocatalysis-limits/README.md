# Strict Global Kinetic-Thermodynamic Limits in Nonequilibrium Multi-Step Electrocatalysis

Strict global kinetic-thermodynamic limits in nonequilibrium multi-step electrocatalysis. The paper proves Sabatier and linear-scaling ceilings for general $m$-step unicyclic mechanisms, a Tafel-curvature no-go theorem for single unicyclic pathways, and a competition-number selectivity ceiling for an explicit seven-step CO2RR/HER network.

- **Domain (chemlib):** `Electrochemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/ElectrocatalysisGlobalLimits/`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

51 top-level Lean theorem declarations are exported from `Statement.lean` with standard axioms only. Non-ideal adsorbate interactions and mass-transport coupling remain outside the ideal-kinetics framework.

## Verify

```bash
lake build Conjectures.ElectrocatalysisGlobalLimits.Statement
```

## Contents

- `paper/` — 19-page manuscript source, section sources, data and figures, bibliography and compiled `main.pdf`.
- `evidence/` — superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/Conjectures/ElectrocatalysisGlobalLimits/`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
