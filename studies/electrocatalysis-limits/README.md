# Strict Global Kinetic-Thermodynamic Limits in Nonequilibrium Multi-Step Electrocatalysis

Strict global kinetic-thermodynamic limits in nonequilibrium multi-step electrocatalysis. The paper proves Sabatier and linear-scaling ceilings for general $m$-step unicyclic mechanisms in the unit-electron regime $n_i=1$ (the heterogeneous harmonic bound additionally requires $m\ge2$ and $\alpha_i\in(0,1)$), a Tafel-curvature no-go theorem for single unicyclic pathways with arbitrary real step electron counts, and a competition-number selectivity ceiling for an explicit seven-step CO2RR/HER network.

- **Domain (chemlib):** `Electrochemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/ElectrocatalysisGlobalLimits/`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

51 top-level Lean theorem declarations are exported from `Statement.lean` with standard axioms only. The Suite 1 ceiling theorems require unit electron counts $n_i=1$ (arbitrary real $n_i$ enter the algebraic C2/Tafel statements); the heterogeneous harmonic bound requires $m\ge2$ and $\alpha_i\in(0,1)$. Decimal substitutions of certified closed forms such as $1/670.07$, $0.37$ V and the truncation peak $3.99993$ are external numerical evaluations outside the Lean kernel. Non-ideal adsorbate interactions and mass-transport coupling remain outside the ideal-kinetics framework.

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
