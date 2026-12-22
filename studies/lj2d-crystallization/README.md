# Exact Zero-Gap Crystallization for the Two-Dimensional Untruncated Lennard-Jones (12,6) Potential

Exact zero-gap crystallization for the two-dimensional untruncated Lennard-Jones (12,6) potential. A zero-oracle pure Lean 4.36.0 kernel proof establishes periodic global uniqueness at the triangular lattice $a^\star A_2$, finite-$N$ local crystallization, and local triangular-lattice configuration convergence.

- **Domain (chemlib):** `MaterialsAndSolidState`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/LJCrystallization/Lean/`](../../lean/Conjectures/LJCrystallization/Lean/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

33 production modules and 1,488 public theorems, with 10/10 exact zero-extra-hypothesis flagship signatures and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Macroscopic polycrystalline grains and $o(N)$ defects are allowed; arbitrary aperiodic infinite ground-state uniqueness and positive temperature remain open.

## Verify

```bash
bash studies/lj2d-crystallization/evidence/scripts/verify_all.sh --rebuild
```

## Contents

- `paper/` — 37-page manuscript source, bibliography, figures and compiled `main.pdf`.
- `evidence/` — audit logs, derivation notes, figure and verification scripts, and superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

A companion paper on finite triangular-lattice surface energy lives in [`../lj2d-surface-energy/`](../lj2d-surface-energy/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
