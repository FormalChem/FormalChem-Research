# Exact Global Optimality and Uniqueness of the Eight-Particle Three-Dimensional Lennard-Jones Cluster

Exact global optimality and uniqueness of the eight-particle three-dimensional Lennard-Jones cluster. Every global minimizer is congruent to the $C_s$ capped pentagonal bipyramid, with its energy enclosed to width $9.31\times 10^{-46}$.

- **Domain (chemlib):** `Structure`
- **Verification:** Lean Kernel + Exact-Rational Replay
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/LJ8GlobalMin/`](../../lean/Conjectures/LJ8GlobalMin/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The Lean layer certifies that the stated abstract hypotheses imply the conclusion; a solver-free exact-rational replay certifies that the numerical hypotheses hold. The replay script runs without any SDP solver.

## Verify

```bash
lake build Conjectures.LJ8GlobalMin.Main
```

## Contents

- `paper/` — 18-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — certificate manifests, the exact-rational replay script `scripts/verify_all_non_cs.py`, and superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/Conjectures/LJ8GlobalMin/`](../../lean/Conjectures/LJ8GlobalMin/). Full certificate replay requires the external `LJ8_ARCHIVE_ROOT` archive.
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
