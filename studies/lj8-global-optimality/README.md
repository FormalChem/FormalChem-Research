# Exact Global Optimality and Uniqueness of the Eight-Particle Three-Dimensional Lennard-Jones Cluster

Exact global optimality and uniqueness of the eight-particle three-dimensional Lennard-Jones cluster. Every global minimizer is congruent to the $C_s$ capped pentagonal bipyramid, with its energy enclosed to width $9.31\times 10^{-46}$. (Verification layer: Lean kernel conditional assembly plus external exact-rational replay of the numerical hypotheses; the certificate archive is not yet publicly deposited.)

- **Domain (chemlib):** `Structure`
- **Verification:** Lean Kernel + Exact-Rational Replay
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/LJ8GlobalMin/`](../../lean/Conjectures/LJ8GlobalMin/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The Lean layer certifies that the stated abstract hypotheses imply the conclusion; a solver-free exact-rational replay certifies that the numerical hypotheses hold. The replay script runs without any SDP solver.

## Verify

Lean layer only (the main theorem additionally requires the external exact-rational replay against the certificate archive, which is not yet distributed):

```bash
lake build Conjectures.LJ8GlobalMin.Main
```

## Contents

- `paper/` — 19-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — certificate manifests (`manifest/master_non_cs_manifest.json`, `manifest/master_cs_localization_receipt.json`, `manifest/master_full_lj8_report.json`) and the exact-rational replay scripts `scripts/verify_all_non_cs.py` and `scripts/verify_cs_v5.py`. The certificate bodies themselves are not in this repository.

## See also

Lean sources: [`lean/Conjectures/LJ8GlobalMin/`](../../lean/Conjectures/LJ8GlobalMin/). Full certificate replay requires the external `LJ8_ARCHIVE_ROOT` archive.
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
