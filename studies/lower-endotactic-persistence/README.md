# Uniform Persistence of Bounded Trajectories in Arbitrary-Dimension Lower-Endotactic Reaction Networks

Uniform persistence of bounded trajectories in arbitrary-dimension lower-endotactic reaction networks. Persistence bounds are uniform in the initial state, rate history, and time, for every dimension $d \ge 1$ and measurable time-varying rates.

- **Domain (chemlib):** `Kinetics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/LowerEndotacticPersistence/`](../../lean/Conjectures/LowerEndotacticPersistence/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

An explicit seven-reaction network with finite-time blow-up shows the a priori trajectory bound cannot be removed. The development has 7 modules and 1,444 lines of Lean, zero `sorry`, with standard axioms only.

## Verify

```bash
lake build Conjectures.LowerEndotacticPersistence.Main
```

## Contents

- `paper/` — 21-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/Conjectures/LowerEndotacticPersistence/`](../../lean/Conjectures/LowerEndotacticPersistence/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
