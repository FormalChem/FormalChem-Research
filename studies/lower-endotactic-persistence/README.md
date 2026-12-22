# Uniform Persistence of Bounded Trajectories in Arbitrary-Dimension Lower-Endotactic Reaction Networks

Uniform persistence of bounded trajectories in arbitrary-dimension lower-endotactic reaction networks. Persistence bounds are uniform in the initial state, rate history, and time, for every dimension $d \ge 1$ and measurable time-varying rates.

- **Domain (chemlib):** `Kinetics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/LowerEndotacticPersistence/`](../../lean/Conjectures/LowerEndotacticPersistence/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

An explicit seven-reaction network with **no global positive solution** (machine-checked, Theorem 2) shows the a priori trajectory bound cannot be removed; the finite-time explosion is its classical analytical complement (Proposition 4.7), not a Lean theorem. The development has 7 modules and 1,444 lines of Lean, zero `sorry`, with standard axioms only.

## Verify

```bash
lake build Conjectures.LowerEndotacticPersistence.Main
lake build Conjectures.LowerEndotacticPersistence.GMASRegime2A
lake build Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D
```

Building only `Conjectures.LowerEndotacticPersistence.Main` does **not** compile `GMASRegime2A` or `Examples/BlowUp3D` (8 of the 14 registered declarations live in those two modules); build all three targets (or `lake build Conjectures.LowerEndotacticPersistence`).

## Contents

- `paper/` — 22-page manuscript source, bibliography and compiled `main.pdf`.
- No `evidence/` directory is distributed; superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`lean/Conjectures/LowerEndotacticPersistence/`](../../lean/Conjectures/LowerEndotacticPersistence/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
