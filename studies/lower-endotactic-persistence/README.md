# Uniform Persistence of Bounded Trajectories in Arbitrary-Dimension Lower-Endotactic Reaction Networks

Uniform persistence of bounded trajectories in arbitrary-dimension lower-endotactic reaction networks. Persistence bounds are uniform in the initial state, rate history, and time, for every dimension $d \ge 1$ and measurable time-varying rates.

- **Domain (chemlib):** `Kinetics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (21 pages) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/LowerEndotacticPersistence/`](../../lean/Conjectures/LowerEndotacticPersistence/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The Lean development has 12 modules and 2,012 lines (zero `sorry`). In addition to the persistence and network-structure results, four analytical complements are now kernel-checked: the 2D global escape, the 3D linear Hurwitz spectrum, uniform compact bounds, and maximal-solution finite-time explosion. Linear Hurwitz stability is formalized exactly; the nonlinear Lyapunov indirect theorem and openness of the basin are not.

Theorem 1 gives the persistence step of the Global Attractor Conjecture for complex-balanced systems. It reuses the one-sided affine certificate from `openai/math` Result 149, but assumes boundedness instead of proving permanence. The closed-interval blow-up estimate is strict ($T<1/4$); the Lean explosion theorem states $T_{\max}\le 1/4$. For the basin result, the paper uses entry into the interior of a forward-invariant neighbourhood; Lean instead proves compact-uniform bounds directly for global positive solutions.

## Verify

```bash
lake build Conjectures.LowerEndotacticPersistence.Main
lake build Conjectures.LowerEndotacticPersistence.GMASRegime2A
lake build Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D
lake build Conjectures.LowerEndotacticPersistence.Examples.Escape2D
lake build Conjectures.LowerEndotacticPersistence.Examples.Stability3D
lake build Conjectures.LowerEndotacticPersistence.Examples.Bounds3D
lake build Conjectures.LowerEndotacticPersistence.Examples.Explosion3D

scripts/verify_axioms.sh \
  Conjectures.LowerEndotacticPersistence.Examples.Escape2D \
  LowerEndotacticPersistence.escape2D_massAction \
  LowerEndotacticPersistence.escape2D_isLowerEndotactic \
  LowerEndotacticPersistence.escape2D_global
scripts/verify_axioms.sh \
  Conjectures.LowerEndotacticPersistence.Examples.Stability3D \
  LowerEndotacticPersistence.blowup3D_linearization \
  LowerEndotacticPersistence.blowup3D_characteristic \
  LowerEndotacticPersistence.blowup3D_hurwitz
scripts/verify_axioms.sh \
  Conjectures.LowerEndotacticPersistence.Examples.Bounds3D \
  LowerEndotacticPersistence.blowup3D_lower_box \
  LowerEndotacticPersistence.blowup3D_z_growth \
  LowerEndotacticPersistence.blowup3D_upper_box \
  LowerEndotacticPersistence.blowup3D_uniform_compact
scripts/verify_axioms.sh \
  Conjectures.LowerEndotacticPersistence.Examples.Explosion3D \
  LowerEndotacticPersistence.blowup3D_exists_maximal \
  LowerEndotacticPersistence.blowup3D_explosion
```

Build `Main` to compile the persistence development and its five directly imported `Examples` modules; build `GMASRegime2A` explicitly to cover the generalized mass-action results. It imports `Main`, not the other way round.

## Contents

- `paper/` — paper manuscript source, bibliography and compiled `main.pdf`.
- No `evidence/` directory is distributed; superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`lean/Conjectures/LowerEndotacticPersistence/`](../../lean/Conjectures/LowerEndotacticPersistence/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
