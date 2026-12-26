# Uniform Persistence of Bounded Trajectories in Arbitrary-Dimension Lower-Endotactic Reaction Networks

Uniform persistence of bounded trajectories in arbitrary-dimension lower-endotactic reaction networks. Persistence bounds are uniform in the initial state, rate history, and time, for every dimension $d \ge 1$ and measurable time-varying rates.

- **Domain (chemlib):** `Kinetics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (20 pages) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/LowerEndotacticPersistence/`](../../lean/FormalChemResearch/LowerEndotacticPersistence/) ([`Main.lean`](../../lean/FormalChemResearch/LowerEndotacticPersistence/Main.lean), [`Audit.lean`](../../lean/FormalChemResearch/LowerEndotacticPersistence/Audit.lean))
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The Lean development has 21 modules and 2,245 lines (108 audited public theorems, zero `sorry`), built natively on `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0` with zero warnings and only the standard three axioms. The former third-party `GAC.Persistence` dependency is removed completely: the one-sided affine certificate of Result 149 is constructed inside the development (`Levels.lean`, `Certificate.lean`), and the margin, drift, and boundary estimates are proved natively (`Drift.lean`, `Comparison.lean`, `Geometry.lean`). In addition to the persistence and network-structure results, four analytical complements are now kernel-checked: the 2D global escape, the 3D linear Hurwitz spectrum, uniform compact bounds, and maximal-solution finite-time explosion. Linear Hurwitz stability is formalized exactly; the nonlinear Lyapunov indirect theorem and openness of the basin are not.

Theorem 1 gives the persistence step of the Global Attractor Conjecture for complex-balanced systems. It reuses the one-sided affine certificate from `openai/math` Result 149, but assumes boundedness instead of proving permanence. The closed-interval blow-up estimate is strict ($T<1/4$); the Lean explosion theorem states $T_{\max}\le 1/4$. For the basin result, the paper uses entry into the interior of a forward-invariant neighbourhood; Lean instead proves compact-uniform bounds directly for global positive solutions.

## Verify

```bash
lake build FormalChemResearch.LowerEndotacticPersistence.Main FormalChemResearch.LowerEndotacticPersistence.Audit
python3 -B scripts/verify.py lower-endotactic-persistence --in-tree-only
```

`Main` imports the full persistence development, the examples (`Examples`, `Escape`, `Stability`, `Bounds`, `Explosion`), the Regime 2A results (`Regime`, `GMAS`), and the analytical complements (`Attraction`, `Continuation`). `Audit.lean` prints `#print axioms` for all 108 public theorems; every declaration depends only on `{propext, Classical.choice, Quot.sound}`.

## Contents

- `paper/` — paper manuscript source, bibliography and compiled `main.pdf`.
- No `evidence/` directory is distributed; superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`lean/FormalChemResearch/LowerEndotacticPersistence/`](../../lean/FormalChemResearch/LowerEndotacticPersistence/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
