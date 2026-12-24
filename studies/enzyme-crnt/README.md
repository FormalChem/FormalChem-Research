# Machine-Checked Resolutions of Two Open Conjectures in Enzymatic Chemical Reaction Network Theory

Machine-checked resolutions of two open conjectures in enzymatic chemical reaction network theory: arbitrary-length transformation cycles (Joshi-Nguyen Conjecture 9.1) and the unconstrained 16-parameter dual futile cycle (Vassena Conjecture 3.1).

- **Domain (chemlib):** `Kinetics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/EnzymeCRNT/`](../../lean/Conjectures/EnzymeCRNT/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Joshi-Nguyen Conjecture 9.1 is proved for every cycle length and enzyme assignment; Vassena Conjecture 3.1 is proved across the full 16-parameter positive orthant with mass-action constraints removed. For Conjecture 9.1, Joshi-Nguyen Theorem 1.3 already settled $m\le3$, and their Theorem 1.2 (at most one step per enzyme) and Proposition 7.4 (one enzyme on every step) already cover the entire convergent (necessity) direction for all $m$; our new contribution is sufficiency for all $m\ge4$ and the complete Lean formalization (together with the formalized stoichiometric reduction and 16-parameter positive realization bridge in Part II). The single-enzyme convergence step is checked directly by `global_convergence_of_all_same_enzyme` in `lean/Conjectures/EnzymeCRNT/CycleConvergence.lean` via Horn-Jackson energy monotonicity (`energySlope_nonpos_and_eq_zero`, `tendsto_of_cluster_equilibrium`); weak reversibility and complex balance are motivation, not separate Lean predicates. Appendix C of the paper expands the sign argument for the two-branch normalization and the affine-pair recession-ray steps, with pointers to `VassenaGPlus16D.lean` (`branch_ratios`, `cross_branch_ratios`, `cross_of_opposite_im`, `separated_nonzero`, `vassena_gPlus_hurwitz_stable`) and `VassenaFaceCore16D.lean` (`AffinePairCoefficients`, `qSlope`, `rSlope`, `bandSlope`, `ray_gap_slope`, `affine_pair_reduction`, `affine_pair_reduction_D0Ray`, `affine_pair_reduction_HRay`). All top-level theorems depend on the standard three axioms only. The passage from the twelve-reaction network to `G_red(p)` is formalized (`DualFutileCycleNetwork.jacobian_eq`) for rate laws satisfying `HasResponse`; the network Hurwitz corollaries (`DualFutileCycleBridge`) hold at every admissible state with positive Jacobian determinant, and only `realized_conjecture` asserts a positive steady state. Lean proves that positive mass-action steady states realize exactly the parameters satisfying `compatible` (`mass_steady_iff`), but not their 14-dimensional smooth-submanifold description; the aggregate certificate counts (14,590 keys; 1,710,855 monomials) are reported by the generation script, while the kernel checks per-key coefficient nonnegativity.

## Verify

```bash
lake build Conjectures.EnzymeCRNT.JoshiNguyenConj91Full Conjectures.EnzymeCRNT.DualFutileCycleBridge
./scripts/verify_axioms.sh --profile standard_only Conjectures.EnzymeCRNT.DualFutileCycleBridge \
  cycle_hurwitz mass_action_hurwitz monotone_cycle_hurwitz realized_conjecture
```

## Contents

- `paper/` — 19-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — derivation notes (`DESIGN_VASSENA_REDUCTION.md`, `ENZYME_CRNT_REPORT.md`), `docs/` and source records (`sources/`); superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`lean/Conjectures/EnzymeCRNT/`](../../lean/Conjectures/EnzymeCRNT/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
