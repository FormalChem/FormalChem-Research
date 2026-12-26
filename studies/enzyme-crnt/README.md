# Machine-Checked Resolutions of Two Open Conjectures in Enzymatic Chemical Reaction Network Theory

Machine-checked resolutions of two open conjectures in enzymatic chemical reaction network theory: arbitrary-length transformation cycles (Joshi-Nguyen Conjecture 9.1) and the unconstrained 16-parameter dual futile cycle (Vassena Conjecture 3.1).

- **Domain (chemlib):** `Kinetics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/EnzymeCRNT/`](../../lean/FormalChemResearch/EnzymeCRNT/) ([`Main.lean`](../../lean/FormalChemResearch/EnzymeCRNT/Main.lean), [`Audit.lean`](../../lean/FormalChemResearch/EnzymeCRNT/Audit.lean))
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Joshi-Nguyen Conjecture 9.1 is proved for every cycle length and enzyme assignment; Vassena Conjecture 3.1 is proved across the full 16-parameter positive orthant with mass-action constraints removed. For Conjecture 9.1, Joshi-Nguyen Theorem 1.3 already settled $m\le3$, and their Theorem 1.2 (at most one step per enzyme) and Proposition 7.4 (one enzyme on every step) already cover the entire convergent (necessity) direction for all $m$; our new contribution is sufficiency for all $m\ge4$ and the complete Lean formalization (together with the formalized stoichiometric reduction and 16-parameter positive realization bridge in Part II). The single-enzyme convergence step is checked directly by `global_convergence_of_uniform` in `lean/FormalChemResearch/EnzymeCRNT/Uniform.lean` via `uniform_deficiency` (deficiency zero), `complexBalanced_of_deficiency_zero`, and `conservative_convergence` in `Descent.lean` (compact descent of the Horn-Jackson relative entropy with conservation weights `weight_conserved`, `weight_positive` and `cycle_noCriticalSiphons`); weak reversibility is motivation, not a separate Lean predicate. Appendix C of the paper expands the sign argument for the two-branch normalization and the affine-pair recession-ray steps, with pointers to `Spectrum.lean` (`vassena_gPlus_hurwitz_stable`), `Normalize.lean` (`dot_ratio`, `cross_ratio`), `Separation.lean` (`cross_of_opposite_im`), `PositivePart.lean` (`combine_nonzero`), and `Affine.lean` (`Plane`, `Plane.linear`, `Plane.tangent`, `Plane.reduce`, `Plane.Certified`, `first_hit`), `Recession.lean` (`rayD`, `rayH`, `ray_sign`, `ray_bound`, `fixed_upper`). All top-level theorems depend on the standard three axioms only. The passage from the twelve-reaction network to `G_red(p)` is formalized (`Dual`/`Response.jacobian_eq`) for rate laws satisfying `HasResponse`; the network Hurwitz corollaries (`NetworkStability.lean`) hold at every admissible state with positive Jacobian determinant, and only `realized_conjecture` asserts a positive steady state. Lean proves that positive mass-action steady states realize exactly the parameters satisfying `compatible` (`Steady.mass_steady_iff`), but not their 14-dimensional smooth-submanifold description; the band certificate is a kernel-checked binary `Tree.join` decomposition of Horner subtrees (`RegionCheck.lean`, `envChecked`; 160 region shards, 218 ray shards, 8 envelope shards, 4 gap slices, 2 leaf modules, 8 plane modules), and `Audit.lean` (442 directives), together with its import `ShardAudit.lean` (368 shard-certificate directives), audits all 810 public theorems. The development spans 480 modules and 22,664 lines (810 audited public theorems and 6,599 private helper theorems), built natively on `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0`.

## Verify

```bash
lake build FormalChemResearch.EnzymeCRNT.Main FormalChemResearch.EnzymeCRNT.Audit FormalChemResearch.EnzymeCRNT.ShardAudit
python3 -B scripts/verify.py enzyme-crnt --in-tree-only
```

## Contents

- `paper/` — 19-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — derivation notes (`DESIGN_VASSENA_REDUCTION.md`, `ENZYME_CRNT_REPORT.md`), `docs/` and source records (`sources/`); superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`lean/FormalChemResearch/EnzymeCRNT/`](../../lean/FormalChemResearch/EnzymeCRNT/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
