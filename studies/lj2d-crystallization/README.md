# A Complete Variational Theory of the Two-Dimensional Untruncated Lennard-Jones (12,6) Potential

Consolidated flagship monograph on the two-dimensional untruncated Lennard-Jones (12,6) potential. Three parts, all verified in the pure Lean 4.36.0 kernel with zero external numerical oracles, give a complete three-tier variational theory: finite-cluster global optimality and uniqueness for $N=4,5,6,7$; shell-resolved $O(\sqrt{N})$ surface-energy lower bounds for finite triangular-lattice patches; and exact zero-gap bulk, periodic and infinite-lattice crystallization with finite-$N$ local and Palm crystallization.

- **Domain (chemlib):** `MaterialsAndSolidState`
- **Verification:** Full Lean Kernel (three pure-kernel developments with separate top-level theorem sets)
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (70 pages) · [`paper/main.tex`](paper/main.tex) · [`paper/refs.bib`](paper/refs.bib)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/LJ2DCrystallization/`](../../lean/FormalChemResearch/LJ2DCrystallization/) — Part I [`FiniteClusters/`](../../lean/FormalChemResearch/LJ2DCrystallization/FiniteClusters/) · Part II [`SurfaceEnergy/`](../../lean/FormalChemResearch/LJ2DCrystallization/SurfaceEnergy/) · Part III [`Crystallization/`](../../lean/FormalChemResearch/LJ2DCrystallization/Crystallization/) (760 modules, 157,545 lines, 4,090 theorem/lemma declarations, 59 audit entries; `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0`; shared base `FormalChemResearch.Common.Clusters`, 9 modules / 3,593 lines / 243 theorems)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Provenance

This monograph consolidates and rewrites three preprints of the same project into one self-contained text with unified notation (potential $v_{\mathrm{LJ}}(r)=r^{-12}-2r^{-6}$, squared-distance variable $s=|x-y|^{2}$, symmetry group $E(2)\times S_N$, lattice $a^{*}A_2$, energy $E_{\mathrm{LJ}}$):

- aiXiv:2612.09675 — exact zero-gap crystallization for the 2D untruncated Lennard-Jones (12,6) potential;
- aiXiv:2612.09684 — shell-resolved $O(\sqrt{N})$ surface-energy lower bounds for finite triangular-lattice patches;
- aiXiv:2612.09707 — rigorous global optimality and uniqueness of 2D untruncated Lennard-Jones clusters for $N=5,6,7$.

The pre-consolidation state is preserved in the repository tag `v3.1-pre-consolidation-archive`; the two companion source study directories remain untouched as archives.

## Key results

- **Part I — finite clusters ($N=4,5,6,7$).** For each $N\in\{4,5,6,7\}$ the global minimizer exists and is unique modulo $E(2)\times S_N$; priority is restricted to $N=5,6,7$, with $N=4$ re-proved from $L_2=-1$, $L_3=-3$ (earlier proved by Luo). For $N=7$ the minimizer is the $C_{6v}$ centred regular hexagon with exact energy $E_{\mathrm{LJ}}^{*}(7)=-149{,}827{,}467/11{,}952{,}857$. Verified in 617 modules / 127,254 lines (import closure of the four top-level modules: 605 modules / 126,068 lines plus 8 shared `Common.Clusters` modules / 2,843 lines), 8 top-level theorems, zero `sorry`, zero `native_decide`, no external replay. The independent exact-rational replay of the 198 certificates (Zenodo DOI [10.5281/zenodo.25580806](https://doi.org/10.5281/zenodo.25580806), 198/198 matched, 0 failures) is an independent cross-check outside the trusted base.
- **Part II — finite triangular-lattice patches.** For every finite $T\subset\mathbb{Z}^2$ with $N=|T|\ge1$, $E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}\ge 3.9053398016173\sqrt{N}-0.52322$, sharp at $N=1$ to within $3.68\times10^{-6}$, plus a pure square-root form $3.834967554736\sqrt{N}$ ($N\ge2$) and a nearest-neighbour form $3.451249\sqrt{N}-\tfrac12$. Verified in 6 modules / 745 lines / 49 theorems. The scope record reads `"off_lattice": false`; the bound is lattice-only and is a lower bound, not the sharp Wulff surface tension.
- **Part III — bulk, periodic and infinite lattice.** For every injective $X\subset\mathbb{R}^2$, $E_{\mathrm{LJ}}(X)/N\ge e_{\mathrm{tri}}=-Z_{A_2}(6)^2/(2Z_{A_2}(12))=-3.382123478611066\ldots$, with thermodynamic limit $e_{\mathrm{tri}}$; unconditional strict periodic global uniqueness; quantitative off-shell pair control, local configuration crystallization and empirical Palm convergence along every asymptotically optimal sequence; and the exact 1D companion theorem $e_{\mathrm{tri}}^{(1)}=-715/691$. Verified in 132 modules / 28,958 lines / 1,807 theorems, standard axioms only. The Part II surface bounds do not depend on the Part III crystallization theorems or strict Fourier certificate, but reuse Part III lattice-series and certified-constant lemmas (paper Section 11); the exact-shell interface Proposition 4.8 separately imports the strict certificate.

## Verify

```bash
# Build and axiom-audit the whole package (chemlib@v0.29.0 + FormalChem@v0.6.3 + Lean 4.36.0)
lake build FormalChemResearch.LJ2DCrystallization.Main FormalChemResearch.LJ2DCrystallization.Audit
python3 -B scripts/verify.py lj2d-crystallization --in-tree-only

# Part I: build the four top-level modules and axiom-audit the eight theorems (paper Section 3.3)
lake build FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete \
  FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Unique \
  FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete \
  FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete
bash scripts/verify_axioms.sh --profile standard_only \
  FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete \
  MorseAnd2DLJ.lj7_global_minimizer_unique
# The last call is one example; repeat it for the other seven declarations,
# each with its defining module as listed in paper Section 3.3.
```

## Contents

- `paper/` — 70-page consolidated manuscript (`main.tex`, `main.pdf`, `refs.bib`, `formalchem-paper.sty` byte-identical to `templates/formalchem-paper.sty`). Figures 1–8 are in `paper/figures/`: `fig1_potential_and_patch.pdf`, the TikZ sources `fig2_clusters.tex`, `fig3_cluster_pipeline.tex`, `fig4_surface_architecture.tex`, and `fig5`–`fig8` PDF/PNG.
- `evidence/` — existing audit logs, derivation notes, figure and verification scripts, and the stage 5 audit summary copied to `evidence/STAGE5_SURFACE_ENERGY_AUDIT_SUMMARY.json`.
- Verification annex: `paper/main.tex` Section 11 maps every main theorem to its Lean module, build command and trusted-computing-base status.

## See also

The two absorbed pre-consolidation source studies (`lj2d-surface-energy` and `lj2d-clusters-and-morse`) are preserved in the immutable tag `v3.1-pre-consolidation-archive`; recover either with `git checkout v3.1-pre-consolidation-archive -- studies/<slug>`. This directory is the consolidated flagship.
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
