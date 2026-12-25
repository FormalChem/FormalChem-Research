# A Complete Variational Theory of the Two-Dimensional Untruncated Lennard-Jones (12,6) Potential

Consolidated flagship monograph on the two-dimensional untruncated Lennard-Jones (12,6) potential. Three parts, all verified in the pure Lean 4.36.0 kernel with zero external numerical oracles, give a complete three-tier variational theory: finite-cluster global optimality and uniqueness for $N=4,5,6,7$; shell-resolved $O(\sqrt{N})$ surface-energy lower bounds for finite triangular-lattice patches; and exact zero-gap bulk, periodic and infinite-lattice crystallization with finite-$N$ local and Palm crystallization.

- **Domain (chemlib):** `MaterialsAndSolidState`
- **Verification:** Full Lean Kernel (three pure-kernel developments with separate top-level theorem sets)
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (70 pages) · [`paper/main.tex`](paper/main.tex) · [`paper/refs.bib`](paper/refs.bib)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/) · [`lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/`](../../lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/) · [`lean/Conjectures/LJCrystallization/Lean/`](../../lean/Conjectures/LJCrystallization/Lean/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Provenance

This monograph consolidates and rewrites three preprints of the same project into one self-contained text with unified notation (potential $v_{\mathrm{LJ}}(r)=r^{-12}-2r^{-6}$, squared-distance variable $s=|x-y|^{2}$, symmetry group $E(2)\times S_N$, lattice $a^{*}A_2$, energy $E_{\mathrm{LJ}}$):

- aiXiv:2612.09675 — exact zero-gap crystallization for the 2D untruncated Lennard-Jones (12,6) potential;
- aiXiv:2612.09684 — shell-resolved $O(\sqrt{N})$ surface-energy lower bounds for finite triangular-lattice patches;
- aiXiv:2612.09707 — rigorous global optimality and uniqueness of 2D untruncated Lennard-Jones clusters for $N=5,6,7$.

The pre-consolidation state is preserved in the repository tag `v3.1-pre-consolidation-archive`; the two companion source study directories remain untouched as archives.

## Key results

- **Part I — finite clusters ($N=4,5,6,7$).** For each $N\in\{4,5,6,7\}$ the global minimizer exists and is unique modulo $E(2)\times S_N$; priority is restricted to $N=5,6,7$, with $N=4$ re-proved from $L_2=-1$, $L_3=-3$ (earlier proved by Luo). For $N=7$ the minimizer is the $C_{6v}$ centred regular hexagon with exact energy $E_{\mathrm{LJ}}^{*}(7)=-149{,}827{,}467/11{,}952{,}857$. Verified in 584 modules / 125,116 lines, 8 top-level theorems, zero `sorry`, zero `native_decide`, no external replay. The independent exact-rational replay of the 198 certificates (Zenodo DOI [10.5281/zenodo.25580806](https://doi.org/10.5281/zenodo.25580806), 198/198 matched, 0 failures) is an independent cross-check outside the trusted base.
- **Part II — finite triangular-lattice patches.** For every finite $T\subset\mathbb{Z}^2$ with $N=|T|\ge1$, $E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}\ge 3.9053398016173\sqrt{N}-0.52322$, sharp at $N=1$ to within $3.68\times10^{-6}$, plus a pure square-root form $3.834967554736\sqrt{N}$ ($N\ge2$) and a nearest-neighbour form $3.451249\sqrt{N}-\tfrac12$. Verified in 6 modules / 43 public theorems. The scope record reads `"off_lattice": false`; the bound is lattice-only and is a lower bound, not the sharp Wulff surface tension.
- **Part III — bulk, periodic and infinite lattice.** For every injective $X\subset\mathbb{R}^2$, $E_{\mathrm{LJ}}(X)/N\ge e_{\mathrm{tri}}=-Z_{A_2}(6)^2/(2Z_{A_2}(12))=-3.382123478611066\ldots$, with thermodynamic limit $e_{\mathrm{tri}}$; unconditional strict periodic global uniqueness; quantitative off-shell pair control, local configuration crystallization and empirical Palm convergence along every asymptotically optimal sequence; and the exact 1D companion theorem $e_{\mathrm{tri}}^{(1)}=-715/691$. Verified in 33 modules / 1,488 public theorems / 224 public data definitions, 10/10 exact signature checks, standard axioms only. The Part II surface bounds do not depend on the Part III crystallization theorems or strict Fourier certificate, but reuse Part III lattice-series and certified-constant lemmas (paper Section 11); the exact-shell interface Proposition 4.8 separately imports the strict certificate.

## Verify

```bash
# Part III
bash studies/lj2d-crystallization/evidence/scripts/verify_all.sh --rebuild

# Part II
lake build Conjectures.LJCrystallization.Stage5SurfaceEnergy.Unconditional

# Part I: build the four top-level modules and axiom-audit the eight theorems (paper Section 3.3)
lake build Conjectures.MorseAnd2DLJ.LJ4Complete \
  Conjectures.MorseAnd2DLJ.LJ5Unique \
  Conjectures.MorseAnd2DLJ.LJ6Complete \
  Conjectures.MorseAnd2DLJ.LJ7Complete
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ7Complete \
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
