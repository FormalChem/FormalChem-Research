# Shell-Resolved O(sqrt(N)) Surface-Energy Lower Bounds for Finite Triangular-Lattice Patches of the Two-Dimensional Lennard-Jones (12,6) Potential

Shell-resolved $O(\sqrt{N})$ surface-energy lower bounds for finite triangular-lattice patches of the untruncated two-dimensional Lennard-Jones (12,6) potential. The unconditional bound $E_{\mathrm{LJ}}(T) - N e_{\mathrm{LJ}} \ge 3.9053398016173\sqrt{N} - 0.52322$ is sharp at $N=1$ to $3.68\times 10^{-6}$.

- **Domain (chemlib):** `MaterialsAndSolidState`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/`](../../lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Six Lean modules under `lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/`. The scope record reads `off_lattice: false`: Theorems 1.1–1.7 claim nothing for arbitrary planar configurations, and the constant is an unconditional lower bound rather than the sharp Wulff surface tension. The separate Proposition 1.8 assembles four clauses of a strict certificate (primal, unit-covolume dual, physical dual, spectral cut); its existence clause is supplied by the companion development's `FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate` from the unrefereed companion preprint, and a strict certificate implies the off-lattice volume bound $E_{\mathrm{LJ}}(X)\ge N e_{\mathrm{tri}}$ for every finite collision-free configuration.

The new results are the two explicit all-shell bounds (Theorems 1.1 and 1.2), the displacement-uniform three-exit estimate (Theorem 1.7), and the summation over every shell. Theorems 1.5 and 1.6 give a three-projection proof and Lean 4 formalization of Harborth's edge bound (1974), used by Heitmann and Radin for sticky disks (1980), and its small-$N$ consequences. The sharp constant $81/7$ in the second rotated-frame inequality is attained by the seven-site hexagon $H_1$ for a nearest-neighbour displacement, not by a two-site pair.

For hexagonal patches the nearest-neighbour contribution is asymptotically tight. The gap to the numerical benchmark of about $4.47$ comes from longer displacements, whose exit counts can exceed the uniform lower bound. The all-shell sum uses absolute convergence of the lattice bond series, not the strict Fourier certificate in Proposition 1.8.

## Verify

```bash
lake build Conjectures.LJCrystallization.Stage5SurfaceEnergy.Unconditional
```

## Contents

- `paper/` — 19-page v3 manuscript source, compiled `main.pdf`, and `figures/` (vector Figure 1 + reproducible generator `make_figures.py`).
- **Reading guide:** main results start on p. 3, Harborth’s bound on p. 7, rotated frames on p. 10, all-shell summation on p. 11, exact shells on p. 13, scope and contributions on p. 16, §10 and Appendix A on p. 17, and Appendix B and References on p. 18.
- `evidence/` — the audit summary `AUDIT_SUMMARY.json` recording toolchain, flags, axiom set and census.

## See also

Blanc–Lewin (2015) and Bétermin–Zhang (2015) treat free-density two-dimensional Lennard–Jones crystallization as open. The [unrefereed companion manuscript](../lj2d-crystallization/) (aiXiv:2612.09675; [Zenodo](https://doi.org/10.5281/zenodo.25573633)) reports a bulk result with a Lean development in this repository. Theorems 1.1–1.7 do not depend on that result. Proposition 1.8's strict-certificate existence clause is imported from that companion development and carries the off-lattice volume assertion described above.
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
