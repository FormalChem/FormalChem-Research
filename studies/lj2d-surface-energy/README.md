# Shell-Resolved O(sqrt(N)) Surface-Energy Lower Bounds for Finite Triangular-Lattice Patches of the Two-Dimensional Lennard-Jones (12,6) Potential

Shell-resolved $O(\sqrt{N})$ surface-energy lower bounds for finite triangular-lattice patches of the untruncated two-dimensional Lennard-Jones (12,6) potential. The unconditional bound $E_{\mathrm{LJ}}(T) - N e_{\mathrm{LJ}} \ge 3.9053398016173\sqrt{N} - 0.52322$ is sharp at $N=1$ to $3.68\times 10^{-6}$.

- **Domain (chemlib):** `MaterialsAndSolidState`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/`](../../lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Six Lean modules under `lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/`. The scope record reads `off_lattice: false`: nothing is claimed for arbitrary planar configurations, and the constant is an unconditional lower bound rather than the sharp Wulff surface tension.

## Verify

```bash
lake build Conjectures.LJCrystallization.Stage5SurfaceEnergy.Unconditional
```

## Contents

- `paper/` — 18-page manuscript source, compiled `main.pdf`, and `figures/` (vector Figure 1 + reproducible generator `make_figures.py`).
- `evidence/` — the audit summary `AUDIT_SUMMARY.json` recording toolchain, flags, axiom set and census.

## See also

The companion crystallization paper lives in [`../lj2d-crystallization/`](../lj2d-crystallization/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
