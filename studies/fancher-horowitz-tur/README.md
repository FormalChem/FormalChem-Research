# Sharp Dimension and Graph-Minor Thresholds, Adjoint Trilinear Duality, and Machine-Checked Verification of the Fancher-Horowitz Nonequilibrium Response Conjectures

Sharp dimension and graph-minor thresholds, adjoint trilinear duality, and machine-checked verification of the Fancher-Horowitz nonequilibrium response conjectures. The paper proves the rate-only conjectures below sharp state-count ($N \le 4$) and $K_4$-minor thresholds and refutes them for $N \ge 5$ on an explicit 5-state graph.

- **Domain (chemlib):** `StatisticalMechanics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The root-buildable `FixedWDAndSI1/` extension contains 94 public theorems (standard axioms only), including 642/642 kernel-checked per-root SI-1 certificates across five graphs. General fixed-$(W,d)$ Conjecture C for $N \ge 5$ remains open.

## Verify

```bash
lake build Conjectures.FancherHorowitz.Main Conjectures.FancherHorowitz.FixedWDAndSI1
```

## Contents

- `paper/` — 19-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
