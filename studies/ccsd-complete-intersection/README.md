# Complete Intersection Classification of the CCSD Truncated Cluster Variety: Affine Zero Locus and Two Integral Fibre-Matrix Rank Certificates

Complete intersection classification of the CCSD truncated cluster variety: kernel-verified geometry of the affine zero locus of the singles-and-doubles exponential, and two integral fibre-matrix rank certificates at five electrons.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/CoupledCluster/Stage11CCSD/`](../../lean/Conjectures/CoupledCluster/Stage11CCSD/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

For every $3 \le d \le v$ over every algebraically closed field of characteristic zero, $Z_{\mathrm{CCSD}}(d,v)$ is a complete intersection exactly for $(d,v) \in \{(3,3),(3,4),(3,5),(4,4)\}$. The equations are weighted-homogeneous, so the object is the affine zero locus; characteristic zero is required by the denominators $2,3,4,6$.

## Verify

```bash
lake build Conjectures.CoupledCluster.Stage11CCSD.Complete
```

## Contents

- `paper/` — 18-page manuscript source, bibliography and compiled `main.pdf`.

## See also

Lean sources: [`lean/Conjectures/CoupledCluster/Stage11CCSD/`](../../lean/Conjectures/CoupledCluster/Stage11CCSD/). The CCD companion study is [`../coupled-cluster-ccd/`](../coupled-cluster-ccd/); its Stage 1–9 evidence lives in [`../coupled-cluster-ccd/evidence/`](../coupled-cluster-ccd/evidence/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
