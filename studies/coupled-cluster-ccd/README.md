# Complete Intersection Classification of the CCD Truncated Cluster Variety: Kernel-Verified Geometry of Z(d,v) and the Critical Case Z(4,11)

Complete intersection classification of the CCD truncated cluster variety: kernel-verified geometry of $Z(d,v)$, the critical case $Z(4,11)$, and the quartic CCSD bifurcation boundary. The paper's own 33 production modules sit in `Stage10Closure/`; Stages 1–9 (277 modules) are verified by the evidence script, and Stages 11–12 are root Lake modules.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/CoupledCluster/Stage10Closure/`](../../lean/Conjectures/CoupledCluster/Stage10Closure/) · [`lean/Conjectures/CoupledCluster/`](../../lean/Conjectures/CoupledCluster/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

For all $4 \le d \le v$, $Z(d,v)$ is classified as a complete intersection, with the unconditional critical case $Z(4,11)$ and its formal Fulton-Segre delta sum $93\cdot 2^{35}-1$. The method boundary at five electrons is delimited rather than crossed.

## Verify

```bash
lake build Conjectures.CoupledCluster.Stage10Closure.CCGeneralClassificationComplete
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh
```

## Contents

- `paper/` — 17-page manuscript source, bibliography and compiled `main.pdf`.
- `workspaces/stage10_design/` — design notes, certificates and Lean skeletons.
- `evidence/` — the Stage 1–9 verifier `scripts/verify_all.sh`, benchmark data and the historical `paper_archive/`.

## See also

The CCSD companion study is [`../ccsd-complete-intersection/`](../ccsd-complete-intersection/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
