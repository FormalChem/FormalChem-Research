# Complete Intersection Classification of the CCD Truncated Cluster Variety: Kernel-Verified Geometry of Z(d,v) and the Critical Case Z(4,11)

Complete intersection classification of the CCD truncated cluster variety: kernel-verified geometry of $Z(d,v)$, the critical case $Z(4,11)$, and the quartic CCSD bifurcation boundary. The paper's own 33 production modules sit in `Stage10Closure/` and are built and audited by `studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh`; Stages 11–12 are root Lake modules.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/CoupledCluster/Stage10Closure/`](../../lean/Conjectures/CoupledCluster/Stage10Closure/) · [`lean/Conjectures/CoupledCluster/`](../../lean/Conjectures/CoupledCluster/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

For all $4 \le d \le v$, the reduced zero locus $Z(d,v)$ is classified by the expected-dimension condition $\operatorname{krullDim} Z(d,v)=N-M$ (this is not a claim that the $M$ quadrics generate the vanishing ideal or that the quadrics form a regular sequence), with the unconditional critical case $Z(4,11)$ and its formal Fulton-Segre delta sum $93\cdot 2^{35}-1$. Stage 10 kernel-checks the Krull dimensions, the formal Segre power-series arithmetic and the exact integers; the identification of that sum with the generic-Hamiltonian coupled-cluster root count $\mathrm{CCdeg}$ is a classical graph-degree result (Sverrisdóttir; the interface hypotheses of `Stage13CCdegProof.lean` are explicit inputs, not kernel-discharged). The fibre over each point in the critical projection has dimension at least seven (the proved lower bound), not an exact dimension. The method boundary at five electrons is delimited rather than crossed.

## Verify

```bash
lake build Conjectures.CoupledCluster.Stage10Closure.CCGeneralClassificationComplete
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh
```

## Contents

- `paper/` — 19-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — the `Stage10Closure` verifier `scripts/verify_all.sh` and benchmark data; the superseded Stage 1–9 `CC*.lean` modules, `workspaces/stage10_design/`, and `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

The CCSD companion study is [`../ccsd-complete-intersection/`](../ccsd-complete-intersection/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
