# Complete Intersection Classification of the CCD Truncated Cluster Variety

Complete intersection classification of the CCD truncated cluster variety: kernel-verified geometry of $Z(d,v)$, the critical case $Z(4,11)$, and the exact threshold for the quartic CCSD majorant. The paper's own 33 production modules sit in `Stage10Closure/` and are built and audited by `studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh`; Stages 11–12 are root Lake modules.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/CoupledCluster/Stage10Closure/`](../../lean/Conjectures/CoupledCluster/Stage10Closure/) · [`lean/Conjectures/CoupledCluster/`](../../lean/Conjectures/CoupledCluster/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

For all $4 \le d \le v$, the reduced zero locus $Z(d,v)$ is classified by the expected-dimension condition $\operatorname{krullDim} Z(d,v)=N-M$ (this is not a claim that the $M$ quadrics generate the vanishing ideal or that the quadrics form a regular sequence), with the unconditional critical case $Z(4,11)$ and its formal Fulton-Segre delta sum $93\cdot 2^{35}-1$. Stage 10 kernel-checks the Krull dimensions and the exact formal Fulton–Segre sums. For four electrons the classification settles FGN Conjecture 2.8, with the exclusion at $v\ge9$ already proved in FGN Proposition 2.7. For the four-electron cases the identification of the formal sum with $\mathrm{CCdeg}$ is conditional (FGN Conjectures 4.2–4.3); `Stage13CCdegProof.lean` requires explicit geometric inputs. The quartic CCSD result concerns only the scalar majorant condition, not existence or sharpness for solutions of the amplitude equations. The fibre over each point in the critical projection has dimension at least seven (the proved lower bound), not an exact dimension. The method boundary at five electrons is delimited rather than crossed.

## Verify

```bash
lake build Conjectures.CoupledCluster.Stage10Closure.CCGeneralClassificationComplete
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh
```

## Contents

- `paper/` — 21-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — the `Stage10Closure` verifier `scripts/verify_all.sh` and benchmark data; the superseded Stage 1–9 `CC*.lean` modules, `workspaces/stage10_design/`, and `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

The CCSD companion study is [`../ccsd-complete-intersection/`](../ccsd-complete-intersection/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
