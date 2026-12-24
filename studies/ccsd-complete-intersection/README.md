# Complete Intersection Classification of the CCSD Truncated Cluster Variety: Affine Zero Locus and Two Integral Fibre-Matrix Rank Certificates

Complete intersection classification of the CCSD truncated cluster variety: kernel-verified geometry of the affine zero locus of the singles-and-doubles exponential, and two integral fibre-matrix rank certificates at five electrons.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/CoupledCluster/Stage11CCSD/`](../../lean/Conjectures/CoupledCluster/Stage11CCSD/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

For every $3 \le d \le v$ over every algebraically closed field of characteristic zero, the affine reduced zero locus $Z_{\mathrm{CCSD}}(d,v)$ is an expected-codimension complete intersection (the predicate $\operatorname{krullDim} Z+\mathcal E=\mathcal V$; it does not assert that the original equations generate the vanishing ideal, that the variety is locally a complete intersection everywhere, or that non-reduced components are excluded) exactly for $(d,v) \in \{(3,3),(3,4),(3,5),(4,4)\}$. The equations are weighted-homogeneous, so the object is the affine zero locus; characteristic zero is required by the denominators $2,3,4,6$. Mechanism (D) is a field-free count; mechanism (S) needs $2\ne0$ for the singles-off slice identity and algebraic closure for branch existence, so the complete negative direction is currently formalised under `[CharZero K]`. At $(4,4)$, `LocalGeometryBridge.lean` kernel-checks three local-geometry statements (24 public declarations, each reporting exactly `[propext, Classical.choice, Quot.sound]`): every doubles fibre over fixed singles is nonempty with Krull dimension $\dim\ker\mathrm{ins}(S)-1\in\{35,26,22,19,19\}$; at the two integral witnesses the Jacobian kernel has dimension $52-17=35$ and the point is smooth (`Algebra.IsSmoothAt`, a standard smooth neighbourhood, local Krull dimension $35$ for both the equation ring and the reduced coordinate ring); and every minimal prime lies in the CCD branch or the full-rank stratum closure, with two distinct $35$-dimensional minimal primes separated by `cubicDet`. The full-rank stratum closure contains at least one irreducible component not contained in the CCD branch, while $Z_{\mathrm{CCD}}(4,4)$ itself is an irreducible nondegenerate quadric; irreducibility of the full-rank stratum closure is not claimed, so this proves at least two components, not exactly two. The only value not formalised is the external CCdeg $=55$ at $(3,3)$.

## Verify

```bash
lake build Conjectures.CoupledCluster.Stage11CCSD.Complete
# Module, line and declaration counts (expected: 43, 5916, 394, 57, 24)
D=lean/Conjectures/CoupledCluster/Stage11CCSD; \
ls "$D"/*.lean | wc -l; \
cat "$D"/*.lean | wc -l; \
cat "$D"/*.lean | grep -cE '^(@\[[^]]*\] )?(theorem|lemma|def|abbrev|instance|structure) '; \
cat "$D"/*.lean | grep -cE '^private (theorem|lemma|def|abbrev|instance|structure) '; \
grep -cE '^(theorem|lemma|def|abbrev|instance|structure) ' "$D"/LocalGeometryBridge.lean
```

## Contents

- `paper/` — 21-page manuscript source, bibliography and compiled `main.pdf`.

## See also

Lean sources: [`lean/Conjectures/CoupledCluster/Stage11CCSD/`](../../lean/Conjectures/CoupledCluster/Stage11CCSD/). The CCD companion study is [`../coupled-cluster-ccd/`](../coupled-cluster-ccd/); its Stage 1–9 evidence lives in [`../coupled-cluster-ccd/evidence/`](../coupled-cluster-ccd/evidence/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
