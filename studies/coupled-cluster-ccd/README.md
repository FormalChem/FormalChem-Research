# Complete Intersection Classification of Truncated Coupled-Cluster Varieties: A Unified Kernel-Verified Geometry of CCD and CCSD

Unified kernel-verified classification of the CCD and CCSD truncated cluster varieties: complete-intersection dichotomies, the critical CCD case $Z_{\mathrm{CCD}}(4,11)$, rank obstructions and exact certificates. This flagship study consolidates the two FormalChem preprints aiXiv:2612.09686 (CCD) and aiXiv:2612.09687 (CCSD); the pre-consolidation snapshots are preserved in the tag `v3.1-pre-consolidation-archive`.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (48 pages) · [`paper/main.tex`](paper/main.tex) · [`paper/references.bib`](paper/references.bib)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:**
  - CCD: [`lean/Conjectures/CoupledCluster/Stage10Closure/`](../../lean/Conjectures/CoupledCluster/Stage10Closure/) (33 production modules), [`Stage13CCdegProof.lean`](../../lean/Conjectures/CoupledCluster/Stage13CCdegProof.lean), [`Stage13TruncationBridge.lean`](../../lean/Conjectures/CoupledCluster/Stage13TruncationBridge.lean)
  - CCSD: [`lean/Conjectures/CoupledCluster/Stage11CCSD/`](../../lean/Conjectures/CoupledCluster/Stage11CCSD/) (43 modules)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

**Unified framework.** With $d$ occupied (hole) spin orbitals, $n$ total spin orbitals and $v=n-d$ virtual spin orbitals, the paper develops a common Grassmannian/Plücker, cluster-amplitude, truncation-map and weighted-homogenisation framework for both truncations. The CCD variety $Z_{\mathrm{CCD}}(d,n)$ is cut out by $M=\binom{d}{4}\binom{v}{4}$ quadrics in $N=\binom{d}{2}\binom{v}{2}$ variables; the CCSD variety $Z_{\mathrm{CCSD}}(d,n)$ is cut out by $\mathcal E=\sum_{k\ge3}\binom{d}{k}\binom{v}{k}$ weighted-homogeneous equations in $\mathcal V=dv+\binom{d}{2}\binom{v}{2}$ variables. Both complete-intersection predicates are expected-dimension equalities for the reduced zero locus only (no claim that the equations generate the vanishing ideal or form a regular sequence).

**Part I (CCD).** For all $4\le d\le v$, $\operatorname{krullDim} Z_{\mathrm{CCD}}(d,n)=N-M$ iff $(d,n)\in\{(4,8),(4,9),(4,10),(4,11),(4,12),(5,10)\}$; every other pair carries an excess component. The critical case $Z_{\mathrm{CCD}}(4,11)$ has Krull dimension $91=126-35$ unconditionally, with formal Fulton–Segre sum $93\cdot 2^{35}-1=3\,195\,455\,668\,223$. The homogeneous complete-intersection reading of FGN Conjecture 2.8 is proved from FGN's codimension condition: the naive homogeneous graph zero locus is shown to equal the graph closure, not assumed to do so; the affine expected-dimension predicate and the homogeneous codimension condition are kept distinct. Further results: classification-free support–rank trichotomy for $\Lambda^3V$ ($\dim V=7$) over an arbitrary field with margin $61<62$; the exact scalar threshold for the quartic CCSD majorant; the five-electron boundary $Z_{\mathrm{CCD}}(5,11)$, reducible over every field of characteristic zero with no regular ordering of its quadrics, and over $\mathbb C$ non-equidimensional with component dimension types $80$ and $79$; and the truncation-bridge results (fully discharged at $Z(2,4)$, conditional at $Z(4,8)$).

**Part II (CCSD).** Over every algebraically closed field of characteristic zero and for all $3\le d\le v$, $Z_{\mathrm{CCSD}}(d,n)$ is an expected-codimension complete intersection iff $(d,n)\in\{(3,6),(3,7),(3,8),(4,8)\}$. Positive cases: explicit $\mathrm{GL}(d)\times\mathrm{GL}(v)$ rank stratification with exact stratum/kernel dimensions; at $(4,8)$ the fibre is one affine quadric with uniform Hessian rank $\ge12$, $\dim\ker\mathrm{ins}(S)=36,27,23,20,20$, and every doubles fibre is nonempty of dimension $19+\delta(r)\in\{35,26,22,19,19\}$; local geometry at two smooth witnesses, and two distinct $35$-dimensional minimal primes (at least two components, not exactly two). Negative cases: equation count $\mathcal E>\mathcal V$ or excess on the singles-off slice $\{S=0\}\cap Z_{\mathrm{CCSD}}=Z_{\mathrm{CCD}}$. At five electrons, two exact integral rank certificates for the $60\times60$ fibre matrix have determinant-one minors of sizes $56$ and $54$ and integer null spaces of dimensions $4$ and $6$ (coranks $4$ and $6$ over $\mathbb Q$), and extend immediately to every field of characteristic zero.

**Part III.** A unified comparison table over the common $(d,n)$ grid (Tables 3–4, pp. 36–37) and the full statement-to-declaration correspondence (Tables 5 and 9).

## Verify

CCD development:

```bash
lake build Conjectures.CoupledCluster.Stage10Closure.CCGeneralClassificationComplete
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh
lake build Conjectures.CoupledCluster.Stage13TruncationBridge
lake build Conjectures.CoupledCluster.Stage13CCdegProof
# Stage13TruncationBridge: lines, public theorems, public definitions/abbreviations, private
# (expected: 1027, 59, 29, 11)
F=lean/Conjectures/CoupledCluster/Stage13TruncationBridge.lean; \
wc -l < "$F"; \
grep -cE '^theorem ' "$F"; \
grep -cE '^(def|abbrev|structure|instance) ' "$F"; \
grep -cE '^private ' "$F"
```

CCSD development:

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

Paper build (Tectonic; pdflatex-compatible source):

```bash
cd studies/coupled-cluster-ccd/paper
/home/hkq/.local/opt/tectonic/tectonic -X compile main.tex
```

## Trust boundary

All kernel-anchored algebraic statements are formalised in Lean 4.36.0 with Mathlib v4.36.0, with no unfinished proof and no native evaluation, depending only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The CCD development (`Stage10Closure`, 33 modules; 622 public theorem declarations, 1,443 theorem/lemma declarations including private, 399 public definitions/structures/abbreviations; `Stage13TruncationBridge.lean` 1,027 lines, 88 public declarations, all passing `standard_only`) kernel-checks the Krull-dimension classification, formal Fulton–Segre power-series arithmetic and exact integers. For four-electron CCD the identification $\Delta_{\mathrm{FS}}=\mathrm{CCdeg}$ is conditional on the graph/CC-degree interfaces of `Stage13CCdegProof.lean` (FGN Conjectures 4.2–4.3); `Stage13TruncationBridge.lean` discharges them fully only at $Z(2,4)$, proves $Z(2,5)$ and $Z(3,6)$ counts under spectral hypotheses, and proves regularity/saturation/closure at $Z(4,8)$ while the 73-root count remains conditional on `FultonBridge` and the root-count identification. The FGN Conjecture 2.8 homogeneous equivalence is a classical algebraic-geometry argument on top of the kernel-checked affine classification, not a separate Lean declaration. The CCSD development (`Stage11CCSD`, 43 modules, 5,916 lines, 394 non-private declarations, 57 private; `Audit.lean` reports the three standard axioms for 36 declarations; `LocalGeometryBridge.lean` has 24 public declarations) checks the classification under characteristic zero and algebraic closure, the rank strata and fibres (Lean parameter pairs $(d,v)$ with $v=n-d$), the $(4,8)$ local geometry and separation of two minimal primes (at least two components, not exactly two), and the two integral rank certificates. The base-change extension of the two certificates to every field of characteristic zero is immediate from the kernel-checked integer certificate and is not a separate Lean declaration. The value $\mathrm{CCdeg}=55$ at $(3,6)$ is external and not formalised. Positive characteristic is not treated for CCSD.

## Contents

- `paper/` — 48-page manuscript source (`main.tex`), merged bibliography (`references.bib`), style file, and compiled `main.pdf`; `paper/figures/` contains both source figures (`fig1_ccd_classification_and_trichotomy.pdf`, `fig2_ccsd_classification_and_strata.pdf`).
- `evidence/` — unchanged CCD verifier `scripts/verify_all.sh` and benchmark data; superseded Stage 1–9 `CC*.lean` modules and `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

The consolidated paper is the authoritative version. The pre-consolidation snapshot of the absorbed `ccsd-complete-intersection` study directory is preserved in the immutable tag `v3.1-pre-consolidation-archive`; recover it with `git checkout v3.1-pre-consolidation-archive -- studies/ccsd-complete-intersection`.
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
