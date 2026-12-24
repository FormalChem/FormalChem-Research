# An Improved Rigorous Ionization Bound for Beryllium (N_c(4) <= 6) via a Zero-Box Constant-Screen Proof

An improved rigorous ionization bound for beryllium, $N_c(4) \le 6$, via a zero-box constant-screen proof and machine-checked certificates in Lean 4. The argument improves Lieb's 1984 bound with a single $N$-uniform constant-screen removal and a $+49/200$ Ha occupation margin.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Lean Cert + Analytic Paper
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/BeIonization/`](../../lean/Conjectures/BeIonization/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Lean 4.36.0 checks the local Riccati proof introduced in `ca019659`: nine public theorems in `LocalRiccati.lean` and one in `Main.lean`, all `standard_only`. The eight source modules total 1,723 lines and contain 48 public theorems, including supporting results outside the stated audit sets. The 23 baseline audited declarations and 10 new local theorems form distinct audit sets.

On each open knot interval the kernel proves $r>0$, $Q(r)\ne0$, a genuine `HasDerivAt`, the exact identity $R_{\mathrm{seg}}=r a^2Q^2(2W-y'-y^2)$, and $y'+y^2\le2W$ from the segment certificate. It verifies the matching one-sided limits at ordinary nodes and the tail junction. At a cut $c$, $Q(c)=0$ and $y(r)-1/(r-c)$ tends to zero from both sides.

The four headline results still assume `AtomicSpectralModel`. Its five continuous analytic fields are HVZ monotonicity, closed-shell Rayleigh–Ritz, weighted particle removal with Pauli/Ky Fan occupation, centrifugal negative-index monotonicity, and the Riccati supersolution-to-negative-index criterion. These fields are justified in the paper or its references, not proved in Lean for the Coulomb operator. No `Nonempty AtomicSpectralModel` witness is proved in Lean. The rational certificate data are in `evidence/cert/`. The $N=6$ Hylleraas--Temple bound $E(2,4)>-13.655794$~Ha reported in §9 is conditional on $\lambda_2\ge-10$~Ha for the spin-antisymmetric second eigenvalue of $H_{2,4}$; that lower bound is stated as an explicit hypothesis and is not proved in the paper or the repository. In the $N=6$ regular-tetrahedral channel, with circumradius $\rho$ and $R=\sum_i r_i=4\rho+O(1)$ (the $O(1)$ term includes the two inner electrons), the two-moment form has coefficient $\frac{12}{\sqrt{8/3}}+8-16=3\sqrt6-8\approx-0.6515<0$.

## Verify

```bash
lake build Conjectures.BeIonization.Main
```

The local declarations and their source lines are listed in §8 of the paper. From the repository root, after building:

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.BeIonization.LocalRiccati \
  BeIonization.RadialRiccati.hasDerivAt_eval \
  BeIonization.RadialRiccati.Q_ne_iff \
  BeIonization.RadialRiccati.segment_identity \
  BeIonization.RadialRiccati.interior_regular \
  BeIonization.RadialRiccati.closed_segment_regular \
  BeIonization.RadialRiccati.segment_supersolution \
  BeIonization.RadialRiccati.ordinary_junction \
  BeIonization.RadialRiccati.tail_junction \
  BeIonization.RadialRiccati.cut_junction
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.BeIonization.Main \
  BeIonization.riccati_segment
```

## Contents

- `paper/` — 24-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — rational certificates (`cert/`) and superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## Page guide (24-page PDF)

| Content | Pages |
|---|---|
| Introduction, setting, and negative spectral index (§§1–2) | 2–5 |
| Removal and occupation criterion (§3) | 5–10 |
| Trial function, constant screen, and Riccati certificates (§§4–6) | 10–15 |
| Main theorem assembly (§7) | 15 |
| Formalization and trust boundary (§8); Tables 3–5 and Figure 2 | 16–18 |
| Obstructions and research disclosure (§§9–10) | 19–21 |
| Reproducibility and Bernstein criteria (§11 and Appendix A) | 22–23 |
| References | 23–24 |

## See also

Lean sources: [`lean/Conjectures/BeIonization/`](../../lean/Conjectures/BeIonization/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
