# An Improved Rigorous Ionization Bound for Beryllium (N_c(4) <= 6) via a Zero-Box Constant-Screen Proof

An improved rigorous ionization bound for beryllium, $N_c(4) \le 6$, via a zero-box constant-screen proof and machine-checked certificates in Lean 4. The argument improves Lieb's 1984 bound with a single $N$-uniform constant-screen removal and a $+49/200$ Ha occupation margin.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Lean Cert + Analytic Paper
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/BeIonization/`](../../lean/FormalChemResearch/BeIonization/)
- **Toolchain and upstream libraries:** Lean 4.36.0 · Mathlib v4.36.0 · `chemlib@v0.29.0` · `FormalChem@v0.6.3`
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The v4 root library `lean/FormalChemResearch/BeIonization/` comprises 11 modules (including `Audit.lean`), 1,999 lines, 114 theorem declarations (64 public and 50 private), and 39 `#print axioms` audited declarations, all on the standard axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry`/`admit`/`axiom`/`native_decide`. `Audit.lean` reports 6 in `Certificate/Bernstein`, 4 in `Model/Trial`, 4 in `Reduction/Screen`, 1 in `Reduction/Radial`, 4 in `Certificate/RiccatiData`, 9 local Riccati and junction lemmas (`Analysis/LocalRiccati`, `Analysis/Junction`), and 11 in `Main`. The local Riccati proof covers six lemmas in `Analysis/LocalRiccati.lean`, three junction lemmas in `Analysis/Junction.lean`, and `riccati_segment` in `Main.lean`, all `standard_only`.

On each open knot interval the kernel proves $r>0$, $Q(r)\ne0$, a genuine `HasDerivAt`, the exact identity $R_{\mathrm{seg}}=r a^2Q^2(2W-y'-y^2)$, and $y'+y^2\le2W$ from the segment certificate. It verifies the matching one-sided limits at ordinary nodes and the tail junction. At a cut $c$, $Q(c)=0$ and $y(r)-1/(r-c)$ tends to zero from both sides.

The four primary headline results (`be_nonbinding_ge_seven`, `be_nonbinding_seven`, `be_nonbinding_eight`, `be_ionization_bound_le_six`) still assume the original five-field `AtomicSpectralModel`, unchanged and unweakened. Its five continuous analytic fields are HVZ monotonicity, closed-shell Rayleigh–Ritz, weighted particle removal with Pauli/Ky Fan occupation, centrifugal negative-index monotonicity, and the Riccati supersolution-to-negative-index criterion. These fields are justified in the paper or its references, not proved in Lean for the Coulomb operator. Four additional `_of_quantum` corollaries (`be_nonbinding_ge_seven_of_quantum`, `be_nonbinding_seven_of_quantum`, `be_nonbinding_eight_of_quantum`, `be_ionization_bound_le_six_of_quantum`) specialize the same headlines to `QuantumHamiltonianSpectralModel H` through `toAtomicSpectralModel`, inheriting the primary statements without changing them; `be_energy_plateau` and `occupation_margin` are also proved in `Main.lean`. No `Nonempty AtomicSpectralModel` witness is proved in Lean. The rational certificate data are in `evidence/cert/`. The $N=6$ Hylleraas--Temple bound $E(2,4)>-13.655794$~Ha reported in §9 is conditional on $\lambda_2\ge-10$~Ha for the spin-antisymmetric second eigenvalue of $H_{2,4}$; that lower bound is stated as an explicit hypothesis and is not proved in the paper or the repository. In the $N=6$ regular-tetrahedral channel, with circumradius $\rho$ and $R=\sum_i r_i=4\rho+O(1)$ (the $O(1)$ term includes the two inner electrons), the two-moment form has coefficient $\frac{12}{\sqrt{8/3}}+8-16=3\sqrt6-8\approx-0.6515<0$.

## Verify

```bash
lake build FormalChemResearch.BeIonization.Main FormalChemResearch.BeIonization.Audit
python3 -B scripts/verify.py be-ionization --in-tree-only
```

The local declarations and their source lines are listed in §8 of the paper. From the repository root, after building:

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  FormalChemResearch.BeIonization.Analysis.LocalRiccati \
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
  FormalChemResearch.BeIonization.Main \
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

Lean sources: [`lean/FormalChemResearch/BeIonization/`](../../lean/FormalChemResearch/BeIonization/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
