# He⁻ exact sharp bound Nc(2)=2 — Feshbach/Hardy/IMS spectral probe

Working dir: `attempts/Conjectures/W4_IonizationSublinear/probes/he3_feshbach_exact/`
Constraints met: pure CPU (≤4 BLAS threads), Python `-B`, numpy only (no scipy in this
env; the Be probe's scipy code was reimplemented in numpy), no GPU/Slurm/pip/git.

Note on the cited reference: I did **not** fetch `hexagonmath.org/...2611.00325v1` (external
URL, and it does not resolve to a verifiable source). The argument below is a self-contained
Feshbach–Schur / Birman–Schwinger / Hardy / IMS construction.

---

## Bottom line

**This session did NOT produce a complete machine-checked proof of He⁻ non-existence, and the
"world-first complete Lean proof" is not in hand.** What it produced is a feasibility probe
that (a) establishes two sector pieces at a rigorous, Lean-formalizable level, (b) gives strong
variational evidence for the decisive sector, and (c) shows the four-sector architecture closes
*in the limit* with every sign correct and real margin. Three certified lower bounds and the
Lean formalization remain as genuine work.

Physics check: the conclusion being targeted (He⁻ has no bound state below the He(1s²)+e⁻
threshold, i.e. Nc(2)=2) is correct and textbook; the famous He⁻ 1s2s2p ⁴P° state lies below
the He(1s2s ³S) threshold but **above** the He ground state, so it autodetaches — consistent
with everything below.

---

## Primary target: He⁻ (N=3, Z=2), threshold E(2,2) = −2.903724 Ha

Route A (exterior/interior IMS split by k = #electrons inside B(0,R₁), Feshbach on the k=2
sector, Dirichlet ball on k=3) is the one that closes. Routes B/C were not pursued separately:
Route C's reference is unverifiable, and Route A already yields the clean structure B was
hoping for (the Feshbach polarization lives on the single outer coordinate, no full-ℝ⁹ weight).

### Sector pieces

| sector k | content | floor used | status |
|---|---|---|---|
| k=0 | 3 e⁻ outside r>R₁ | −6/R₁ (each −2/r≥−2/R₁, KE≥0, repulsion≥0) | **rigorous, elementary** |
| k=1 | He⁺ core + 2 outer e⁻ | E(He⁺)+E(H⁻) = −2.0−0.5278 = **−2.528** (Newton: outer e⁻ see net +1) | needs clean HVZ shell statement |
| k=2 | He(1s²) + 1 outer e⁻ | **E(2,2)** (Feshbach + Hardy positivity of the outer operator) | outer positivity **rigorous**; needs certified α + multipole remainder |
| k=3 | 3 e⁻ in B(0,R₂) | E_box(3,2), variational upper bound only | needs certified **lower** bound (PQG dual) |

Since the k=2 floor equals the threshold exactly (marginal binder) and k=0,1 floors sit above
it for R₁≳2.4, `min_k = E(2,2)`, and IMS gives
`inf spec H₃,₂ ≥ E(2,2) − ε(L)`, `ε(L)=3π²/(8L²)`, `L=R₂−R₁`.
As `R₂→∞` (R₁ fixed ≥ 2.352), `ε→0`, so `inf spec ≥ E(2,2)`; combined with the trivial
`inf spec ≤ E(2,2)` this gives Nc(2)=2. The architecture is sound. (`ims_budget.json`)

### What is rigorous now (Lean-formalizable as stated)

1. **Outer-electron positivity (k=2), 1D Birman–Schwinger.** `birman_schwinger_1d.py`.
   For `A = −½Δ − α/(2r⁴)` on `(R₁,∞)`, Dirichlet at R₁:
   - Hardy (analytic): `A ≥ 1/(8r²) − α/(2r⁴) ≥ 0` for `r ≥ 2√α = 2.352` Bohr.
   - Numeric (Sturm count, grid-converged to 32000 pts): the true critical Dirichlet point is
     universal, `R₁* = c*·√α` with `c* = 0.3171` (α-independent to 4e-4), i.e. `R₁* ≈ 0.37` Bohr
     — Hardy's 2√α is very conservative, giving large slack.
   So the third electron cannot bind through the induced-dipole well for any R₁ ≥ 2.352.

2. **Monopole cancellation (k=2 direct term), Newton's theorem.** `he_density_monopole.py`.
   He ground-state 1-RDM built from CI (trace = 2.000000, radial-density norm = 2.000000).
   `V_direct(r₃) = (Q_in−2)/r₃ + 4π∫_{r₃}^∞ n r dr` decays exponentially: −0.223 (r=1) →
   −7.2e-4 (r=3) → −7.8e-5 (r=4). It is ≥10–34× smaller than `α/(2r⁴)` already at r≥3, so the
   polarization tail dominates — exactly the Feshbach premise.

3. **Quartet S=3/2 sector.** `he_ball_energies.py`. E_box(3,2; S=3/2) → −2.1666 Ha at R=20,
   i.e. **+0.715 Ha above** E(2,2). Spatially antisymmetric, so Pauli forbids triple 1s
   occupancy; trivially non-binding (even a crude lower bound clears +0.7 Ha).

### Decisive numerical evidence (variational upper bounds, not yet a proof)

**k=3 ball energies.** `he_ball_energies.json`, consistent s+p_z basis, B(0,R):

| R | E_box(2,2) | E_box(3,2) doublet | Δ=E(3,2)−E(2,2) | π²/2R² | ratio |
|---|---|---|---|---|---|
| 6 | −2.88460 | −2.65658 | +0.22802 | 0.13708 | 1.66 |
| 10 | −2.88337 | −2.81626 | +0.06711 | 0.04935 | 1.36 |
| 20 | −2.88178 | −2.86746 | +0.01432 | 0.01234 | 1.16 |
| 50 | −2.88100 | −2.87887 | +0.00213 | 0.00197 | 1.08 |

Δ(R) stays **positive** everywhere and tracks the free-particle box energy π²/(2R²). Fit
`Δ = 5.81/R² − 0.0003`: the R→∞ intercept is **−0.3 mHa ≈ 0** (within basis noise). This is the
signature of a *marginally unbound* third electron — binding energy zero, He⁻ sitting at the
He+e⁻ threshold. A truly bound anion (cf. H⁻, Li⁻ bind by ~0.02–0.03 Ha) would give a clearly
negative intercept. Caveat: these are variational **upper** bounds (the s+p_z basis recovers
~half the high-ℓ correlation, so absolute E(2,2)=−2.882 sits ~21 mHa above exact −2.9037); the
*difference* Δ is the robust, same-basis signal, but it is not a lower bound.

**He dipole polarizability** (finite field, R=20): α = **1.387 a₀³** vs reference 1.38319 —
0.3% high (the p-waves carry the dipole response). Needed for the k=2 polarization coefficient.

### Gaps to a complete proof (honest list)

- **k=3 certified lower bound.** CI gives only upper bounds here. A PQG/CI dual certificate
  (as already done for Be in `newtool_feshbach_be2m/certify.py`) is required to turn
  E_box(3,2) > E(2,2) into a theorem.
- **k=2 Feshbach rigor.** Need a certified **upper** bound on α (variational α is a lower
  bound; a closure/Temple upper bound is required) plus explicit control of the higher-multipole
  (quadrupole …) remainder beyond −α/(2r⁴), and the exponential monopole tail bound.
- **k=1 HVZ statement.** The Newton-screening "outer electrons see net +1" step needs a clean
  rigorous form across the finite cutoff shell (physically safe; margin +0.376 Ha).
- **IMS constant.** `3π²/(8L²)` should be derived for the specific partition of unity.
- **Lean 4.34.1 formalization** of all of the above — not started.

---

## Secondary target (20%): can Feshbach–Schur close Be²⁻?

`be2m_feshbach_verdict.py`, `be2m_feshbach_verdict.json`.

**Verdict: NO for a single clean Cauchy–Schwarz / operator-norm Feshbach–Schur step. This is a
looseness barrier, not a fundamental one — and it is moot because the box is already closed.**

- The box is **already rigorous** via the project's PQG dual: certified lower bound
  **−14.4806 Ha** at R=25, N=6, above the neutral-Be threshold −14.667356, margin **+0.187 Ha**.
  Feshbach–Schur is an alternative, not a necessity.
- The Schur term `T = ⟨ψ_P|HQ(QHQ−z)⁻¹QH|ψ_P⟩` is finite (`Hψ_P∈L²` for a smooth confined
  core), and `T ≤ ‖QHψ_P‖²/gap` with the certified `gap = QHQ−z ≥ 0.889`. But `‖QHψ_P‖²` is the
  full energy variance of H in the core trial, dominated by the **uncancelled e–e Coulomb cusp**
  (a plain core violates the Kato e–e cusp); collapsing the resolvent to the single gap
  over-weights that high-energy tail.
- Quantified in neutral He (computable, numpy): the gap-collapsed Cauchy–Schwarz term overshoots
  the true second-order term by **×3.5–4.4** even in a cusp-truncated basis (worse in the
  continuum). Against Be²⁻'s +0.187 Ha margin with a true Schur of 0.079 Ha, a ≥4× overshoot
  (→ ~0.32 Ha) blows the margin.
- **Viable closures:** (a) the PQG certified lower bound already in hand; (b) a
  cusp-corrected/Jastrow core projector P so `Hψ_P` loses the e–e singularity (cuts the
  variance); (c) a Temple / spectrally-weighted second-order bound keeping the resolvent
  weighting instead of the gap.

---

## Files

- `hecore.py` — numpy-only He (Z=2) Dirichlet-ball basis + dense full-CI (port of the Be
  `orbitals.py` machinery). Validation: N=1 → −2.000000 (He⁺), N=2 → −2.8829 (s+p_z).
- `birman_schwinger_1d.py` / `.json` — outer-electron positivity, Hardy threshold, universal c*.
- `he_ball_energies.py` / `.json` — E_box(1,2),(2,2),(3,2) doublet+quartet, Δ(R) extrapolation, α.
- `he_density_monopole.py` / `.json` — 1-RDM density, Newton monopole-cancellation tail.
- `ims_budget.py` / `.json` — four-sector IMS budget and limit argument.
- `be2m_feshbach_verdict.py` / `.json` — secondary target with computable He mechanism demo.

All energies are floating-point Galerkin / finite-difference quantities; none are interval-
certified. Status tags used here: **rigorous** (analytic or grid-converged sign test),
**variational upper bound**, **needs certification**.
