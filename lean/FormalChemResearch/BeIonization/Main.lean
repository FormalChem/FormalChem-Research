module

public import FormalChemResearch.BeIonization.Analysis.Junction
public import FormalChemResearch.BeIonization.Model.Spectral
public import FormalChemResearch.BeIonization.Certificate.RiccatiData

/-!
The four primary ionization theorems use the exact five-field `AtomicSpectralModel`.
The `_of_quantum` corollaries are compatibility specializations through the fixed-Hilbert-space
`QuantumHamiltonianSpectralModel`; they add no hypotheses to the primary statements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace BeIonization

open RiccatiData

section SpectralConsequences

private theorem energy_le_neutral (M : AtomicSpectralModel) (n : ℕ) (hn : 4 ≤ n) :
    M.E n ≤ M.E 4 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (M.hvz_mono (n + 1) (by omega)).trans ih

theorem be_nonbinding_ge_seven (M : AtomicSpectralModel) :
    ∀ N : ℕ, 7 ≤ N → M.E N = M.E (N - 1) ∧ ¬M.HasEigenLeThreshold N := by
  intro N hN
  have hEnergy : M.E (N - 1) ≤ -(289 / 20 : ℝ) := calc
    M.E (N - 1) ≤ M.E 4 := energy_le_neutral M (N - 1) (by omega)
    _ ≤ NeutralBeTrial.slater1s22s2Energy 4 1 :=
      M.rayleigh_ritz_1s2_2s2 4 1 (by norm_num) (by norm_num)
    _ ≤ -(289 / 20 : ℝ) := NeutralBeTrial.neutral_be_upper_bound
  have hS0 : M.radialNegIndex 0 (-102 / 25) = 0 := by
    apply nonpos_iff_eq_zero.mp
    simpa only [certS0_ell, certS0_tau, certS0_cuts_len, Nat.cast_zero] using
      M.riccati_supersolution certS0 certS0_valid
  have hS1 : M.radialNegIndex 0 (-81 / 100) ≤ (1 : ENat) := by
    simpa only [certS1_ell, certS1_tau, certS1_cuts_len, Nat.cast_one] using
      M.riccati_supersolution certS1 certS1_valid
  have hS2 : M.radialNegIndex 0 (-2 / 5) ≤ (2 : ENat) := by
    simpa only [certS2_ell, certS2_tau, certS2_cuts_len, Nat.cast_ofNat] using
      M.riccati_supersolution certS2 certS2_valid
  have hP0 : M.radialNegIndex 1 (-2 / 5) ≤ 0 := by
    simpa only [certP0_ell, certP0_tau, certP0_cuts_len, Nat.cast_zero] using
      M.riccati_supersolution certP0 certP0_valid
  have hHigher (ell : ℕ) (hell : 1 ≤ ell) : M.radialNegIndex ell (-2 / 5) = 0 :=
    nonpos_iff_eq_zero.mp ((M.radial_index_mono_ell ell (-2 / 5) hell).trans hP0)
  refine M.quadratic_removal_constant_screen N (-(289 / 20)) (4 / 7)
    (-102 / 25) (-81 / 100) (-2 / 5) (49 / 200) (by omega) hEnergy
    (by norm_num) (by norm_num) (by norm_num)
    (HomogeneousBe7.constant_screen_ge_seven N hN) hS0 hS1 hS2 hHigher ?_
  have hReal : (7 : ℝ) ≤ N := by exact_mod_cast hN
  linarith only [hReal]

theorem be_nonbinding_seven (M : AtomicSpectralModel) :
    M.E 7 = M.E 6 ∧ ¬M.HasEigenLeThreshold 7 :=
  be_nonbinding_ge_seven M 7 (by omega)

theorem be_nonbinding_eight (M : AtomicSpectralModel) :
    M.E 8 = M.E 7 ∧ ¬M.HasEigenLeThreshold 8 :=
  be_nonbinding_ge_seven M 8 (by omega)

theorem be_ionization_bound_le_six (M : AtomicSpectralModel) :
    ∀ N : ℕ, M.E N < M.E (N - 1) → N ≤ 6 := by
  intro N hBinding
  by_contra hN
  exact hBinding.ne (be_nonbinding_ge_seven M N (by omega)).1

section QuantumSpecialization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem be_nonbinding_ge_seven_of_quantum (M : QuantumHamiltonianSpectralModel H) :
    ∀ N : ℕ, 7 ≤ N →
      M.groundEnergy N = M.groundEnergy (N - 1) ∧ ¬M.HasEigenLeThreshold N :=
  be_nonbinding_ge_seven M.toAtomicSpectralModel

theorem be_nonbinding_seven_of_quantum (M : QuantumHamiltonianSpectralModel H) :
    M.groundEnergy 7 = M.groundEnergy 6 ∧ ¬M.HasEigenLeThreshold 7 :=
  be_nonbinding_seven M.toAtomicSpectralModel

theorem be_nonbinding_eight_of_quantum (M : QuantumHamiltonianSpectralModel H) :
    M.groundEnergy 8 = M.groundEnergy 7 ∧ ¬M.HasEigenLeThreshold 8 :=
  be_nonbinding_eight M.toAtomicSpectralModel

theorem be_ionization_bound_le_six_of_quantum (M : QuantumHamiltonianSpectralModel H) :
    ∀ N : ℕ, M.groundEnergy N < M.groundEnergy (N - 1) → N ≤ 6 :=
  be_ionization_bound_le_six M.toAtomicSpectralModel

end QuantumSpecialization

theorem be_energy_plateau (M : AtomicSpectralModel) :
    ∀ N : ℕ, 6 ≤ N → M.E N = M.E 6 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    calc
      M.E (N + 1) = M.E ((N + 1) - 1) := (be_nonbinding_ge_seven M (N + 1) (by omega)).1
      _ = M.E N := by simp
      _ = M.E 6 := ih

theorem occupation_margin (N : ℕ) :
    2 * (-102 / 25 : ℝ) + 2 * (-81 / 100 : ℝ) + ((N : ℝ) - 4) * (-2 / 5 : ℝ) +
      (N : ℝ) * (4 / 7 : ℝ) - (1 / 2 : ℝ) * (-(289 / 20 : ℝ)) =
      -191 / 200 + (6 / 35 : ℝ) * N := by
  ring

end SpectralConsequences

open RadialRiccati Bernstein

theorem riccati_segment (s : RiccatiCert) (hs : RiccatiCertValid s)
    (l h : ℚ × ℚ) (hp : (l, h) ∈ s.knots.zip s.knots.tail)
    (x : ℝ) (hl : (l.1 : ℝ) < x) (hh : x < (h.1 : ℝ)) :
    0 < x ∧ Q s x ≠ 0 ∧
    HasDerivAt (segmentY s l h) (deriv (segmentY s l h) x) x ∧
    x * radialA x ^ 2 * Q s x ^ 2 *
      (2 * W s x - deriv (segmentY s l h) x - segmentY s l h x ^ 2) =
        evalPolyReal (riccatiSegmentPoly s l h) x ∧
    deriv (segmentY s l h) x + segmentY s l h x ^ 2 ≤ 2 * W s x := by
  obtain ⟨hx, hq⟩ := interior_regular hs hp hl hh
  obtain ⟨hd, hi⟩ := segment_supersolution hs hp hl.le hh.le hx hq
  exact ⟨hx, hq, hd, segment_identity s l h x hx.ne' hq, hi⟩

end BeIonization
