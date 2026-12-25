module

public import FormalChemResearch.UniversalIonization.Neutrality.Main
public import FormalChemResearch.UniversalIonization.Neutrality.Radial
public import FormalChemResearch.UniversalIonization.Finite
public import FormalChemResearch.UniversalIonization.Certificates
public import FormalChemResearch.UniversalIonization.Fermion
public import FormalChemResearch.UniversalIonization.Filling
public import FormalChemResearch.UniversalIonization.Branches
public import FormalChemResearch.UniversalIonization.Critical

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization

/-- Reduction only. The small-charge estimate and large-charge radial
inequalities must both be established for the concrete Hamiltonian. -/
theorem eigen_bound_of_estimates {Z N : ℕ} (hz : 1 ≤ Z)
    (small : (Z : ℝ) ^ (1/14 : ℝ) ≤ 50 →
      (N : ℝ) ≤ 100000/94807*Z + 34/5*(Z : ℝ) ^ (1/3 : ℝ))
    (large : 50 < (Z : ℝ) ^ (1/14 : ℝ) → Z < N →
      ∃ m, RadialEstimates (scale42 Z) N m) :
    (N : ℝ) ≤ Z + 160*(Z : ℝ) ^ (6/7 : ℝ) := by
  have hz' : (1 : ℝ) ≤ Z := by exact_mod_cast hz
  by_cases hs : (Z : ℝ) ^ (1/14 : ℝ) ≤ 50
  · exact (small hs).trans (small_charges hz' hs)
  by_cases hn : N ≤ Z
  · exact (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨m, hm⟩ := large (lt_of_not_ge hs) (lt_of_not_ge hn)
  obtain ⟨h42, h36, _, h3⟩ := dictionary (Nat.cast_nonneg Z)
  have h := excess_of_radial_estimates (show 50 ≤ scale42 Z ^ 3 by rw [h3]; exact le_of_not_ge hs) hm
  rwa [h42, h36] at h

theorem critical_of_estimates {Z : ℕ} {E : ℕ → ℝ} {eigen : ℕ → Prop} (hz : 1 ≤ Z)
    (flat : ∀ n, Z < n → ¬ eigen n → E n = E (n-1))
    (small : ∀ n, eigen n → (Z : ℝ) ^ (1/14 : ℝ) ≤ 50 →
      (n : ℝ) ≤ 100000/94807*Z + 34/5*(Z : ℝ) ^ (1/3 : ℝ))
    (large : ∀ n, eigen n → 50 < (Z : ℝ) ^ (1/14 : ℝ) → Z < n →
      ∃ m, RadialEstimates (scale42 Z) n m) :
    (criticalNumber E : ℝ) ≤ Z + 160*(Z : ℝ) ^ (6/7 : ℝ) :=
  critical_of_eigen (le_add_of_nonneg_right (by positivity))
    (fun n he => eigen_bound_of_estimates hz (small n he) (large n he)) flat

theorem beyond_bound {E : ℕ → ℝ} {Z : ℕ} {L : ℝ} {eigen : ℕ → Prop}
    (hL : (Z : ℝ) ≤ L) (bound : ∀ n, eigen n → (n : ℝ) ≤ L)
    (flat : ∀ n, Z < n → ¬ eigen n → E n = E (n-1)) {n : ℕ} (hn : L < n) :
    E n = E (n-1) ∧ ¬ eigen n := by
  have he : ¬ eigen n := fun h => hn.not_ge (bound n h)
  exact ⟨flat n (Nat.cast_lt.mp (hL.trans_lt hn)) he, he⟩

open Filter Topology in
theorem neutrality_of_bounds (C : ℕ → ℕ) (lower : ∀ z, 1 ≤ z → z ≤ C z)
    (upper : ∀ z, 1 ≤ z → (C z : ℝ) ≤ z + 160*(z : ℝ)^(6/7 : ℝ)) :
    Tendsto (fun z : ℕ => (C z : ℝ)/z) atTop (𝓝 1) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/7 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun z : ℕ => 1+160*(z : ℝ)^(-(1/7 : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (h.const_mul 160).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with z hz
    have hp : (0:ℝ) < z := by exact_mod_cast hz
    exact (le_div_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast lower z hz)
  · filter_upwards [eventually_ge_atTop 1] with z hz
    have hp : (0:ℝ) < z := by exact_mod_cast hz
    apply (div_le_iff₀ hp).mpr
    rw [add_mul, one_mul, mul_assoc, ← Real.rpow_add_one hp.ne',
      show -(1/7 : ℝ)+1 = 6/7 by norm_num]
    exact upper z hz

open AtomicIonization.RealHamiltonian

/-- Theorem 1 for the spectral bottom of the self-adjoint Coulomb Hamiltonian. -/
theorem universal_ionization_67_refined (Z : ℕ) (hz : 1 ≤ Z) :
    (ionizationNumber Z : ℝ) ≤ Z + 160*(Z : ℝ)^(6/7 : ℝ) :=
  AtomicIonization.Unconditional.universal_ionization_67_refined Z hz

theorem universal_ionization_67 (Z : ℕ) (hz : 1 ≤ Z) :
    (ionizationNumber Z : ℝ) ≤ Z + (16077/100)*(Z : ℝ)^(6/7 : ℝ) :=
  (universal_ionization_67_refined Z hz).trans (strict_gain (by exact_mod_cast hz)).1.le

theorem threshold_bound (Z N : ℕ) (hz : 1 ≤ Z) (he : HasEigenLeThreshold Z N) :
    (N : ℝ) ≤ Z + 160*(Z : ℝ)^(6/7 : ℝ) :=
  AtomicIonization.Unconditional.Screening.Refined.eigen_bound Z N hz he

theorem nonbinding (Z N : ℕ) (hz : 1 ≤ Z) (hn : Z + 160*(Z : ℝ)^(6/7 : ℝ) < N) :
    E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N :=
  AtomicIonization.Unconditional.real_asymptotic_neutrality_67_from_stage7 Z N hz hn

end UniversalIonization
