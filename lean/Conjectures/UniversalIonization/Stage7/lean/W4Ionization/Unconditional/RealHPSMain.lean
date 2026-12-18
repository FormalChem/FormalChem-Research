import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Lieb
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPSKinetic
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPSMeanField
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS445

namespace W4Ionization.Unconditional

private theorem hps_bound_lower {Z : ℕ} (hZ : 1 ≤ Z) :
    (Z : ℝ) + 34 / 5 ≤
      (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * (Z : ℝ) ^ ((1 : ℝ) / 3) := by
  have hz : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hroot : (1 : ℝ) ≤ (Z : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hz (by norm_num)
  linarith only [hz, hroot]

/-- The HPS ionization bound at exponent 89/20 for every positive integer charge. -/
theorem real_fermion_ionization_s445_Z1
    (Z N : ℕ) (hZ : 1 ≤ Z)
    (h : W4Ionization.RealHamiltonian.HasEigenLeThreshold Z N) :
    (N : ℝ) < (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * (Z : ℝ) ^ ((1 : ℝ) / 3) := by
  have hlieb : (N : ℝ) < 2 * Z + 1 :=
    lt_of_not_ge fun hge => (RealHamiltonian.real_lieb_bound Z N hZ hge).2 h
  by_cases hNZ : N ≤ Z
  · linarith only [hps_bound_lower hZ, show (N : ℝ) ≤ Z by exact_mod_cast hNZ]
  by_cases hN : N ≤ 8
  · -- Averaging the two bounds on N gives N < Z + 9/2.
    linarith only [hlieb, hps_bound_lower hZ, show (N : ℝ) ≤ 8 by exact_mod_cast hN]
  obtain ⟨F, k, hd, hkin⟩ := real_hps_kinetic_witness Z N hZ (by omega) (by omega) h
  have inp : Universal.HPSAtomInputS445 (Z : ℝ) N (Universal.beta3D (89 / 20)).toReal
      (hpsRatio (cutState F k)) :=
    { lieb := hlieb
      meanfield := real_hps_meanfield (by omega) F k hd
      kinetic_bound := hkin }
  exact Universal.fermion_ionization_s445_Z1_of_beta3D (by exact_mod_cast hZ) inp le_rfl

/-- At or above the HPS bound the energy equals the one-electron removal
threshold, and there is no eigenvalue at or below it. -/
theorem real_ionization_s445_nonbinding
    (Z N : ℕ) (hZ : 1 ≤ Z)
    (hN : (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * (Z : ℝ) ^ ((1 : ℝ) / 3) ≤ N) :
    W4Ionization.RealHamiltonian.E Z N = W4Ionization.RealHamiltonian.E Z (N - 1) ∧
    ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold Z N := by
  have hnot : ¬ RealHamiltonian.HasEigenLeThreshold Z N :=
    fun h => not_lt_of_ge hN (real_fermion_ionization_s445_Z1 Z N hZ h)
  have hN2 : 2 ≤ N := by
    exact_mod_cast (show (2 : ℝ) ≤ N by
      linarith only [hN, hps_bound_lower hZ, Nat.cast_nonneg (α := ℝ) Z])
  exact ⟨energy_eq_threshold_of_not_hasEigen hZ hN2 hnot, hnot⟩

end W4Ionization.Unconditional
