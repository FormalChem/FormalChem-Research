module

public import FormalChemResearch.UniversalIonization.Spectral.RealAtomicStability
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSMain

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open AtomicIonization AtomicIonization.RealHamiltonian AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 2400000
namespace AtomicIonization.Unconditional.Screening
noncomputable section
attribute [local irreducible] E H energy formEnergy fermionGraph fermionGraphValue graphFormVector
def cutoff (Z : ℕ) : ℝ := Z + 180 * (Z : ℝ) ^ ((8:ℝ)/9)
def Goal : Prop :=
  ∀ Z : ℕ, 1 ≤ Z → ∀ N : ℕ, (N : ℝ) > (Z:ℝ) + 180 * (Z:ℝ)^((8:ℝ)/9) →
    E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N
theorem particleCap {Z N : ℕ} (hz : 1 ≤ Z) (h : HasEigenLeThreshold Z N) :
    N ≤ 2*Z := by
  by_contra! hn
  exact (real_lieb_bound Z N hz (by exact_mod_cast (show 2*Z+1 ≤ N by omega))).2 h
theorem small {Z N : ℕ} (hz : 1 ≤ Z) (hy : (Z:ℝ)^((1:ℝ)/9) ≤ 180)
    (hn : cutoff Z < N) : E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N := by
  have hzp : 0 < (Z:ℝ) := Nat.cast_pos.mpr hz
  have h := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hzp.le ((8:ℝ)/9))
  rw [← Real.rpow_add hzp, show (1:ℝ)/9 + 8/9 = 1 by norm_num, Real.rpow_one] at h
  unfold cutoff at hn
  have hi : (2:ℝ)*Z < N := by linarith only [h,hn]
  have hi' : 2*Z < N := by exact_mod_cast hi
  exact real_lieb_bound Z N hz (by exact_mod_cast (show 2*Z+1 ≤ N by omega))
theorem smallNat {Z N : ℕ} (hz : 1 ≤ Z) (hZ : Z ≤ 180^9) (hn : cutoff Z < N) :
    E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N := by
  apply small hz _ hn
  have h := Real.rpow_le_rpow (Nat.cast_nonneg Z)
    (show (Z:ℝ) ≤ 180^9 by exact_mod_cast hZ) (show (0:ℝ) ≤ 1/9 by norm_num)
  rwa [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 180), show (↑(9:ℕ):ℝ) * (1/9) = 1 by norm_num,
    Real.rpow_one] at h
theorem ground {Z N : ℕ} (hz : 1 ≤ Z) (hn : 1 ≤ N) (h : HasEigenLeThreshold Z N) :
    ∃ F : fermionGraph N, ‖fermionGraphValue N F‖ ^ 2 = 1 ∧ WeakEigen Z (E Z N) F ∧
      E Z N ≤ E Z (N-1) ∧ formEnergy Z (graphFormVector F) = E Z N ∧
      formMass (graphFormVector F) = 1 ∧ SobolevFermion (graphFormVector F) ∧
      formNuclear (graphFormVector F) ≤ 4 * (Z:ℝ)^((4:ℝ)/3) := by
  obtain ⟨F,hfn,hw,ht,he,hv,hm,hs⟩ := normalized_threshold_ground_state hz hn h
  refine ⟨F,hfn,hw,ht,he,hm,hs,?_⟩
  have hp : 0 < (Z:ℝ) := Nat.cast_pos.mpr hz
  have hf := ground_state_virial_filling hp hn hm hv
  have hr : 0 ≤ formRepulsion (graphFormVector F) := by
    unfold formRepulsion
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => ?_
    split
    · exact integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
    · exact le_rfl
  have hpow : (2:ℝ)^((1:ℝ)/3) ≤ 13/10 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hh : (N:ℝ)^((1:ℝ)/3) ≤ 13/10 * (Z:ℝ)^((1:ℝ)/3) := by
    have hq := Real.rpow_le_rpow (Nat.cast_nonneg N)
      (show (N:ℝ) ≤ 2*Z by exact_mod_cast particleCap hz h) (show (0:ℝ) ≤ 1/3 by norm_num)
    rw [Real.mul_rpow (by norm_num) hp.le] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  have ha := mul_le_mul_of_nonneg_left hh (show 0 ≤ (8/9:ℝ)*(11449/10000)*Z^2 by positivity)
  rw [show (4:ℝ)/3 = 1/3+1 by norm_num,Real.rpow_add_one hp.ne']
  apply le_of_mul_le_mul_left _ hp
  linarith only [hr,hf,ha,show 0 ≤ (Z:ℝ)^2*(Z:ℝ)^((1:ℝ)/3) by positivity]

/-- The kinetic estimate applies to each normalized minimizer, by the virial identity. -/
theorem kinetic {Z N : ℕ} (hz : 1 ≤ Z) (hn : 1 ≤ N) (h : HasEigenLeThreshold Z N)
    {F : fermionGraph N} (hm : formMass (graphFormVector F) = 1)
    (he : formEnergy Z (graphFormVector F) = E Z N) :
    formKinetic (graphFormVector F) = -E Z N ∧
    formKinetic (graphFormVector F) ≤
      (11449 / 10000 : ℝ) * (Z : ℝ)^2 * (N : ℝ)^((1:ℝ)/3) := by
  have hv := ground_state_virial (Nat.cast_nonneg Z) hn hm (he.trans (E_eq_variational Z N))
  rw [formEnergy_parts] at he
  have ht : formKinetic (graphFormVector F) = -E Z N := by linarith only [he,hv]
  obtain ⟨_,_,hk,hb⟩ := real_ground_kinetic_Z73 Z N hz hn h
  rw [hk,min_eq_left (show (N:ℝ) ≤ 2 * Z by exact_mod_cast particleCap hz h)] at hb
  exact ⟨ht, ht.trans_le hb⟩

def LargeCase : Prop :=
  ∀ (Z N : ℕ), 1 ≤ Z → Z < N → N ≤ 2*Z → 180 < (Z:ℝ)^((1:ℝ)/9) →
    ∀ F : fermionGraph N, ‖fermionGraphValue N F‖ ^ 2 = 1 → WeakEigen Z (E Z N) F →
      E Z N ≤ E Z (N-1) → formEnergy Z (graphFormVector F) = E Z N →
      formMass (graphFormVector F) = 1 → SobolevFermion (graphFormVector F) →
      formNuclear (graphFormVector F) ≤ 4 * (Z:ℝ)^((4:ℝ)/3) → (N:ℝ) ≤ cutoff Z

theorem reduction (large : LargeCase) : Goal := by
  intro Z hz N hn
  change cutoff Z < N at hn
  by_cases hy : (Z:ℝ)^((1:ℝ)/9) ≤ 180
  · exact small hz hy hn
  have hzn : Z < N := by
    have : (Z:ℝ) < N := lt_of_le_of_lt (by unfold cutoff; exact le_add_of_nonneg_right (by positivity)) hn
    exact_mod_cast this
  have hno : ¬ HasEigenLeThreshold Z N := by
    intro h
    obtain ⟨F,hfn,hw,ht,he,hm,hs,ha⟩ := ground hz (by omega : 1 ≤ N) h
    exact hn.not_ge (large Z N hz hzn (particleCap hz h) (lt_of_not_ge hy) F hfn hw ht he hm hs ha)
  exact ⟨energy_eq_threshold_of_not_hasEigen hz (by omega) hno,hno⟩

end
end AtomicIonization.Unconditional.Screening
