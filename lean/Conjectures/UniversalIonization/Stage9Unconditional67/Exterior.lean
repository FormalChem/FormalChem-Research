import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearExtBound
import Conjectures.UniversalIonization.Stage9Unconditional67.Cloud

namespace W4Ionization.Unconditional.Screening.Adaptive
open OAI.CoulombAtom Universal MeasureTheory Filter RealHamiltonian SublinearCoulomb
open private capPairs root_bound cap_int cap_integral cap_nuclear
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearExtTest
open private cap_mono cap_eventually count_memLp count_nonneg cut_sq_le
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearExtBound
open scoped Real Topology
noncomputable section
set_option maxHeartbeats 1200000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy
variable {N Z : ℕ} {u B : ℝ} {ν : Measure Position} [IsFiniteMeasure ν]

-- Keep 25/8 in the removal cost and pass to the actual uncapped pair
-- sum, even when no first radial moment has been assumed.
theorem removal {F : fermionGraph N} (hn : 1 ≤ N)
    (he : WeakEigen Z (E Z N) F) (ht : E Z N ≤ E Z (N-1))
    (hm : formMass (graphFormVector F) = 1) (hu : 0 < u) :
    Integrable (exteriorPairs u) (configLaw F) ∧
    (∫ X, exteriorPairs u X ∂configLaw F) ≤
      Z*(∫ X, exteriorCount u X ∂configLaw F) + 25*N/(8*u) := by
  cases N with
  | zero => omega
  | succ m =>
    have hi (n : ℕ) : Integrable (capPairs u n) (configLaw F) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        cap_int F hu (Nat.cast_nonneg n) i j
    refine monotone_expectation hi (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by unfold pairKernel; positivity))
      (cap_mono u) (fun X => tendsto_const_nhds.congr' ((cap_eventually u X).mono fun _ h => h.symm)) ?_
    intro n
    have hp := lipschitz_removal (Nat.cast_nonneg Z) he
      (ht.trans_eq (E_eq_variational Z m)) hm (exteriorRoot_lip hu n)
      (root_bound u (Nat.cast_nonneg n))
    simp only [NNReal.coe_mk] at hp
    rw [cap_integral F hu (Nat.cast_nonneg n)]
    refine hp.trans (add_le_add (mul_le_mul_of_nonneg_left
      (cap_nuclear F hu (Nat.cast_nonneg n)) (Nat.cast_nonneg Z)) (le_of_eq ?_))
    rw [div_pow,mul_pow,Real.sq_sqrt hu.le]
    ring

theorem shell_count {z : ℝ} (hz : 0 < z) (hu : 0 < u) {X : Configuration N}
    (h0 : ∀ i, X i ≠ 0) :
    (N:ℝ) ≤ exteriorCount u X +
      (15*u/2) * cross (cloud z X) (hpsSphere 0 (15*u/2)) := by
  let R := 15*u/2
  have hr : 0 < R := by unfold R; positivity
  have hb := shell_bound (0:Position) hr
  have h (i : Fin N) :
      1 ≤ exteriorCut u (X i)^2 +
        R * cross (hpsSphere (X i) (shellRadius z (X i))) (hpsSphere 0 R) := by
    rw [cross_potential hb]
    rcases le_or_gt (5*u) ‖X i‖ with hi|hi
    · rw [exterior_one hu hi,one_pow]
      exact le_add_of_nonneg_right (mul_nonneg hr.le (integral_nonneg (potential_nonneg _)))
    have hd : shellRadius z (X i) ≤ ‖X i‖/2 := by
      rw [shellRadius,ite_eq_right (h0 i)]
      exact min_le_left _ _
    have he : ∀ᵐ y ∂hpsSphere (X i) (shellRadius z (X i)), potential (hpsSphere 0 R) y = 1/R := by
      filter_upwards [shell_support (X i) (shellRadius_pos hz _)] with y hy
      rw [potential,hpsSphere_newton _ _ hr,sub_zero,max_eq_left]
      have hh := norm_le_norm_add_norm_sub (X i) y
      rw [norm_sub_rev] at hh
      unfold R
      linarith only [hh,hy,hd,hi]
    rw [integral_congr_ae he,integral_const,probReal_univ,one_smul,mul_one_div,div_self hr.ne']
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [cloud_cross hb]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← Finset.mul_sum,exteriorCount,R] using hs

theorem exterior_mass {z : ℝ} (hz : 0 < z) (hν : BoundedPotential ν B)
    (hm : ν.real Set.univ = z) (hu : 0 < u) {X : Configuration N} (h0 : ∀ i, X i ≠ 0) :
    (N:ℝ) ≤ z + exteriorCount u X + √15*√u*√(D (cloud z X) ν) := by
  let R := 15*u/2
  have hr : 0 < R := by unfold R; positivity
  have hb := shell_bound (0:Position) hr
  have hf := (cloud_bound hz X).finite hν
  have hzero : BoundedPotential (0 : Measure Position) 0 :=
    ⟨fun _ => by simp,fun _ => by simp,fun _ => by simp [potential]⟩
  have hcs := coulomb_cauchy hf hb hzero
  have e (μ : Measure Position) [IsFiniteMeasure μ] : cross μ 0 = 0 := by simp [cross]
  have he : D (hpsSphere 0 R) 0 = 1/R/2 := by
    rw [D,shell_self _ hr,e,e]
    ring
  rw [he,e,e,sub_zero,sub_zero] at hcs
  have hd := signed_positive hf
  have hs : R * (cross (cloud z X) (hpsSphere 0 R) - cross ν (hpsSphere 0 R)) ≤
      √15*√u*√(D (cloud z X) ν) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt hu.le,Real.sq_sqrt (by norm_num)]
    refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg R)).trans_eq ?_
    field_simp
    unfold R
    ring
  have hn := mul_le_mul_of_nonneg_left (cross_le (μ := ν) hb) hr.le
  rw [hm,show R*(z*(1/R)) = z by field_simp] at hn
  have hc := shell_count hz hu h0
  change _ ≤ _ + R * cross _ (hpsSphere 0 R) at hc
  linarith only [hc,hn,hs]

end
end W4Ionization.Unconditional.Screening.Adaptive
