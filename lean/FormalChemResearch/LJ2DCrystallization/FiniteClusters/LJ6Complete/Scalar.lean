module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Attainment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


-- Lower support on the attractive tail, with a one-sided correction
-- for the error in the affine prediction of the squared length.
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Scalar_tail4_support {x : ℝ} (lo : 268/100 ≤ x) :
    ljPair 4 + Curvature.g 4*(x-4) - 4/100*(x-4)^2 ≤ ljPair x := by
  have hx : 0 < x := by linarith
  have id : ljPair x - (ljPair 4 + Curvature.g 4*(x-4) - 4/100*(x-4)^2) =
    (x-4)^2 * ((x-268/100)^6/25 + 3175059*(x-268/100)^5/5120000 + 100838539*(x-268/100)^4/25600000 + 4148475367*(x-268/100)^3/320000000 + 183267989223*(x-268/100)^2/8000000000 + 39992816793639*(x-268/100)/2000000000000 + 318466458120323/50000000000000) / x^6 := by
    unfold ljPair Curvature.g
    field_simp
    ring
  rw [← sub_nonneg,id]
  have := sub_nonneg.mpr lo
  positivity

theorem diagonal_support {x d : ℝ} (lo : 268/100 ≤ x) (hd : 0 ≤ d) :
    ljPair 4 + Curvature.g 4*(x+d-4) - 4/100*(x+d-4)^2 - 13/100*d ≤ ljPair x := by
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Scalar_tail4_support lo
  unfold Curvature.g at t ⊢
  linarith only [t,mul_le_mul_of_nonneg_right lo hd,sq_nonneg d,hd]

theorem end_support {x z d : ℝ} (lo : 268/100 ≤ x) (hd : 0 ≤ d) (h : z ≤ x+d) :
    ljPair 3 + Curvature.g 3*(z-3) - 8/100*(z-3)^2 - 13/100*d ≤ ljPair x := by
  rcases le_total x z with m|m
  · have t := Five.outer lo (sub_nonneg.mpr m)
    rw [add_sub_cancel] at t
    linarith only [t,h]
  rcases le_total (268/100) z with a|a
  · have t := Five.outer a (le_refl (0:ℝ))
    have b := ljPair_strictMonoOn.monotoneOn (show 1 ≤ z by linarith) (show 1 ≤ x by linarith) m
    linarith only [t,b,hd]
  · have b := ljPair_strictMonoOn.monotoneOn (show (1:ℝ) ≤ 268/100 by norm_num)
      (show 1 ≤ x by linarith) lo
    have t := Five.outer (le_refl (268/100:ℝ)) (le_refl (0:ℝ))
    unfold Curvature.g at t ⊢
    linarith only [t,b,hd,a,sq_nonneg (z-268/100)]

theorem narrow {q : ℝ} (hp : 0 < q) (h : ljPair q + 1 ≤ 242/1000) :
    Five.band q ∧ q ≤ 126/100 := by
  have t := Five.short hp (show Five.loss q ≤ 34/100 by unfold Five.loss; linarith)
  refine ⟨t.1,?_⟩
  by_contra! l
  have b := ljPair_strictMonoOn (show (1:ℝ) ≤ 126/100 by norm_num) (show 1 ≤ q by linarith) l
  linarith [show -(758:ℝ)/1000 ≤ ljPair (126/100) by norm_num [ljPair]]

theorem coarse {x : ℝ} (p : 0 < x) (h : x ≤ 126/100) (k : ℝ) (hk : 0 ≤ k) :
    18/5*(x-1)^2 - k*(x-1) - k^2/(108/5) ≤ ljPair x+1 := by
  have id : ljPair x + 1 = ((x^2+x+1)/x^3)^2*(x-1)^2 := by
    unfold ljPair
    field_simp
    ring
  rw [id]
  rcases le_total x 1 with l|l
  · have m : 3 ≤ (x^2+x+1)/x^3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right l (sq_nonneg x),mul_le_mul_of_nonneg_right l p.le]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) m 2)
      (sq_nonneg (x-1)),sq_nonneg (54/5*(x-1)+k)]
  · have m : 19/10 ≤ (x^2+x+1)/x^3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h (sq_nonneg x),mul_le_mul_of_nonneg_right h p.le,h]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) m 2)
      (sq_nonneg (x-1)),mul_nonneg hk (sub_nonneg.mpr l),sq_nonneg k,sq_nonneg (x-1)]

theorem fine {x : ℝ} (p : 0 < x) (h : x ≤ 109/100) (k : ℝ) (hk : 0 ≤ k) :
    28/5*(x-1)^2 - k*(x-1) - k^2/(68/5) ≤ ljPair x+1 := by
  have id : ljPair x + 1 = ((x^2+x+1)/x^3)^2*(x-1)^2 := by
    unfold ljPair
    field_simp
    ring
  rw [id]
  rcases le_total x 1 with l|l
  · have m : 3 ≤ (x^2+x+1)/x^3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right l (sq_nonneg x),mul_le_mul_of_nonneg_right l p.le]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) m 2)
      (sq_nonneg (x-1)),sq_nonneg (34/5*(x-1)+k)]
  · have m : 12/5 ≤ (x^2+x+1)/x^3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h (sq_nonneg x),mul_le_mul_of_nonneg_right h p.le,h]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) m 2)
      (sq_nonneg (x-1)),mul_nonneg hk (sub_nonneg.mpr l),sq_nonneg k,sq_nonneg (x-1)]


end
end MorseAnd2DLJ.Six
