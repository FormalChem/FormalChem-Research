import PerdewSunSchurPSD.ConstantContactBubble

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory
namespace PerdewSunSchurPSD.ConstantContact

/-- Sharp HLS on the Coulomb form domain, in the half-kernel convention. -/
def SharpCoulombHLS : Prop := ∀ g : Space → ℝ, HasCoulombEnergy g →
  Integrable (fun x => |g x|^(6/5:ℝ)) →
  coulombEnergy g ≤ sharpConst 1 * (∫ x, |g x|^(6/5:ℝ))^(5/3:ℝ)

private theorem holder_bound {ρ f : Space → ℝ} (hn : ∀ x, 0 ≤ ρ x)
    (hi : Integrable ρ) (hf : AdmissibleTrial ρ 0 f) :
    Integrable (fun x => |charge ρ f x|^(6/5:ℝ)) ∧
    (∫ x, |charge ρ f x|^(6/5:ℝ))^(5/3:ℝ) ≤
      (∫ x, ρ x)^(2/3:ℝ) * ∫ x, f x^2 := by
  let X (x : Space) := ρ x^(2/5:ℝ)
  let Y (x : Space) := |f x|^(6/5:ℝ)
  have xn (x : Space) : 0 ≤ X x := Real.rpow_nonneg (hn _) _
  have yn (x : Space) : 0 ≤ Y x := Real.rpow_nonneg (abs_nonneg _) _
  have xp (x : Space) : X x ^ (5/2:ℝ) = ρ x := by
    unfold X
    rw [← Real.rpow_mul (hn _)]
    norm_num
  have yp (x : Space) : Y x ^ (5/3:ℝ) = f x ^ 2 := by
    unfold Y
    rw [← Real.rpow_mul (abs_nonneg _)]
    norm_num [sq_abs]
  have xm : AEStronglyMeasurable X volume :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 2/5)).comp_aestronglyMeasurable hi.aestronglyMeasurable
  have ym : AEStronglyMeasurable Y volume :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 6/5)).comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable hf.measurable)
  have ex (x : Space) : |charge ρ f x|^(6/5:ℝ) = X x * Y x := by
    unfold charge X Y a
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (hn x) _),
      Real.mul_rpow (Real.rpow_nonneg (hn x) _) (abs_nonneg _),← Real.rpow_mul (hn x)]
    norm_num
  have pq : (5/2 : ℝ).HolderConjugate (5/3) := Real.holderConjugate_iff.2 (by norm_num)
  simp_rw [ex]
  constructor
  · refine ((hi.div_const (5/2)).add (hf.square.div_const (5/3))).mono'
      (xm.mul ym) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (xn _) (yn _))]
    simpa only [xp,yp] using! Real.young_inequality_of_nonneg (xn x) (yn x) pq
  have hx : MemLp X (ENNReal.ofReal (5/2)) volume := by
    apply (integrable_norm_rpow_iff xm (by positivity) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 5/2),
      Real.norm_of_nonneg (xn _), xp] using hi
  have hy : MemLp Y (ENNReal.ofReal (5/3)) volume := by
    apply (integrable_norm_rpow_iff ym (by positivity) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 5/3),
      Real.norm_of_nonneg (yn _), yp] using hf.square
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg pq (.of_forall xn) (.of_forall yn) hx hy
  simp_rw [xp, yp] at h
  have hr : 0 ≤ ∫ x, ρ x := integral_nonneg hn
  have hs := hf.normSq_pos
  apply (Real.rpow_le_rpow (integral_nonneg fun x => mul_nonneg (xn x) (yn x)) h
    (by norm_num : (0:ℝ) ≤ 5/3)).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr,
    ← Real.rpow_mul hs.le]
  norm_num

theorem sharp_upper_bound (hHLS : SharpCoulombHLS) {M : ℝ} (hM : 0 < M)
    {ρ : Space → ℝ} (hr : Density M ρ) : sharpConst M ∈ prices ρ := by
  refine ⟨fun _ _ => 0,0,sharpConst M,zero_screen hr.nn hr.int hr.moment hr.pos
    (by unfold sharpConst; positivity) ?_,by simp [formCost]⟩
  intro f hf
  obtain ⟨hi,hb⟩ := holder_bound hr.nn hr.int hf
  rw [hr.mass] at hb
  refine (hHLS _ hf.energy hi).trans ((mul_le_mul_of_nonneg_left hb
    (by unfold sharpConst; positivity : 0 ≤ sharpConst 1)).trans_eq ?_)
  unfold sharpConst
  rw [show 4*M/Real.sqrt Real.pi = 4*1/Real.sqrt Real.pi*M by ring,
    Real.mul_rpow (by positivity) hM.le]
  ring

theorem zeroResidualCosts_bddAbove (hHLS : SharpCoulombHLS) {M : ℝ} (hM : 0 < M) :
    BddAbove (zeroResidualCosts M) := by
  refine ⟨sharpConst M, fun v hv => ?_⟩
  obtain ⟨ρ,hr,_,rfl⟩ := hv
  exact csInf_le (prices_bddBelow ρ) (sharp_upper_bound hHLS hM hr)

theorem constant_contact_sharp_of_hls (hHLS : SharpCoulombHLS) {M : ℝ} (hM : 0 < M) :
    sSup (zeroResidualCosts M) = 2/3 * (4*M/Real.sqrt Real.pi)^(2/3:ℝ) := by
  have hb := zeroResidualCosts_bddAbove hHLS hM
  apply le_antisymm _ (bubble_halo_lower hM hb)
  apply csSup_le (zeroResidualCosts_nonempty hM)
  rintro v ⟨ρ,hr,_,rfl⟩
  exact csInf_le (prices_bddBelow ρ) (sharp_upper_bound hHLS hM hr)

end PerdewSunSchurPSD.ConstantContact
